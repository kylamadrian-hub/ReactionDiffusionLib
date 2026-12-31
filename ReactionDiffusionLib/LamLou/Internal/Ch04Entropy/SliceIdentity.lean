/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch04.IsCoeffX
public import ReactionDiffusionLib.LamLou.Ch04.IsDivNormalizedFloquetBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivAdjointBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
public import ReactionDiffusionLib.LamLou.Ch04.AdjointDivParabolicOp
public import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.Algebra
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.Calculus
import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.DivZero
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousOn

/-!
# The generalized relative entropy identity at a fixed time (Lam–Lou, Lemma 4.3.1)

For the triple `(φ, ψ, H)` of (4.18)–(4.19), a classical solution `u` of (4.23) and `G ∈ C²`, at
every `t > t₀`:
`∫_Ω ∂_t(ψφG(u/φ)) dx = −∫_Ω ψφG''(u/φ) a^{ij}∂_i(u/φ)∂_j(u/φ) dx`,
where `∂_t(ψφG(u/φ))` is computed with the classical time derivatives. Route: the pointwise
identity `∂_t(ψφG(w)) = div F − ψφG''(w) a^{ij}∂_iw∂_jw` (`entropy_algebra`) with the flux
`F_i = ψG(w)P_i + ψG'(w)(U_i − wP_i) − φG(w)S_i`, `F · n = 0` on `∂Ω` by the three conormal
conditions (the `p⁰` terms cancel: `ψG'(w)p⁰(u − wφ) = 0`), and `∫_Ω div F = 0`
(`integral_fderivDivergence_eq_zero`). Neither convexity of `G` nor positivity of `u` is used.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.slice_identity`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

open MeasureTheory Set Filter Topology TauCeti.PDE Finset
open scoped RealInnerProductSpace

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Time slices of a `C^{1+β,(1+β)/2}` function: continuous on `Ω̄`, `C¹` in `Ω`. -/
theorem IsParabolicHolderOnePlus.slice {β : ℝ} {Ω : Set E} {J : Set ℝ} {f : E × ℝ → ℝ}
    (hf : IsParabolicHolderOnePlus β Ω J f) (hΩ : IsOpen Ω) {t : ℝ} (ht : t ∈ J) :
    ContinuousOn (fun y => f (y, t)) (closure Ω) ∧ ContDiffOn ℝ 1 (fun y => f (y, t)) Ω := by
  obtain ⟨hc, Df, hDfc, hDf, -⟩ := hf
  have hmapsC : MapsTo (fun y : E => (y, t)) (closure Ω) (closure Ω ×ˢ J) :=
    fun y hy => ⟨hy, ht⟩
  have hmaps : MapsTo (fun y : E => (y, t)) Ω (closure Ω ×ˢ J) :=
    fun y hy => ⟨subset_closure hy, ht⟩
  have hcont : Continuous (fun y : E => (y, t)) := continuous_id.prodMk continuous_const
  refine ⟨hc.comp hcont.continuousOn hmapsC, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  have hd : ∀ y ∈ Ω, HasFDerivAt (fun y => f (y, t)) (Df (y, t)) y :=
    fun y hy => hDf (y, t) ⟨hy, ht⟩
  refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr ((hDfc.comp hcont.continuousOn hmaps).congr fun y hy =>
    (hd y hy).fderiv)

/-- Continuity of a time slice on `Ω̄`. -/
theorem continuousOn_slice {Ω : Set E} {J : Set ℝ} {F : Type*} [TopologicalSpace F]
    {f : E × ℝ → F} (hf : ContinuousOn f (closure Ω ×ˢ J)) {t : ℝ} (ht : t ∈ J) :
    ContinuousOn (fun y => f (y, t)) (closure Ω) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy => ⟨hy, ht⟩

/-- A function continuous on the compact closure of a bounded set is integrable on the set. -/
theorem integrableOn_of_continuousOn_closure {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω :=
  (hf.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- **The entropy identity at a fixed time** `t > t₀`. -/
theorem slice_identity {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {t : ℝ} (ht : t₀ < t) :
    ∫ x in Ω, (deriv (fun s => ψ (x, s)) t * φ (x, t) * G (u (x, t) / φ (x, t)) +
        ψ (x, t) * deriv (fun s => φ (x, s)) t * G (u (x, t) / φ (x, t)) +
        ψ (x, t) * φ (x, t) * (deriv G (u (x, t) / φ (x, t)) *
          ((deriv (fun s => u (x, s)) t * φ (x, t) - u (x, t) * deriv (fun s => φ (x, s)) t) /
            φ (x, t) ^ 2))) =
      -∫ x in Ω, ψ (x, t) * φ (x, t) * deriv (deriv G) (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) := by
  classical
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨ha1, hb1, -, -, -, -, -⟩ := hA
  obtain ⟨hφC21, -, hφeq, ⟨Dφ, hDφc, hDφ, hφbc⟩, hφpos, -⟩ := h418
  obtain ⟨hψC21, hψeq, ⟨Dψ, hDψc, hDψ, hψbc⟩, -, hψpos⟩ := h419
  obtain ⟨huC21, hueq, ⟨Du, hDuc, hDu, hubc⟩, -⟩ := hu
  have htu : t ∈ Ioi t₀ := ht
  have htU : t ∈ (univ : Set ℝ) := mem_univ t
  -- `G`, `G'`, `G''`
  have hG1 : ContDiff ℝ 1 (deriv G) := (contDiff_succ_iff_deriv.mp hG).2.2
  have hGd : ∀ s, HasDerivAt G (deriv G s) s := fun s =>
    ((hG.differentiable (by norm_num)) s).hasDerivAt
  have hG1d : ∀ s, HasDerivAt (deriv G) (deriv (deriv G) s) s := fun s =>
    ((hG1.differentiable (by norm_num)) s).hasDerivAt
  have hG2c : Continuous (deriv (deriv G)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hG1).2.2.continuous
  have hGc : Continuous G := hG.continuous
  have hG1c : Continuous (deriv G) := hG1.continuous
  -- slices
  set φs : E → ℝ := fun y => φ (y, t) with hφs
  set ψs : E → ℝ := fun y => ψ (y, t) with hψs
  set us : E → ℝ := fun y => u (y, t) with hus
  set w : E → ℝ := fun y => u (y, t) / φ (y, t) with hw
  set e : Fin N → E := fun i => EuclideanSpace.single i 1 with he
  have hφne : ∀ y ∈ closure Ω, φs y ≠ 0 := fun y hy => (hφpos (y, t) ⟨hy, htU⟩).ne'
  -- regularity of the slices
  have hφs1 : ContDiffOn ℝ 1 φs Ω := IsC21On.contDiffOn_slice hφC21.1 htU
  have hψs1 : ContDiffOn ℝ 1 ψs Ω := IsC21On.contDiffOn_slice hψC21.1 htU
  have hus1 : ContDiffOn ℝ 1 us Ω := IsC21On.contDiffOn_slice huC21.1 htu
  have hDφs1 : ContDiffOn ℝ 1 (fderiv ℝ φs) Ω := IsC21On.contDiffOn_fderiv_slice hφC21.1 htU
  have hDψs1 : ContDiffOn ℝ 1 (fderiv ℝ ψs) Ω := IsC21On.contDiffOn_fderiv_slice hψC21.1 htU
  have hDus1 : ContDiffOn ℝ 1 (fderiv ℝ us) Ω := IsC21On.contDiffOn_fderiv_slice huC21.1 htu
  have haS : ∀ i j, ContinuousOn (fun y => a (y, t) i j) (closure Ω) ∧
      ContDiffOn ℝ 1 (fun y => a (y, t) i j) Ω := fun i j =>
    IsParabolicHolderOnePlus.slice (ha1 i j) hΩo htU
  have hbS : ∀ i, ContinuousOn (fun y => b (y, t) i) (closure Ω) ∧
      ContDiffOn ℝ 1 (fun y => b (y, t) i) Ω := fun i =>
    IsParabolicHolderOnePlus.slice (hb1 i) hΩo htU
  have hφsc : ContinuousOn φs (closure Ω) := continuousOn_slice hφC21.2.1 htU
  have hψsc : ContinuousOn ψs (closure Ω) := continuousOn_slice hψC21.2.1 htU
  have husc : ContinuousOn us (closure Ω) := continuousOn_slice huC21.2.1 htu
  have hwc : ContinuousOn w (closure Ω) := husc.div hφsc hφne
  have hDφsc : ContinuousOn (fun y => Dφ (y, t)) (closure Ω) := continuousOn_slice hDφc htU
  have hDψsc : ContinuousOn (fun y => Dψ (y, t)) (closure Ω) := continuousOn_slice hDψc htU
  have hDusc : ContinuousOn (fun y => Du (y, t)) (closure Ω) := continuousOn_slice hDuc htu
  -- the fields agree with the derivatives in `Ω`
  have hDφeq : ∀ y ∈ Ω, fderiv ℝ φs y = Dφ (y, t) := fun y hy => (hDφ (y, t) ⟨hy, htU⟩).fderiv
  have hDψeq : ∀ y ∈ Ω, fderiv ℝ ψs y = Dψ (y, t) := fun y hy => (hDψ (y, t) ⟨hy, htU⟩).fderiv
  have hDueq : ∀ y ∈ Ω, fderiv ℝ us y = Du (y, t) := fun y hy => (hDu (y, t) ⟨hy, htu⟩).fderiv
  have hdiff : ∀ {f : E → ℝ}, ContDiffOn ℝ 1 f Ω → ∀ x ∈ Ω, DifferentiableAt ℝ f x :=
    fun hf x hx => (hf.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero
  have hdiffE : ∀ {f : E → E →L[ℝ] ℝ}, ContDiffOn ℝ 1 f Ω → ∀ x ∈ Ω, ∀ v : E,
      DifferentiableAt ℝ (fun y => f y v) x := fun hf x hx v =>
    ((hf.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hcdE : ∀ {f : E → E →L[ℝ] ℝ}, ContDiffOn ℝ 1 f Ω → ∀ v : E,
      ContDiffOn ℝ 1 (fun y => f y v) Ω := fun hf v => hf.clm_apply contDiffOn_const
  -- fluxes (fields) and their derivative versions
  set Pf : Fin N → E → ℝ := fun i y => ∑ j, a (y, t) i j * Dφ (y, t) (e j) - b (y, t) i * φs y
  set Uf : Fin N → E → ℝ := fun i y => ∑ j, a (y, t) i j * Du (y, t) (e j) - b (y, t) i * us y
  set Sf : Fin N → E → ℝ := fun j y => ∑ i, a (y, t) i j * Dψ (y, t) (e i)
  set Pd : Fin N → E → ℝ :=
    fun i y => ∑ j, a (y, t) i j * fderiv ℝ φs y (e j) - b (y, t) i * φs y
  set Ud : Fin N → E → ℝ :=
    fun i y => ∑ j, a (y, t) i j * fderiv ℝ us y (e j) - b (y, t) i * us y
  set Sd : Fin N → E → ℝ := fun j y => ∑ i, a (y, t) i j * fderiv ℝ ψs y (e i)
  have hPeq : ∀ i, ∀ y ∈ Ω, Pf i y = Pd i y := fun i y hy => by simp only [Pf, Pd, hDφeq y hy]
  have hUeq : ∀ i, ∀ y ∈ Ω, Uf i y = Ud i y := fun i y hy => by simp only [Uf, Ud, hDueq y hy]
  have hSeq : ∀ i, ∀ y ∈ Ω, Sf i y = Sd i y := fun i y hy => by simp only [Sf, Sd, hDψeq y hy]
  set Fc : Fin N → E → ℝ := fun i y => ψs y * G (w y) * Pf i y +
    ψs y * deriv G (w y) * (Uf i y - w y * Pf i y) - φs y * G (w y) * Sf i y
  set Fd : Fin N → E → ℝ := fun i y => ψs y * G (w y) * Pd i y +
    ψs y * deriv G (w y) * (Ud i y - w y * Pd i y) - φs y * G (w y) * Sd i y
  set F : E → E := fun y => WithLp.toLp 2 (fun i => Fc i y)
  have hFapply : ∀ y i, F y i = Fc i y := fun y i => PiLp.toLp_apply _ _ _ _
  have hFeq : ∀ i, ∀ y ∈ Ω, Fc i y = Fd i y := fun i y hy => by
    simp only [Fc, Fd, hPeq i y hy, hUeq i y hy, hSeq i y hy]
  -- regularity of the fluxes
  have hPd1 : ∀ i, ContDiffOn ℝ 1 (Pd i) Ω := fun i =>
    (ContDiffOn.sum fun j _ => (haS i j).2.mul (hcdE hDφs1 (e j))).sub
      ((hbS i).2.mul hφs1)
  have hUd1 : ∀ i, ContDiffOn ℝ 1 (Ud i) Ω := fun i =>
    (ContDiffOn.sum fun j _ => (haS i j).2.mul (hcdE hDus1 (e j))).sub
      ((hbS i).2.mul hus1)
  have hSd1 : ∀ j, ContDiffOn ℝ 1 (Sd j) Ω := fun j =>
    ContDiffOn.sum fun i _ => (haS i j).2.mul (hcdE hDψs1 (e i))
  have hw1 : ContDiffOn ℝ 1 w Ω := hus1.div hφs1 fun y hy => hφne y (subset_closure hy)
  have hGw1 : ContDiffOn ℝ 1 (fun y => G (w y)) Ω := (hG.of_le (by norm_num)).comp_contDiffOn hw1
  have hG1w1 : ContDiffOn ℝ 1 (fun y => deriv G (w y)) Ω := hG1.comp_contDiffOn hw1
  have hFd1 : ∀ i, ContDiffOn ℝ 1 (Fd i) Ω := fun i =>
    ((hψs1.mul hGw1).mul (hPd1 i) |>.add ((hψs1.mul hG1w1).mul
      ((hUd1 i).sub (hw1.mul (hPd1 i))))).sub ((hφs1.mul hGw1).mul (hSd1 i))
  have hFc : ContinuousOn F (closure Ω) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    have hPf : ContinuousOn (Pf i) (closure Ω) :=
      (continuousOn_finsetSum _ fun j _ => (haS i j).1.mul
        (hDφsc.clm_apply continuousOn_const)).sub ((hbS i).1.mul hφsc)
    have hUf : ContinuousOn (Uf i) (closure Ω) :=
      (continuousOn_finsetSum _ fun j _ => (haS i j).1.mul
        (hDusc.clm_apply continuousOn_const)).sub ((hbS i).1.mul husc)
    have hSf : ContinuousOn (Sf i) (closure Ω) :=
      continuousOn_finsetSum _ fun j _ => (haS j i).1.mul (hDψsc.clm_apply continuousOn_const)
    exact ((hψsc.mul (hGc.comp_continuousOn hwc)).mul hPf).add
      ((hψsc.mul (hG1c.comp_continuousOn hwc)).mul (hUf.sub (hwc.mul hPf))) |>.sub
      ((hφsc.mul (hGc.comp_continuousOn hwc)).mul hSf)
  have hFd : ContDiffOn ℝ 1 F Ω := by
    refine contDiffOn_piLp' 2 fun i => ?_
    exact (hFd1 i).congr fun y hy => by rw [hFapply, hFeq i y hy]
  -- the quotient rule in the form `∂(u/φ) φ = ∂u − (u/φ) ∂φ`
  have hwv : ∀ x ∈ Ω, ∀ v : E, fderiv ℝ w x v * φs x = fderiv ℝ us x v - w x * fderiv ℝ φs x v := by
    intro x hx v
    have hd := (hdiff hw1 x hx).hasFDerivAt.mul (hdiff hφs1 x hx).hasFDerivAt
    have hev : us =ᶠ[𝓝 x] fun y => w y * φs y := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      exact (div_mul_cancel₀ _ (hφne y (subset_closure hy))).symm
    have hm := (hd.congr_of_eventuallyEq hev).fderiv
    have h2 := congrArg (fun L : E →L[ℝ] ℝ => L v) hm
    simp only [add_apply, smul_apply, smul_eq_mul] at h2
    linarith
  -- the pointwise identity in `Ω`
  have hpt : ∀ x ∈ Ω, fderivDivergence F x =
      deriv (fun s => ψ (x, s)) t * φs x * G (w x) + ψs x * deriv (fun s => φ (x, s)) t * G (w x) +
        ψs x * deriv G (w x) * (deriv (fun s => u (x, s)) t - w x * deriv (fun s => φ (x, s)) t) +
        ψs x * φs x * deriv (deriv G) (w x) *
          bil (fun i j => a (x, t) i j) (fun i => fderiv ℝ w x (e i))
            (fun i => fderiv ℝ w x (e i)) := by
    intro x hx
    have hxt : (x, t) ∈ Ω ×ˢ (univ : Set ℝ) := ⟨hx, htU⟩
    have hxtu : (x, t) ∈ Ω ×ˢ Ioi t₀ := ⟨hx, htu⟩
    have hdivF : fderivDivergence F x = ∑ i, fderiv ℝ (Fd i) x (e i) := by
      rw [fderivDivergence_apply]
      refine sum_congr rfl fun i _ => ?_
      have hev : (fun y => F y i) =ᶠ[𝓝 x] Fd i := by
        filter_upwards [hΩo.mem_nhds hx] with y hy
        rw [hFapply, hFeq i y hy]
      rw [hev.fderiv_eq]
    rw [hdivF]
    refine entropy_algebra (fun i j => a (x, t) i j) (fun i => b (x, t) i)
      (fun i => fderiv ℝ ψs x (e i)) (fun i => fderiv ℝ φs x (e i))
      (fun i => fderiv ℝ us x (e i)) (fun i => fderiv ℝ w x (e i)) (fun i => Pd i x)
      (fun i => Ud i x) (fun i => Sd i x) (fun i => fderiv ℝ (Pd i) x (e i))
      (fun i => fderiv ℝ (Ud i) x (e i)) (fun j => fderiv ℝ (Sd j) x (e j))
      (fun i => fderiv ℝ (Fd i) x (e i)) (ψs x) (φs x) (us x) (w x) (G (w x)) (deriv G (w x))
      (deriv (deriv G) (w x)) _ _ _ (c (x, t) + H t)
      (div_mul_cancel₀ _ (hφne x (subset_closure hx))) (fun i => hwv x hx (e i))
      (fun i => rfl) (fun i => rfl) (fun j => rfl) ?_ ?_ ?_ ?_
    · have hsplit : ∀ i, fderiv ℝ (Pd i) x (e i) =
          fderiv ℝ (fun y => ∑ j, a (y, t) i j * fderiv ℝ φs y (e j)) x (e i) -
            fderiv ℝ (fun y => b (y, t) i * φs y) x (e i) := fun i => by
        have hA' : DifferentiableAt ℝ (fun y => ∑ j, a (y, t) i j * fderiv ℝ φs y (e j)) x :=
          hdiff (ContDiffOn.sum fun j _ => (haS i j).2.mul (hcdE hDφs1 (e j))) x hx
        have hB' : DifferentiableAt ℝ (fun y => b (y, t) i * φs y) x :=
          hdiff ((hbS i).2.mul hφs1) x hx
        have h3 := congrArg (fun L : E →L[ℝ] ℝ => L (e i)) (fderiv_sub hA' hB')
        rw [sub_apply] at h3
        exact h3
      have h' : deriv (fun s => φ (x, s)) t -
          ∑ i, fderiv ℝ (fun y => ∑ j, a (y, t) i j * fderiv ℝ φs y (e j)) x (e i) +
          ∑ i, fderiv ℝ (fun y => b (y, t) i * φs y) x (e i) =
          c (x, t) * φs x + H t * φs x := hφeq (x, t) hxt
      change deriv (fun s => φ (x, s)) t - ∑ i, fderiv ℝ (Pd i) x (e i) = _
      rw [sum_congr rfl fun i _ => hsplit i, sum_sub_distrib]
      linarith
    · have hsplit : ∀ i, fderiv ℝ (Ud i) x (e i) =
          fderiv ℝ (fun y => ∑ j, a (y, t) i j * fderiv ℝ us y (e j)) x (e i) -
            fderiv ℝ (fun y => b (y, t) i * us y) x (e i) := fun i => by
        have hA' : DifferentiableAt ℝ (fun y => ∑ j, a (y, t) i j * fderiv ℝ us y (e j)) x :=
          hdiff (ContDiffOn.sum fun j _ => (haS i j).2.mul (hcdE hDus1 (e j))) x hx
        have hB' : DifferentiableAt ℝ (fun y => b (y, t) i * us y) x :=
          hdiff ((hbS i).2.mul hus1) x hx
        have h3 := congrArg (fun L : E →L[ℝ] ℝ => L (e i)) (fderiv_sub hA' hB')
        rw [sub_apply] at h3
        exact h3
      have h' : deriv (fun s => u (x, s)) t -
          ∑ i, fderiv ℝ (fun y => ∑ j, a (y, t) i j * fderiv ℝ us y (e j)) x (e i) +
          ∑ i, fderiv ℝ (fun y => b (y, t) i * us y) x (e i) =
          c (x, t) * us x + H t * us x := hueq (x, t) hxtu
      change deriv (fun s => u (x, s)) t - ∑ i, fderiv ℝ (Ud i) x (e i) = _
      rw [sum_congr rfl fun i _ => hsplit i, sum_sub_distrib]
      linarith
    · have h' : -deriv (fun s => ψ (x, s)) t - ∑ j, fderiv ℝ (Sd j) x (e j) -
          ∑ i, b (x, t) i * fderiv ℝ ψs x (e i) = c (x, t) * ψs x + H t * ψs x :=
        hψeq (x, t) hxt
      change -deriv (fun s => ψ (x, s)) t - ∑ j, fderiv ℝ (Sd j) x (e j) -
          ∑ i, b (x, t) i * fderiv ℝ ψs x (e i) = _
      linarith
    · intro i
      exact fderiv_flux_apply (hdiff hψs1 x hx) (hdiff hφs1 x hx) (hdiff hw1 x hx)
        (hdiff (hPd1 i) x hx) (hdiff (hUd1 i) x hx) (hdiff (hSd1 i) x hx) (hGd _) (hG1d _) (e i)
  -- time-derivative fields
  obtain ⟨φT, φD1, φD2, hφTc, -, -, hφT⟩ := hφC21.2.2
  obtain ⟨ψT, ψD1, ψD2, hψTc, -, -, hψT⟩ := hψC21.2.2
  obtain ⟨uT, uD1, uD2, huTc, -, -, huT⟩ := huC21.2.2
  have hφTeq : ∀ x ∈ Ω, deriv (fun s => φ (x, s)) t = φT (x, t) :=
    fun x hx => (hφT (x, t) ⟨hx, htU⟩).1.deriv
  have hψTeq : ∀ x ∈ Ω, deriv (fun s => ψ (x, s)) t = ψT (x, t) :=
    fun x hx => (hψT (x, t) ⟨hx, htU⟩).1.deriv
  have huTeq : ∀ x ∈ Ω, deriv (fun s => u (x, s)) t = uT (x, t) :=
    fun x hx => (huT (x, t) ⟨hx, htu⟩).1.deriv
  -- field version of `∂_i w`
  set wvf : Fin N → E → ℝ := fun i y => (Du (y, t) (e i) - w y * Dφ (y, t) (e i)) / φs y
  have hwveq : ∀ x ∈ Ω, ∀ i, fderiv ℝ w x (e i) = wvf i x := fun x hx i => by
    have hne := hφne x (subset_closure hx)
    have h1 := hwv x hx (e i)
    simp only [wvf, ← hDueq x hx, ← hDφeq x hx]
    field_simp
    linarith
  have hwveq' : ∀ x ∈ Ω, ∀ i,
      fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) = wvf i x :=
    hwveq
  have hwvc : ∀ i, ContinuousOn (wvf i) (closure Ω) := fun i =>
    ((hDusc.clm_apply continuousOn_const).sub (hwc.mul (hDφsc.clm_apply continuousOn_const))).div
      hφsc hφne
  set qf : E → ℝ := fun y => ψs y * φs y * deriv (deriv G) (w y) *
    ∑ i, ∑ j, a (y, t) i j * wvf i y * wvf j y
  set Φf : E → ℝ := fun y => ψT (y, t) * φs y * G (w y) + ψs y * φT (y, t) * G (w y) +
    ψs y * deriv G (w y) * (uT (y, t) - w y * φT (y, t)) + qf y
  have hqfc : ContinuousOn qf (closure Ω) :=
    ((hψsc.mul hφsc).mul (hG2c.comp_continuousOn hwc)).mul
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((haS i j).1.mul (hwvc i)).mul (hwvc j))
  have hΦfc : ContinuousOn Φf (closure Ω) := by
    have hφTs := continuousOn_slice hφTc htU
    have hψTs := continuousOn_slice hψTc htU
    have huTs := continuousOn_slice huTc htu
    exact (((hψTs.mul hφsc).mul (hGc.comp_continuousOn hwc)).add
      ((hψsc.mul hφTs).mul (hGc.comp_continuousOn hwc))).add
      ((hψsc.mul (hG1c.comp_continuousOn hwc)).mul (huTs.sub (hwc.mul hφTs))) |>.add hqfc
  have hdivΦ : ∀ x ∈ Ω, fderivDivergence F x = Φf x := fun x hx => by
    rw [hpt x hx, hφTeq x hx, hψTeq x hx, huTeq x hx]
    simp only [Φf, qf, bil, hwveq x hx]
  -- `F · n = 0` on `∂Ω`
  have hbd : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫ = 0 := by
    intro x hx
    have hxt : (x, t) ∈ frontier Ω ×ˢ (univ : Set ℝ) := ⟨hx, htU⟩
    have hxtu : (x, t) ∈ frontier Ω ×ˢ Ioi t₀ := ⟨hx, htu⟩
    set n : E := inwardUnitNormal Ω x
    have B1 : ∑ i, n i * Pf i x = p0 (x, t) * φs x := by
      have h2 : ∑ i, (-n) i * Pf i x + p0 (x, t) * φs x = 0 := hφbc (x, t) hxt
      simp only [PiLp.neg_apply, neg_mul, sum_neg_distrib] at h2
      linarith
    have B2 : ∑ i, n i * Uf i x = p0 (x, t) * us x := by
      have h2 : ∑ i, (-n) i * Uf i x + p0 (x, t) * us x = 0 := hubc (x, t) hxtu
      simp only [PiLp.neg_apply, neg_mul, sum_neg_distrib] at h2
      linarith
    have B3 : ∑ j, n j * Sf j x = p0 (x, t) * ψs x := by
      have h2 : ∑ j, (-n) j * Sf j x + p0 (x, t) * ψs x = 0 := hψbc (x, t) hxt
      simp only [PiLp.neg_apply, neg_mul, sum_neg_distrib] at h2
      linarith
    have hin : ⟪F x, n⟫ = ψs x * G (w x) * ∑ i, n i * Pf i x +
        ψs x * deriv G (w x) * ∑ i, n i * Uf i x -
        ψs x * deriv G (w x) * w x * ∑ i, n i * Pf i x - φs x * G (w x) * ∑ i, n i * Sf i x := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hFapply, mul_sum,
        ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [Fc]; ring
    rw [hin, B1, B2, B3]
    have hw' : w x * φs x = us x := div_mul_cancel₀ _ (hφne x (frontier_subset_closure hx))
    linear_combination (-(ψs x * deriv G (w x) * p0 (x, t))) * hw'
  -- `∫ div F = 0`
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hΦfc
  have hzero : ∫ x in Ω, fderivDivergence F x = 0 :=
    integral_fderivDivergence_eq_zero hΩ hFc hFd (B := B)
      (fun x hx => by rw [hdivΦ x hx]; exact hB x (subset_closure hx)) hbd
  -- integrate the pointwise identity
  have hdivInt : IntegrableOn (fderivDivergence F) Ω :=
    (integrableOn_of_continuousOn_closure hΩb hΦfc).congr_fun
      (fun x hx => (hdivΦ x hx).symm) hΩo.measurableSet
  have hqInt : IntegrableOn (fun x => ψ (x, t) * φ (x, t) * deriv (deriv G) (u (x, t) / φ (x, t)) *
      ∑ i, ∑ j, a (x, t) i j *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) Ω :=
    (integrableOn_of_continuousOn_closure hΩb hqfc).congr_fun
      (fun x hx => by
        simp only [qf]
        congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [hwveq' x hx i, hwveq' x hx j]) hΩo.measurableSet
  have key : ∫ x in Ω, (fderivDivergence F x -
      ψ (x, t) * φ (x, t) * deriv (deriv G) (u (x, t) / φ (x, t)) *
      ∑ i, ∑ j, a (x, t) i j *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) =
      -∫ x in Ω, ψ (x, t) * φ (x, t) * deriv (deriv G) (u (x, t) / φ (x, t)) *
      ∑ i, ∑ j, a (x, t) i j *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) := by
    rw [integral_sub hdivInt hqInt, hzero, zero_sub]
  rw [← key]
  refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
  have hne := hφne x (subset_closure hx)
  have hp := hpt x hx
  simp only [bil, w, φs, ψs, e] at hp
  rw [hp]
  have hq : φ (x, t) * ((deriv (fun s => u (x, s)) t * φ (x, t) -
      u (x, t) * deriv (fun s => φ (x, s)) t) / φ (x, t) ^ 2) =
      deriv (fun s => u (x, s)) t - u (x, t) / φ (x, t) * deriv (fun s => φ (x, s)) t := by
    have hne' : φ (x, t) ≠ 0 := hne
    field_simp
  linear_combination (ψ (x, t) * deriv G (u (x, t) / φ (x, t))) * hq

end ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

end
