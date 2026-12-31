/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.SliceIdentity
public import ReactionDiffusionLib.LamLou.Internal.Ch04Adj.Algebra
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
# The relative entropy identity for two adjoint solutions at a fixed time

For `(φ, H)` of (4.18), two solutions `ψ`, `v` of (4.19) for the same `(φ, H)` (`ψ > 0`) and
`G ∈ C²`, at every `t`:
`∫_Ω ∂_t(φψG(v/ψ)) dx = ∫_Ω φψG''(v/ψ) a^{ij}∂_i(v/ψ)∂_j(v/ψ) dx`,
where `∂_t(φψG(v/ψ))` is computed with the classical time derivatives. This is Lemma 4.3.1 for the
time-reversed adjoint problem (the roles of `φ` and `ψ` exchanged), proved directly: the pointwise
identity `adj_entropy_algebra` with the flux `F_j = φG(w)S_j + φG'(w)(V_j − wS_j) − ψG(w)P_j`,
`F · n = 0` on `∂Ω` by the three conormal conditions (`φG'(w)p⁰(v − wψ) = 0`; no sign of `p⁰` is
used), and `∫_Ω div F = 0`. Neither convexity of `G` nor the symmetry of `a` is used.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Adj.adj_slice_identity`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Adj

open MeasureTheory Set Filter Topology TauCeti.PDE Finset
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy
open scoped RealInnerProductSpace

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **The entropy identity for two adjoint solutions at a fixed time** `t`. -/
theorem adj_slice_identity {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ v : E × ℝ → ℝ} {H : ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hv : IsDivAdjointBundle Ω a b c p0 φ H v) {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (t : ℝ) :
    ∫ x in Ω, (deriv (fun s => φ (x, s)) t * ψ (x, t) * G (v (x, t) / ψ (x, t)) +
        φ (x, t) * deriv (fun s => ψ (x, s)) t * G (v (x, t) / ψ (x, t)) +
        φ (x, t) * ψ (x, t) * (deriv G (v (x, t) / ψ (x, t)) *
          ((deriv (fun s => v (x, s)) t * ψ (x, t) - v (x, t) * deriv (fun s => ψ (x, s)) t) /
            ψ (x, t) ^ 2))) =
      ∫ x in Ω, φ (x, t) * ψ (x, t) * deriv (deriv G) (v (x, t) / ψ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single j 1) := by
  classical
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨ha1, hb1, -, -, -, -, -⟩ := hA
  obtain ⟨hφC21, -, hφeq, ⟨Dφ, hDφc, hDφ, hφbc⟩, -, -⟩ := h418
  obtain ⟨hψC21, hψeq, ⟨Dψ, hDψc, hDψ, hψbc⟩, -, hψpos⟩ := h419
  obtain ⟨hvC21, hveq, ⟨Dv, hDvc, hDv, hvbc⟩, -, -⟩ := hv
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
  set vs : E → ℝ := fun y => v (y, t) with hvs
  set w : E → ℝ := fun y => v (y, t) / ψ (y, t) with hw
  set e : Fin N → E := fun i => EuclideanSpace.single i 1 with he
  have hψne : ∀ y ∈ closure Ω, ψs y ≠ 0 := fun y hy => (hψpos (y, t) ⟨hy, htU⟩).ne'
  -- regularity of the slices
  have hφs1 : ContDiffOn ℝ 1 φs Ω := IsC21On.contDiffOn_slice hφC21.1 htU
  have hψs1 : ContDiffOn ℝ 1 ψs Ω := IsC21On.contDiffOn_slice hψC21.1 htU
  have hvs1 : ContDiffOn ℝ 1 vs Ω := IsC21On.contDiffOn_slice hvC21.1 htU
  have hDφs1 : ContDiffOn ℝ 1 (fderiv ℝ φs) Ω := IsC21On.contDiffOn_fderiv_slice hφC21.1 htU
  have hDψs1 : ContDiffOn ℝ 1 (fderiv ℝ ψs) Ω := IsC21On.contDiffOn_fderiv_slice hψC21.1 htU
  have hDvs1 : ContDiffOn ℝ 1 (fderiv ℝ vs) Ω := IsC21On.contDiffOn_fderiv_slice hvC21.1 htU
  have haS : ∀ i j, ContinuousOn (fun y => a (y, t) i j) (closure Ω) ∧
      ContDiffOn ℝ 1 (fun y => a (y, t) i j) Ω := fun i j =>
    IsParabolicHolderOnePlus.slice (ha1 i j) hΩo htU
  have hbS : ∀ i, ContinuousOn (fun y => b (y, t) i) (closure Ω) ∧
      ContDiffOn ℝ 1 (fun y => b (y, t) i) Ω := fun i =>
    IsParabolicHolderOnePlus.slice (hb1 i) hΩo htU
  have hφsc : ContinuousOn φs (closure Ω) := continuousOn_slice hφC21.2.1 htU
  have hψsc : ContinuousOn ψs (closure Ω) := continuousOn_slice hψC21.2.1 htU
  have hvsc : ContinuousOn vs (closure Ω) := continuousOn_slice hvC21.2.1 htU
  have hwc : ContinuousOn w (closure Ω) := hvsc.div hψsc hψne
  have hDφsc : ContinuousOn (fun y => Dφ (y, t)) (closure Ω) := continuousOn_slice hDφc htU
  have hDψsc : ContinuousOn (fun y => Dψ (y, t)) (closure Ω) := continuousOn_slice hDψc htU
  have hDvsc : ContinuousOn (fun y => Dv (y, t)) (closure Ω) := continuousOn_slice hDvc htU
  -- the fields agree with the derivatives in `Ω`
  have hDφeq : ∀ y ∈ Ω, fderiv ℝ φs y = Dφ (y, t) := fun y hy => (hDφ (y, t) ⟨hy, htU⟩).fderiv
  have hDψeq : ∀ y ∈ Ω, fderiv ℝ ψs y = Dψ (y, t) := fun y hy => (hDψ (y, t) ⟨hy, htU⟩).fderiv
  have hDveq : ∀ y ∈ Ω, fderiv ℝ vs y = Dv (y, t) := fun y hy => (hDv (y, t) ⟨hy, htU⟩).fderiv
  have hdiff : ∀ {f : E → ℝ}, ContDiffOn ℝ 1 f Ω → ∀ x ∈ Ω, DifferentiableAt ℝ f x :=
    fun hf x hx => (hf.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero
  have hcdE : ∀ {f : E → E →L[ℝ] ℝ}, ContDiffOn ℝ 1 f Ω → ∀ v : E,
      ContDiffOn ℝ 1 (fun y => f y v) Ω := fun hf v => hf.clm_apply contDiffOn_const
  -- fluxes (fields) and their derivative versions
  set Pf : Fin N → E → ℝ := fun i y => ∑ j, a (y, t) i j * Dφ (y, t) (e j) - b (y, t) i * φs y
  set Vf : Fin N → E → ℝ := fun j y => ∑ i, a (y, t) i j * Dv (y, t) (e i)
  set Sf : Fin N → E → ℝ := fun j y => ∑ i, a (y, t) i j * Dψ (y, t) (e i)
  set Pd : Fin N → E → ℝ :=
    fun i y => ∑ j, a (y, t) i j * fderiv ℝ φs y (e j) - b (y, t) i * φs y
  set Vd : Fin N → E → ℝ := fun j y => ∑ i, a (y, t) i j * fderiv ℝ vs y (e i)
  set Sd : Fin N → E → ℝ := fun j y => ∑ i, a (y, t) i j * fderiv ℝ ψs y (e i)
  have hPeq : ∀ i, ∀ y ∈ Ω, Pf i y = Pd i y := fun i y hy => by simp only [Pf, Pd, hDφeq y hy]
  have hVeq : ∀ i, ∀ y ∈ Ω, Vf i y = Vd i y := fun i y hy => by simp only [Vf, Vd, hDveq y hy]
  have hSeq : ∀ i, ∀ y ∈ Ω, Sf i y = Sd i y := fun i y hy => by simp only [Sf, Sd, hDψeq y hy]
  set Fc : Fin N → E → ℝ := fun j y => φs y * G (w y) * Sf j y +
    φs y * deriv G (w y) * (Vf j y - w y * Sf j y) - ψs y * G (w y) * Pf j y
  set Fd : Fin N → E → ℝ := fun j y => φs y * G (w y) * Sd j y +
    φs y * deriv G (w y) * (Vd j y - w y * Sd j y) - ψs y * G (w y) * Pd j y
  set F : E → E := fun y => WithLp.toLp 2 (fun i => Fc i y)
  have hFapply : ∀ y i, F y i = Fc i y := fun y i => PiLp.toLp_apply _ _ _ _
  have hFeq : ∀ i, ∀ y ∈ Ω, Fc i y = Fd i y := fun i y hy => by
    simp only [Fc, Fd, hPeq i y hy, hVeq i y hy, hSeq i y hy]
  -- regularity of the fluxes
  have hPd1 : ∀ i, ContDiffOn ℝ 1 (Pd i) Ω := fun i =>
    (ContDiffOn.sum fun j _ => (haS i j).2.mul (hcdE hDφs1 (e j))).sub
      ((hbS i).2.mul hφs1)
  have hVd1 : ∀ j, ContDiffOn ℝ 1 (Vd j) Ω := fun j =>
    ContDiffOn.sum fun i _ => (haS i j).2.mul (hcdE hDvs1 (e i))
  have hSd1 : ∀ j, ContDiffOn ℝ 1 (Sd j) Ω := fun j =>
    ContDiffOn.sum fun i _ => (haS i j).2.mul (hcdE hDψs1 (e i))
  have hw1 : ContDiffOn ℝ 1 w Ω := hvs1.div hψs1 fun y hy => hψne y (subset_closure hy)
  have hGw1 : ContDiffOn ℝ 1 (fun y => G (w y)) Ω := (hG.of_le (by norm_num)).comp_contDiffOn hw1
  have hG1w1 : ContDiffOn ℝ 1 (fun y => deriv G (w y)) Ω := hG1.comp_contDiffOn hw1
  have hFd1 : ∀ i, ContDiffOn ℝ 1 (Fd i) Ω := fun i =>
    ((hφs1.mul hGw1).mul (hSd1 i) |>.add ((hφs1.mul hG1w1).mul
      ((hVd1 i).sub (hw1.mul (hSd1 i))))).sub ((hψs1.mul hGw1).mul (hPd1 i))
  have hFc : ContinuousOn F (closure Ω) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    have hPf : ContinuousOn (Pf i) (closure Ω) :=
      (continuousOn_finsetSum _ fun j _ => (haS i j).1.mul
        (hDφsc.clm_apply continuousOn_const)).sub ((hbS i).1.mul hφsc)
    have hVf : ContinuousOn (Vf i) (closure Ω) :=
      continuousOn_finsetSum _ fun j _ => (haS j i).1.mul (hDvsc.clm_apply continuousOn_const)
    have hSf : ContinuousOn (Sf i) (closure Ω) :=
      continuousOn_finsetSum _ fun j _ => (haS j i).1.mul (hDψsc.clm_apply continuousOn_const)
    exact ((hφsc.mul (hGc.comp_continuousOn hwc)).mul hSf).add
      ((hφsc.mul (hG1c.comp_continuousOn hwc)).mul (hVf.sub (hwc.mul hSf))) |>.sub
      ((hψsc.mul (hGc.comp_continuousOn hwc)).mul hPf)
  have hFd : ContDiffOn ℝ 1 F Ω := by
    refine contDiffOn_piLp' 2 fun i => ?_
    exact (hFd1 i).congr fun y hy => by rw [hFapply, hFeq i y hy]
  -- the quotient rule in the form `∂(v/ψ) ψ = ∂v − (v/ψ) ∂ψ`
  have hwv : ∀ x ∈ Ω, ∀ v : E, fderiv ℝ w x v * ψs x = fderiv ℝ vs x v - w x * fderiv ℝ ψs x v := by
    intro x hx v
    have hd := (hdiff hw1 x hx).hasFDerivAt.mul (hdiff hψs1 x hx).hasFDerivAt
    have hev : vs =ᶠ[𝓝 x] fun y => w y * ψs y := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      exact (div_mul_cancel₀ _ (hψne y (subset_closure hy))).symm
    have hm := (hd.congr_of_eventuallyEq hev).fderiv
    have h2 := congrArg (fun L : E →L[ℝ] ℝ => L v) hm
    simp only [add_apply, smul_apply, smul_eq_mul] at h2
    linarith
  -- the pointwise identity in `Ω`
  have hpt : ∀ x ∈ Ω, fderivDivergence F x =
      -(deriv (fun s => φ (x, s)) t * ψs x * G (w x) +
        φs x * deriv (fun s => ψ (x, s)) t * G (w x) +
        φs x * deriv G (w x) * (deriv (fun s => v (x, s)) t - w x * deriv (fun s => ψ (x, s)) t)) +
        φs x * ψs x * deriv (deriv G) (w x) *
          bil (fun i j => a (x, t) i j) (fun i => fderiv ℝ w x (e i))
            (fun i => fderiv ℝ w x (e i)) := by
    intro x hx
    have hxt : (x, t) ∈ Ω ×ˢ (univ : Set ℝ) := ⟨hx, htU⟩
    have hdivF : fderivDivergence F x = ∑ i, fderiv ℝ (Fd i) x (e i) := by
      rw [fderivDivergence_apply]
      refine sum_congr rfl fun i _ => ?_
      have hev : (fun y => F y i) =ᶠ[𝓝 x] Fd i := by
        filter_upwards [hΩo.mem_nhds hx] with y hy
        rw [hFapply, hFeq i y hy]
      rw [hev.fderiv_eq]
    rw [hdivF]
    refine adj_entropy_algebra (fun i j => a (x, t) i j) (fun i => b (x, t) i)
      (fun i => fderiv ℝ ψs x (e i)) (fun i => fderiv ℝ φs x (e i))
      (fun i => fderiv ℝ vs x (e i)) (fun i => fderiv ℝ w x (e i)) (fun i => Pd i x)
      (fun i => Vd i x) (fun i => Sd i x) (fun i => fderiv ℝ (Pd i) x (e i))
      (fun j => fderiv ℝ (Vd j) x (e j)) (fun j => fderiv ℝ (Sd j) x (e j))
      (fun i => fderiv ℝ (Fd i) x (e i)) (ψs x) (φs x) (vs x) (w x) (G (w x)) (deriv G (w x))
      (deriv (deriv G) (w x)) _ _ _ (c (x, t) + H t)
      (div_mul_cancel₀ _ (hψne x (subset_closure hx))) (fun i => hwv x hx (e i))
      (fun i => rfl) (fun j => rfl) (fun j => rfl) ?_ ?_ ?_ ?_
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
    · have h' : -deriv (fun s => v (x, s)) t - ∑ j, fderiv ℝ (Vd j) x (e j) -
          ∑ i, b (x, t) i * fderiv ℝ vs x (e i) = c (x, t) * vs x + H t * vs x :=
        hveq (x, t) hxt
      change -deriv (fun s => v (x, s)) t - ∑ j, fderiv ℝ (Vd j) x (e j) -
          ∑ i, b (x, t) i * fderiv ℝ vs x (e i) = _
      linarith
    · have h' : -deriv (fun s => ψ (x, s)) t - ∑ j, fderiv ℝ (Sd j) x (e j) -
          ∑ i, b (x, t) i * fderiv ℝ ψs x (e i) = c (x, t) * ψs x + H t * ψs x :=
        hψeq (x, t) hxt
      change -deriv (fun s => ψ (x, s)) t - ∑ j, fderiv ℝ (Sd j) x (e j) -
          ∑ i, b (x, t) i * fderiv ℝ ψs x (e i) = _
      linarith
    · intro i
      exact fderiv_flux_apply (hdiff hφs1 x hx) (hdiff hψs1 x hx) (hdiff hw1 x hx)
        (hdiff (hSd1 i) x hx) (hdiff (hVd1 i) x hx) (hdiff (hPd1 i) x hx) (hGd _) (hG1d _) (e i)
  -- time-derivative fields
  obtain ⟨φT, φD1, φD2, hφTc, -, -, hφT⟩ := hφC21.2.2
  obtain ⟨ψT, ψD1, ψD2, hψTc, -, -, hψT⟩ := hψC21.2.2
  obtain ⟨vT, vD1, vD2, hvTc, -, -, hvT⟩ := hvC21.2.2
  have hφTeq : ∀ x ∈ Ω, deriv (fun s => φ (x, s)) t = φT (x, t) :=
    fun x hx => (hφT (x, t) ⟨hx, htU⟩).1.deriv
  have hψTeq : ∀ x ∈ Ω, deriv (fun s => ψ (x, s)) t = ψT (x, t) :=
    fun x hx => (hψT (x, t) ⟨hx, htU⟩).1.deriv
  have hvTeq : ∀ x ∈ Ω, deriv (fun s => v (x, s)) t = vT (x, t) :=
    fun x hx => (hvT (x, t) ⟨hx, htU⟩).1.deriv
  -- field version of `∂_i w`
  set wvf : Fin N → E → ℝ := fun i y => (Dv (y, t) (e i) - w y * Dψ (y, t) (e i)) / ψs y
  have hwveq : ∀ x ∈ Ω, ∀ i, fderiv ℝ w x (e i) = wvf i x := fun x hx i => by
    have hne := hψne x (subset_closure hx)
    have h1 := hwv x hx (e i)
    simp only [wvf, ← hDveq x hx, ← hDψeq x hx]
    field_simp
    linarith
  have hwveq' : ∀ x ∈ Ω, ∀ i,
      fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single i 1) = wvf i x :=
    hwveq
  have hwvc : ∀ i, ContinuousOn (wvf i) (closure Ω) := fun i =>
    ((hDvsc.clm_apply continuousOn_const).sub (hwc.mul (hDψsc.clm_apply continuousOn_const))).div
      hψsc hψne
  set qf : E → ℝ := fun y => φs y * ψs y * deriv (deriv G) (w y) *
    ∑ i, ∑ j, a (y, t) i j * wvf i y * wvf j y
  set Φf : E → ℝ := fun y => -(φT (y, t) * ψs y * G (w y) + φs y * ψT (y, t) * G (w y) +
    φs y * deriv G (w y) * (vT (y, t) - w y * ψT (y, t))) + qf y
  have hqfc : ContinuousOn qf (closure Ω) :=
    ((hφsc.mul hψsc).mul (hG2c.comp_continuousOn hwc)).mul
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((haS i j).1.mul (hwvc i)).mul (hwvc j))
  have hΦfc : ContinuousOn Φf (closure Ω) := by
    have hφTs := continuousOn_slice hφTc htU
    have hψTs := continuousOn_slice hψTc htU
    have hvTs := continuousOn_slice hvTc htU
    exact ((((hφTs.mul hψsc).mul (hGc.comp_continuousOn hwc)).add
      ((hφsc.mul hψTs).mul (hGc.comp_continuousOn hwc))).add
      ((hφsc.mul (hG1c.comp_continuousOn hwc)).mul (hvTs.sub (hwc.mul hψTs)))).neg.add hqfc
  have hdivΦ : ∀ x ∈ Ω, fderivDivergence F x = Φf x := fun x hx => by
    rw [hpt x hx, hφTeq x hx, hψTeq x hx, hvTeq x hx]
    simp only [Φf, qf, bil, hwveq x hx]
  -- `F · n = 0` on `∂Ω`
  have hbd : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫ = 0 := by
    intro x hx
    have hxt : (x, t) ∈ frontier Ω ×ˢ (univ : Set ℝ) := ⟨hx, htU⟩
    set n : E := inwardUnitNormal Ω x
    have B1 : ∑ i, n i * Pf i x = p0 (x, t) * φs x := by
      have h2 : ∑ i, (-n) i * Pf i x + p0 (x, t) * φs x = 0 := hφbc (x, t) hxt
      simp only [PiLp.neg_apply, neg_mul, sum_neg_distrib] at h2
      linarith
    have B2 : ∑ j, n j * Vf j x = p0 (x, t) * vs x := by
      have h2 : ∑ j, (-n) j * Vf j x + p0 (x, t) * vs x = 0 := hvbc (x, t) hxt
      simp only [PiLp.neg_apply, neg_mul, sum_neg_distrib] at h2
      linarith
    have B3 : ∑ j, n j * Sf j x = p0 (x, t) * ψs x := by
      have h2 : ∑ j, (-n) j * Sf j x + p0 (x, t) * ψs x = 0 := hψbc (x, t) hxt
      simp only [PiLp.neg_apply, neg_mul, sum_neg_distrib] at h2
      linarith
    have hin : ⟪F x, n⟫ = φs x * G (w x) * ∑ j, n j * Sf j x +
        φs x * deriv G (w x) * ∑ j, n j * Vf j x -
        φs x * deriv G (w x) * w x * ∑ j, n j * Sf j x - ψs x * G (w x) * ∑ i, n i * Pf i x := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hFapply, mul_sum,
        ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [Fc]; ring
    rw [hin, B1, B2, B3]
    have hw' : w x * ψs x = vs x := div_mul_cancel₀ _ (hψne x (frontier_subset_closure hx))
    linear_combination (-(φs x * deriv G (w x) * p0 (x, t))) * hw'
  -- `∫ div F = 0`
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hΦfc
  have hzero : ∫ x in Ω, fderivDivergence F x = 0 :=
    integral_fderivDivergence_eq_zero hΩ hFc hFd (B := B)
      (fun x hx => by rw [hdivΦ x hx]; exact hB x (subset_closure hx)) hbd
  -- integrate the pointwise identity
  have hdivInt : IntegrableOn (fderivDivergence F) Ω :=
    (integrableOn_of_continuousOn_closure hΩb hΦfc).congr_fun
      (fun x hx => (hdivΦ x hx).symm) hΩo.measurableSet
  have hqInt : IntegrableOn (fun x => φ (x, t) * ψ (x, t) * deriv (deriv G) (v (x, t) / ψ (x, t)) *
      ∑ i, ∑ j, a (x, t) i j *
        fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single j 1)) Ω :=
    (integrableOn_of_continuousOn_closure hΩb hqfc).congr_fun
      (fun x hx => by
        simp only [qf]
        congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [hwveq' x hx i, hwveq' x hx j]) hΩo.measurableSet
  have key : ∫ x in Ω, (φ (x, t) * ψ (x, t) * deriv (deriv G) (v (x, t) / ψ (x, t)) *
      ∑ i, ∑ j, a (x, t) i j *
        fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single j 1) -
      fderivDivergence F x) =
      ∫ x in Ω, φ (x, t) * ψ (x, t) * deriv (deriv G) (v (x, t) / ψ (x, t)) *
      ∑ i, ∑ j, a (x, t) i j *
        fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single j 1) := by
    rw [integral_sub hqInt hdivInt, hzero, sub_zero]
  rw [← key]
  refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
  have hne := hψne x (subset_closure hx)
  have hp := hpt x hx
  simp only [bil, w, φs, ψs, e] at hp
  rw [hp]
  have hq : ψ (x, t) * ((deriv (fun s => v (x, s)) t * ψ (x, t) -
      v (x, t) * deriv (fun s => ψ (x, s)) t) / ψ (x, t) ^ 2) =
      deriv (fun s => v (x, s)) t - v (x, t) / ψ (x, t) * deriv (fun s => ψ (x, s)) t := by
    have hne' : ψ (x, t) ≠ 0 := hne
    field_simp
  linear_combination (φ (x, t) * deriv G (v (x, t) / ψ (x, t))) * hq

end ReactionDiffusionLib.LamLou.Internal.Ch04Adj

end
