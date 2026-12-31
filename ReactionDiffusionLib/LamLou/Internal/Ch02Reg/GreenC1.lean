/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import Mathlib.Analysis.Calculus.Deriv.Slope
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import TauCeti.Analysis.Sobolev.Leibniz
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts

/-!
# Green's first identity with a `C¹` test function (internal)

The variant `NeumannGreenC1` of `ParamDependence.NeumannGreen` in which the function `g`
multiplying `Δu` is only `C¹` in `Ω` with a gradient continuous on `Ω̄` (no second derivatives):
`∫_Ω g Δu = −∫_Ω ∇g · ∇u` for `u ∈ ∩_{1<q<∞} W^{2,q}(Ω)` with `n · ∇u = 0` on `∂Ω`. The proof of
`ParamDependence.ZeroFlux` uses the second derivatives of `g` nowhere (only `g ∈ C¹(Ω)`); this
file repeats it with the weaker hypothesis (`neumannGreenC1_of_isSmoothConnectedDomain`). Used in
the proof of Lam–Lou, Lemma 2.2.14, with `g = u v / ζ` and `g = v log(ζ/u)`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Filter Set Topology TauCeti TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
  ReactionDiffusionLib.LamLou.Internal.ParamDependence
open scoped ENNReal

variable {N : ℕ}

/-- **Green's first identity for the Neumann problem with a `C¹` multiplier** on `Ω`: for
`u ∈ ∩_{1<q<∞} W^{2,q}(Ω)` continuous with continuous gradient on `Ω̄` and `n · ∇u = 0` on `∂Ω`,
and for `g ∈ C¹(Ω)` continuous with gradient `Dg` continuous on `Ω̄`,
`∫_Ω g Δu = −∫_Ω ∇g · ∇u`. -/
@[expose] def NeumannGreenC1 (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ (u g : EuclideanSpace ℝ (Fin N) → ℝ) (Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
    (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q u Du D2u) →
    ContinuousOn u (closure Ω) → (∀ i, ContinuousOn (Du i) (closure Ω)) →
    (∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Du i x = 0) →
    ContinuousOn g (closure Ω) → ContDiffOn ℝ 1 g Ω →
    (∀ x ∈ Ω, ∀ i, fderiv ℝ g x (EuclideanSpace.single i 1) = Dg i x) →
    (∀ i, ContinuousOn (Dg i) (closure Ω)) →
    ∫ x in Ω, g x * ∑ i, D2u i i x = -∫ x in Ω, ∑ i, Dg i x * Du i x

section Domain

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **The weak identity** `∫_Ω χ (g Δu + ∇g · ∇u) = −∫_Ω g ∇u · ∇χ` for `χ ∈ C¹` with compact
support in `Ω`. -/
theorem setIntegral_mul_flux_eq_C1 (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω 2 u Du D2u) (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω))
    (hgC : ContDiffOn ℝ 1 g Ω)
    (hgD : ∀ x ∈ Ω, ∀ i, fderiv ℝ g x (EuclideanSpace.single i 1) = Dg i x)
    (hgc : ContinuousOn g (closure Ω))
    (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω)) {χ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∫ x in Ω, χ x * (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x) =
      -∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
  set O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  have hu' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin N))) 2 u Du D2u := hu
  have hχΩ : ContinuousOn χ (closure Ω) := hχ.continuous.continuousOn
  have hdχ : ∀ i : Fin N, Continuous fun x => fderiv ℝ χ x (EuclideanSpace.single i 1) :=
    fun i => (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key : ∀ i, ∫ x in Ω, χ x * (g x * D2u i i x + Dg i x * Du i x) =
      -∫ x in Ω, g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    intro i
    have H := (hasWeakLineDerivOn_D2u hu' i i).contDiffOn_smul_of_ne_zero hgC one_ne_zero
    have k := PrincipalEigen.setIntegral_mul_eq_neg_of_hasWeakLineDerivOn hΩ H hχ hc hs
    simp only [smul_eq_mul] at k
    rw [← k]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp only [hgD x hx i]
  have h2 : ∀ i, MemLp (D2u i i) 2 (volume.restrict Ω) := fun i => hu.2.2.2.1 i i
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hiL : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun x => χ x * (g x * D2u i i x + Dg i x * Du i x)) Ω := by
    intro i _
    have e1 : IntegrableOn (fun x => (χ x * g x) * D2u i i x) Ω :=
      (PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb (h2 i) (hχΩ.mul hgc)).integrable
        (by norm_num)
    have e2 : IntegrableOn (fun x => χ x * (Dg i x * Du i x)) Ω :=
      integrableOn_of_continuousOn_closure hΩb (hχΩ.mul ((hDgc i).mul (hDuc i)))
    refine (e1.add e2).congr_fun (fun x _ => ?_) hΩ.measurableSet
    simp only [Pi.add_apply]
    ring
  have hiR : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun x => g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1)) Ω :=
    fun i _ => integrableOn_of_continuousOn_closure hΩb
      ((hgc.mul (hDuc i)).mul (hdχ i).continuousOn)
  have eL : ∫ x in Ω, χ x * (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x) =
      ∑ i, ∫ x in Ω, χ x * (g x * D2u i i x + Dg i x * Du i x) := by
    rw [← integral_finsetSum _ hiL]
    congr 1
    ext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  have eR : ∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) =
      ∑ i, ∫ x in Ω, g x * Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    rw [← integral_finsetSum _ hiR]
    congr 1
    ext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [eL, eR, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key i

/-- **Green's identity with vanishing boundary flux.** Let `ρ` be a `C²` defining function of the
bounded open set `Ω` (`ρ > 0` in `Ω`, `ρ ≤ 0` off `Ω`, `∇ρ ≠ 0` on `∂Ω`). If
`u ∈ W^{2,2}(Ω)` has a continuous gradient on `Ω̄` with `∇u · ∇ρ = 0` on `∂Ω`, and
`g ∈ W^{2,2}(Ω)` is continuous with continuous gradient on `Ω̄`, then
`∫_Ω (g Δu + ∇g · ∇u) = 0`. -/
theorem integral_flux_eq_zero_of_definingFunction_C1 (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x)
    (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω 2 u Du D2u) (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω))
    (hflux : ∀ x ∈ frontier Ω, ∑ i, Du i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0)
    (hgC : ContDiffOn ℝ 1 g Ω)
    (hgD : ∀ x ∈ Ω, ∀ i, fderiv ℝ g x (EuclideanSpace.single i 1) = Dg i x)
    (hgc : ContinuousOn g (closure Ω))
    (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω)) :
    ∫ x in Ω, (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x) = 0 := by
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x => g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x
  have hf : IntegrableOn f Ω := by
    have hfin : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hm : MemLp (fun x => ∑ i, D2u i i x) 2 (volume.restrict Ω) :=
      memLp_finsetSum _ fun i _ => hu.2.2.2.1 i i
    exact ((PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb hm hgc).integrable
      (by norm_num)).add (integrableOn_of_continuousOn_closure hΩb
        (continuousOn_finsetSum _ fun i _ => (hDgc i).mul (hDuc i)))
  set χ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k => bdryCutoff ρ (1 / ((k : ℝ) + 1))
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have heq : ∀ k, ∫ x in Ω, χ k x * f x =
      -∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ (χ k) x (EuclideanSpace.single i 1) :=
    fun k => setIntegral_mul_flux_eq_C1 hΩ hΩb hu hDuc hgC hgD hgc hDgc (contDiff_bdryCutoff hρ1)
      (hasCompactSupport_bdryCutoff hΩb hρ.continuous hout (hεpos k))
      (tsupport_bdryCutoff_subset_domain hρ.continuous hout (hεpos k))
  have hR := (tendsto_flux_integral hΩ hΩb hρ hin hout hDuc hgc hflux hgrad).neg
  rw [neg_zero] at hR
  have hL : Tendsto (fun k => ∫ x in Ω, χ k x * f x) atTop (𝓝 (∫ x in Ω, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => ((contDiff_bdryCutoff hρ1).continuous.aestronglyMeasurable).mul
        hf.aestronglyMeasurable) hf.norm (fun k => Eventually.of_forall fun x => ?_)
      ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg bdryCutoff_nonneg]
      exact bdryCutoff_le_one
    · have hρx := hin x hx
      have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ρ x / 2 :=
        (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 _ (half_pos hρx)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
      simp only [χ]
      rw [bdryCutoff_eq_one (hεpos k) (by linarith), one_mul]
  have := tendsto_nhds_unique hL (hR.congr fun k => (heq k).symm)
  exact this

/-- **`NeumannGreenC1` from a defining function**: Green's first identity holds on a bounded open
set with a `C²` defining function `ρ` whose gradient on `∂Ω` is a multiple of the inward unit
normal and does not vanish. -/
theorem neumannGreenC1_of_definingFunction (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x) (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    (hnormal : ∀ x ∈ frontier Ω, ∃ k : ℝ, ∀ i,
      fderiv ℝ ρ x (EuclideanSpace.single i 1) = k * TauCeti.PDE.inwardUnitNormal Ω x i) :
    NeumannGreenC1 Ω := by
  intro u g Du Dg D2u hu _ hDuc hB hgc hgC hgD hDgc
  have hu2 := hu 2 (by norm_num) (by norm_num)
  have hflux : ∀ x ∈ frontier Ω,
      ∑ i, Du i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := hnormal x hx
    simp only [hk]
    have := hB x hx
    calc ∑ i, Du i x * (k * TauCeti.PDE.inwardUnitNormal Ω x i)
        = k * ∑ i, TauCeti.PDE.inwardUnitNormal Ω x i * Du i x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = 0 := by rw [this, mul_zero]
  have h0 := integral_flux_eq_zero_of_definingFunction_C1 hΩ hΩb hρ hin hout hgrad hu2 hDuc
    hflux hgC hgD hgc hDgc
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hm : MemLp (fun x => ∑ i, D2u i i x) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ fun i _ => hu2.2.2.2.1 i i
  have hi1 : IntegrableOn (fun x => g x * ∑ i, D2u i i x) Ω :=
    (PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb hm hgc).integrable (by norm_num)
  have hi2 : IntegrableOn (fun x => ∑ i, Dg i x * Du i x) Ω :=
    integrableOn_of_continuousOn_closure hΩb
      (continuousOn_finsetSum _ fun i _ => (hDgc i).mul (hDuc i))
  rw [integral_add hi1 hi2] at h0
  linarith

end Domain

/-- **Green's first identity for the Neumann problem on smooth bounded domains**, `N ≥ 2`. -/
theorem neumannGreenC1_of_isSmoothBoundedDomain (hN : 2 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    NeumannGreenC1 Ω := by
  obtain ⟨ρ, hρ, hpos, hfr, hneg, hgr⟩ := TauCeti.PDE.exists_globalSmoothDefiningFunction hN hΩ
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hn : ∀ x ∈ frontier Ω, TauCeti.PDE.inwardUnitNormal Ω x = gradient ρ x := fun x hx =>
    TauCeti.PDE.inwardUnitNormal_eq_of_unique (((hgr x hx).2 _).2 rfl)
      fun ν' h => ((hgr x hx).2 ν').1 h
  refine neumannGreenC1_of_definingFunction hΩo hΩ.isBounded (hρ.of_le (by simp)) hpos
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ⟨1, fun i => ?_⟩)
  · by_cases hc : x ∈ closure Ω
    · exact (hfr x ⟨hc, by rwa [hΩo.interior_eq]⟩).le
    · exact (hneg x hc).le
  · have h1 := (hgr x hx).1
    have : ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 = ‖gradient ρ x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [ParamDependence.fderiv_single_eq_gradient]
    rw [this, h1]
    norm_num
  · rw [one_mul, hn x hx, ParamDependence.fderiv_single_eq_gradient]


/-- **Green's first identity for the Neumann problem on an interval** `(a, b) ⊆ ℝ¹`, with the
defining function `ρ(w) = (w₀ − a)(b − w₀)`. -/
theorem neumannGreenC1_interval {a b : ℝ} (hab : a < b) :
    NeumannGreenC1 {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} := by
  set Ω := {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b}
  set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  set ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w => (p w - a) * (b - p w)
  have hp : ∀ w, p w = w 0 := fun w => rfl
  have hΩo : IsOpen Ω :=
    (isOpen_lt continuous_const p.continuous).inter (isOpen_lt p.continuous continuous_const)
  have hΩb : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max |a| |b|, fun w hw => ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
      Real.norm_eq_abs, abs_abs]
    rcases hw with ⟨h1, h2⟩
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  have hρd : ∀ w, HasFDerivAt ρ ((p w - a) • (-p) + (b - p w) • p) w := fun w => by
    have h1 : HasFDerivAt (fun w => p w - a) p w := p.hasFDerivAt.sub_const a
    have h2 : HasFDerivAt (fun w => b - p w) (-p) w := p.hasFDerivAt.const_sub b
    exact h1.mul h2
  have hρ' : ∀ w, fderiv ℝ ρ w (EuclideanSpace.single 0 1) = (b - w 0) - (w 0 - a) := by
    intro w
    rw [(hρd w).fderiv]
    simp [p]
    ring
  have hρC : ContDiff ℝ 2 ρ := by
    have := p.contDiff (n := 2)
    exact (this.sub contDiff_const).mul (contDiff_const.sub this)
  have hfr : ∀ x ∈ frontier Ω, x 0 = a ∨ x 0 = b := by
    intro x hx
    have hcl : closure Ω ⊆ {w : EuclideanSpace ℝ (Fin 1) | a ≤ w 0 ∧ w 0 ≤ b} :=
      closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
        ((isClosed_le continuous_const p.continuous).inter
          (isClosed_le p.continuous continuous_const))
    have h1 := hcl hx.1
    have h2 : x ∉ Ω := fun h => hx.2 (by rw [hΩo.interior_eq]; exact h)
    by_contra hne
    push Not at hne
    exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hne.1), lt_of_le_of_ne h1.2 hne.2⟩
  refine neumannGreenC1_of_definingFunction hΩo hΩb hρC (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => ⟨b - a, fun i => ?_⟩)
  · rcases hx with ⟨h1, h2⟩
    simp only [ρ, hp]
    exact mul_pos (by linarith) (by linarith)
  · simp only [ρ, hp]
    by_cases h1 : a < x 0
    · have h2 : b ≤ x 0 := by
        by_contra h
        exact hx ⟨h1, not_le.1 h⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [Fin.sum_univ_one, hρ']
    rcases hfr x hx with h | h <;> rw [h] <;> nlinarith
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [hρ']
    rcases hfr x hx with h | h
    · rw [TauCeti.PDE.inwardUnitNormal_slab_of_eq_left 0 hab h, h]
      simp
    · rw [TauCeti.PDE.inwardUnitNormal_slab_of_eq_right 0 hab h, h]
      simp

/-- **Green's first identity for the Neumann problem on every smooth bounded connected domain**
(all dimensions). -/
theorem neumannGreenC1_of_isSmoothConnectedDomain {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) : NeumannGreenC1 Ω := by
  obtain ⟨hΩs, hΩc⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.1 hΩ
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · intro u g Du Dg D2u _ _ _ _ _ _ _ _
      simp
    · obtain ⟨a, b, hab, rfl⟩ :=
        ParamDependence.eq_interval_of_isConnected hΩs.isOpen hΩs.isBounded hΩc
      exact neumannGreenC1_interval hab
  · exact neumannGreenC1_of_isSmoothBoundedDomain hN hΩs

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
