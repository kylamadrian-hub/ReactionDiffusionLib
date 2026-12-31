/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import PaperLib.Analysis.Calculus.FullSpaceDivergence
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ParabolicDomainBridge
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal
import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting

/-!
# A divergence integrates to zero when its normal component vanishes on the boundary

For a smooth bounded connected domain `Ω ⊆ ℝ^N` (any `N`) and a vector field `F` continuous on
`Ω̄`, `C¹` in `Ω`, with bounded divergence, and with `F · n = 0` on `∂Ω`, we have
`∫_Ω div F = 0`. For `N ≥ 2` this is PaperLib's Gauss–Green theorem on `C^{1,α}` domains; for
`N = 1` the domain is an interval and it is the fundamental theorem of calculus; for `N = 0` the
divergence is an empty sum.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.integral_fderivDivergence_eq_zero`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

open MeasureTheory Set TauCeti.PDE
open scoped RealInnerProductSpace NNReal

variable {N : ℕ}

/-- Dimension `N ≥ 2`: Gauss–Green. -/
theorem integral_fderivDivergence_eq_zero_of_two_le (hN : 2 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hFc : ContinuousOn F (closure Ω)) (hFd : ContDiffOn ℝ 1 F Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω, |fderivDivergence F x| ≤ B)
    (hbd : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫ = 0) :
    ∫ x in Ω, fderivDivergence F x = 0 := by
  have h2 := hΩ.toIsC2AlphaDomain hN (α := 1 / 2) (by norm_num)
  have hck := PaperLib.Analysis.PDE.SchauderLayerFoundation.isBoundedCkHolderDomain_one_of_two
    (ObliqueProblem.isBoundedCkHolderDomain_of_isC2AlphaDomain hN (by norm_num) (by norm_num) h2)
  obtain ⟨-, -, hgg⟩ :=
    PaperLib.Analysis.PDE.SchauderLayerFoundation.gaussGreen_ckHolder hck hFc hFd hB
  rw [hgg, euclideanSurfaceMeasure_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  rw [ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal h2, inner_neg_right, hbd x hx,
    neg_zero]

/-- On a smooth bounded connected domain in dimension `1`, the inward unit normal has norm `1`
on the boundary. -/
theorem norm_inwardUnitNormal_of_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsSmoothConnectedDomain Ω) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ frontier Ω) :
    ‖inwardUnitNormal Ω x‖ = 1 := by
  have h1 := Comparison.isC2AlphaDomain_of_smooth hΩ one_pos
  have hn := norm_c1OutwardNormal h1.isC11Domain.isC1Domain hx
  rwa [ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal h1, norm_neg] at hn

/-- The coordinate map `EuclideanSpace ℝ (Fin 1) → ℝ`, as a measurable equivalence. -/
@[expose] noncomputable def coordEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

theorem coordEquiv_apply (y : EuclideanSpace ℝ (Fin 1)) : coordEquiv y = y 0 := rfl

theorem coordEquiv_symm_apply (s : ℝ) (i : Fin 1) : coordEquiv.symm s i = s := by
  have : coordEquiv (coordEquiv.symm s) = s := coordEquiv.apply_symm_apply s
  rw [coordEquiv_apply] at this
  rw [Subsingleton.elim i 0, this]

theorem measurePreserving_coordEquiv : MeasurePreserving coordEquiv :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

theorem eq_coordEquiv_symm (y : EuclideanSpace ℝ (Fin 1)) : y = coordEquiv.symm (y 0) := by
  rw [← coordEquiv_apply, MeasurableEquiv.symm_apply_apply]

/-- The coordinate map as a continuous linear map `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def coordCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 1)

theorem coordCLM_apply (s : ℝ) : coordCLM s = coordEquiv.symm s := by
  ext i
  rw [coordEquiv_symm_apply, Subsingleton.elim i 0]
  simp [coordCLM]

/-- Dimension `1`: the fundamental theorem of calculus on the interval `Ω`. -/
theorem integral_fderivDivergence_eq_zero_of_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsSmoothConnectedDomain Ω) {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hFc : ContinuousOn F (closure Ω)) (hFd : ContDiffOn ℝ 1 F Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω, |fderivDivergence F x| ≤ B)
    (hbd : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫ = 0) :
    ∫ x in Ω, fderivDivergence F x = 0 := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  -- `F = 0` on the boundary
  have hF0 : ∀ x ∈ frontier Ω, F x 0 = 0 := fun x hx => by
    have hn := norm_inwardUnitNormal_of_dim_one hΩ hx
    have hi := hbd x hx
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] at hn
    simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at hi
    rcases mul_eq_zero.mp hi with h | h
    · rw [h] at hn; simp at hn
    · exact h
  obtain ⟨x₀, r, hr, rfl⟩ := PrincipalEigen.exists_eq_ball_of_dim_one hΩo
    (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded (isSmoothConnectedDomain_iff.mp hΩ).2
  set a := x₀ 0 - r
  set b := x₀ 0 + r
  have hab : a ≤ b := by simp only [a, b]; linarith
  set g : ℝ → ℝ := fun s => F (coordEquiv.symm s) 0 with hg
  have hdist : ∀ s : ℝ, dist (coordEquiv.symm s) x₀ = |s - x₀ 0| := fun s => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.dist_eq,
      coordEquiv_symm_apply, abs_abs]
  have hmemIcc : ∀ s ∈ Icc a b, coordEquiv.symm s ∈ closure (Metric.ball x₀ r) := fun s hs => by
    rw [closure_ball x₀ hr.ne', Metric.mem_closedBall, hdist, abs_le]
    simp only [a, b, mem_Icc] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  have hmemIoo : ∀ s ∈ Ioo a b, coordEquiv.symm s ∈ Metric.ball x₀ r := fun s hs => by
    rw [Metric.mem_ball, hdist, abs_lt]
    simp only [a, b, mem_Ioo] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  have hcoordc : Continuous (fun s : ℝ => coordEquiv.symm s) := by
    have : (fun s : ℝ => coordEquiv.symm s) = coordCLM := funext fun s => (coordCLM_apply s).symm
    rw [this]; exact coordCLM.continuous
  have hgc : ContinuousOn g (Icc a b) := by
    have h0 : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous
    exact h0.comp_continuousOn (hFc.comp hcoordc.continuousOn hmemIcc)
  -- derivative of `g`
  have hgd : ∀ s ∈ Ioo a b,
      HasDerivAt g (fderivDivergence F (coordEquiv.symm s)) s := fun s hs => by
    have hm := hmemIoo s hs
    have hFdiff : DifferentiableAt ℝ (fun y => F y 0) (coordEquiv.symm s) := by
      have h1 : DifferentiableAt ℝ F (coordEquiv.symm s) :=
        (hFd.contDiffAt (hΩo.mem_nhds hm)).differentiableAt one_ne_zero
      exact ((EuclideanSpace.proj (0 : Fin 1)).differentiableAt).comp _ h1
    have hc : HasFDerivAt (fun s : ℝ => coordEquiv.symm s) coordCLM s := by
      have : (fun s : ℝ => coordEquiv.symm s) = coordCLM := funext fun s => (coordCLM_apply s).symm
      rw [this]; exact coordCLM.hasFDerivAt
    have := (hFdiff.hasFDerivAt.comp s hc).hasDerivAt
    rw [fderivDivergence_apply, Fin.sum_univ_one]
    convert this using 1
    · rfl
    · rw [ContinuousLinearMap.comp_apply]
      congr 1
      ext i
      rw [Subsingleton.elim i 0]
      simp [coordCLM]
  -- integrability of the derivative on the interval
  have hdivc : ContinuousOn (fderivDivergence F) (Metric.ball x₀ r) :=
    hFd.continuousOn_fderivDivergence hΩo
  have hint : IntervalIntegrable (fun s => fderivDivergence F (coordEquiv.symm s)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine IntegrableOn.of_bound (by simp)
      ((hdivc.comp hcoordc.continuousOn hmemIoo).aestronglyMeasurable measurableSet_Ioo) B ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun s hs => by
      rw [Real.norm_eq_abs]; exact hB _ (hmemIoo s hs)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hgc hgd hint
  have hfa : g a = 0 := by
    refine hF0 _ ⟨hmemIcc a ⟨le_rfl, hab⟩, fun hm => ?_⟩
    rw [hΩo.interior_eq, Metric.mem_ball, hdist] at hm
    simp only [a] at hm
    rw [show x₀ 0 - r - x₀ 0 = -r by ring, abs_neg, abs_of_pos hr] at hm
    exact lt_irrefl _ hm
  have hfb : g b = 0 := by
    refine hF0 _ ⟨hmemIcc b ⟨hab, le_rfl⟩, fun hm => ?_⟩
    rw [hΩo.interior_eq, Metric.mem_ball, hdist] at hm
    simp only [b] at hm
    rw [show x₀ 0 + r - x₀ 0 = r by ring, abs_of_pos hr] at hm
    exact lt_irrefl _ hm
  rw [hfa, hfb, sub_zero, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    at hftc
  have hpre : coordEquiv ⁻¹' Ioo a b = Metric.ball x₀ r := by
    ext y
    rw [mem_preimage, coordEquiv_apply, Metric.mem_ball, eq_coordEquiv_symm y, hdist,
      coordEquiv_symm_apply, abs_lt]
    simp only [a, b, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hchg := measurePreserving_coordEquiv.setIntegral_preimage_emb
    coordEquiv.measurableEmbedding (fun s => fderivDivergence F (coordEquiv.symm s)) (Ioo a b)
  simp only [MeasurableEquiv.symm_apply_apply, hpre] at hchg
  rw [hchg, hftc]

/-- **`∫_Ω div F = 0`** when `F · n = 0` on `∂Ω` (any dimension). -/
theorem integral_fderivDivergence_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hFc : ContinuousOn F (closure Ω)) (hFd : ContDiffOn ℝ 1 F Ω) {B : ℝ}
    (hB : ∀ x ∈ Ω, |fderivDivergence F x| ≤ B)
    (hbd : ∀ x ∈ frontier Ω, ⟪F x, inwardUnitNormal Ω x⟫ = 0) :
    ∫ x in Ω, fderivDivergence F x = 0 := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simp [fderivDivergence_apply]
    · exact integral_fderivDivergence_eq_zero_of_dim_one hΩ hFc hFd hB hbd
  · exact integral_fderivDivergence_eq_zero_of_two_le hN hΩ hFc hFd hB hbd

end ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

end
