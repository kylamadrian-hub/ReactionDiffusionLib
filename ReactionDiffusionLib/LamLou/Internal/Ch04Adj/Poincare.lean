/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.PoincareSmooth
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The Poincaré–Wirtinger inequality for `C¹(Ω̄)` functions

On a smooth bounded connected domain, `∫_Ω (f − f̄)² ≤ C ∫_Ω Σ_i (∂_i f)²` for every `f` which is
`C¹` in `Ω` and continuous on `Ω̄` with a derivative field continuous on `Ω̄`. From Tau Ceti's
`W^{1,2}` form (`exists_w1pPoincare_of_isSmoothConnectedDomain`), as in
`ParamDependence.poincareWirtinger_of_w1pPoincare` (which asks for `W^{2,p}` weak derivatives).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Adj.exists_poincare_c1`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Adj

open MeasureTheory Filter Set Topology TopologicalSpace TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.ParamDependence ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal Gradient

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Partial derivatives are the coordinates of the gradient. -/
theorem fderiv_single_eq_gradient' (v : E → ℝ) (x : E) (i : Fin N) :
    fderiv ℝ v x (EuclideanSpace.single i 1) = (∇ v x) i := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- **Poincaré–Wirtinger for `C¹(Ω̄)` functions** on a smooth bounded connected domain. -/
theorem exists_poincare_c1 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContDiffOn ℝ 1 f Ω →
      ContinuousOn f (closure Ω) → ContinuousOn Df (closure Ω) →
      (∀ x ∈ Ω, fderiv ℝ f x = Df x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        C * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2 := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.1 hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.1 hΩ).1.isBounded
  obtain ⟨C, hC, h⟩ := exists_w1pPoincare_of_isSmoothConnectedDomain hΩ
  refine ⟨C ^ 2, sq_nonneg _, fun u Du hC1 huc hDuc hD => ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hgrad : ∀ x ∈ Ω, ∀ i, (∇ u x) i = Du x (EuclideanSpace.single i 1) := fun x hx i => by
    rw [← fderiv_single_eq_gradient', hD x hx]
  have hgn : ∀ x ∈ Ω, ‖∇ u x‖ ^ 2 = ∑ i, (Du x (EuclideanSpace.single i 1)) ^ 2 := fun x hx => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hgrad x hx i]
  have hu2 : MemLp u 2 (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn huc
    exact MemLp.of_bound ((huc.mono subset_closure).aestronglyMeasurable hΩo.measurableSet) M
      ((ae_restrict_iff' hΩo.measurableSet).2
        (Eventually.of_forall fun x hx => hM x (subset_closure hx)))
  have hM : ∀ i, ∃ M : ℝ, ∀ x ∈ Ω, |Du x (EuclideanSpace.single i 1)| ≤ M := fun i => by
    have hc : ContinuousOn (fun x => Du x (EuclideanSpace.single i (1 : ℝ))) (closure Ω) :=
      hDuc.clm_apply continuousOn_const
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hc
    exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x (subset_closure hx)⟩
  choose M hMb using hM
  have hgc : ContinuousOn (∇ u) Ω := by
    have h1 := hC1.continuousOn_fderiv_of_isOpen hΩo le_rfl
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn h1)
  have hg2 : MemLp (∇ u) 2 (volume.restrict Ω) := by
    refine MemLp.of_bound (hgc.aestronglyMeasurable hΩo.measurableSet) (√(∑ i, M i ^ 2))
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    rw [← Real.sqrt_sq (norm_nonneg (∇ u x)), hgn x hx]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hMb i x hx) 2
  obtain ⟨U, hUv, hUg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (Omega := (⟨Ω, hΩo⟩ : Opens E)) (p := 2) hC1 hu2 hg2
  have hP := h U
  have hUv' : (W1p.value U : E → ℝ) =ᵐ[volume.restrict Ω] u := hUv
  have hUg' : (W1p.gradient U : E → E) =ᵐ[volume.restrict Ω] ∇ u := hUg
  have havg : ⨍ y in Ω, W1p.value U y = ⨍ y in Ω, u y := by
    rw [setAverage_eq, setAverage_eq, integral_congr_ae hUv']
  have e1 : eLpNorm (fun x => W1p.value U x - ⨍ y in Ω, W1p.value U y) 2 (volume.restrict Ω) =
      eLpNorm (fun x => u x - ⨍ y in Ω, u y) 2 (volume.restrict Ω) := by
    rw [havg]
    exact eLpNorm_congr_ae (hUv'.mono fun x hx => by simp only [hx])
  have e2 : ‖W1p.gradient U‖ₑ = eLpNorm (∇ u) 2 (volume.restrict Ω) := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae hUg'
  rw [e1, e2] at hP
  have hsq := integral_sq_le_of_eLpNorm_le hC (hu2.sub (memLp_const _)) hg2 hP
  rwa [setIntegral_congr_fun hΩo.measurableSet fun x hx => hgn x hx] at hsq

end ReactionDiffusionLib.LamLou.Internal.Ch04Adj

end
