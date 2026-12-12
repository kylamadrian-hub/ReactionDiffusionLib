/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DuhamelDriftRepresentation
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# A smooth cutoff

`exists_cutoff`: a `C²` function `χ` with `χ = 1` on `[−1, 1]`, `χ = χ' = χ'' = 0` for
`|x| > 2`, `0 ≤ χ ≤ 1`, and `|χ'| ≤ K₁`, `|χ''| ≤ K₂` (from Mathlib's `ContDiffBump`).
The rescalings `χ(x/R)` have derivatives `χ'(x/R)/R` and `χ''(x/R)/R²`
(`hasDerivAt_cutoff_scale`).
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem exists_cutoff : ∃ χ χ₁ χ₂ : ℝ → ℝ, ∃ K₁ K₂ : ℝ,
    (∀ x, HasDerivAt χ (χ₁ x) x) ∧ (∀ x, HasDerivAt χ₁ (χ₂ x) x) ∧ Continuous χ ∧
    Continuous χ₁ ∧ Continuous χ₂ ∧ (∀ x, |x| ≤ 1 → χ x = 1) ∧
    (∀ x, 2 < |x| → χ x = 0 ∧ χ₁ x = 0 ∧ χ₂ x = 0) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x, |χ₁ x| ≤ K₁) ∧ (∀ x, |χ₂ x| ≤ K₂) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h3 : ContDiff ℝ 3 b := b.contDiff
  have h2 : ContDiff ℝ 2 (deriv b) := h3.deriv'
  have h1 : ContDiff ℝ 1 (deriv (deriv b)) := h2.deriv'
  have hts : tsupport b = Metric.closedBall 0 2 := b.tsupport_eq
  have hout : ∀ x, 2 < |x| → x ∉ tsupport b := fun x hx => by
    rw [hts, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]; exact hx
  have hc0 : HasCompactSupport b := by
    rw [HasCompactSupport, hts]; exact isCompact_closedBall _ _
  have hc1 : HasCompactSupport (deriv b) := hc0.deriv
  have hc2 : HasCompactSupport (deriv (deriv b)) := hc1.deriv
  obtain ⟨K₁, hK₁⟩ := h2.continuous.bounded_above_of_compact_support hc1
  obtain ⟨K₂, hK₂⟩ := h1.continuous.bounded_above_of_compact_support hc2
  refine ⟨b, deriv b, deriv (deriv b), K₁, K₂,
    fun x => ((h3.differentiable (by norm_num)) x).hasDerivAt,
    fun x => ((h2.differentiable (by norm_num)) x).hasDerivAt, h3.continuous, h2.continuous,
    h1.continuous, fun x hx => ?_, fun x hx => ⟨?_, ?_, ?_⟩, fun x => ⟨b.nonneg, b.le_one⟩,
    fun x => by simpa using hK₁ x, fun x => by simpa using hK₂ x⟩
  · apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hx
  · exact image_eq_zero_of_notMem_tsupport (hout x hx)
  · have := hout x hx
    by_contra h
    exact this (support_deriv_subset h)
  · have := hout x hx
    by_contra h
    exact this (tsupport_deriv_subset (support_deriv_subset h))

/-- Derivatives of the rescaled cutoff `χ(x/R)`. -/
theorem hasDerivAt_cutoff_scale {χ χ₁ χ₂ : ℝ → ℝ} (hχ : ∀ x, HasDerivAt χ (χ₁ x) x)
    (hχ₁ : ∀ x, HasDerivAt χ₁ (χ₂ x) x) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (fun x => χ (x / R)) (χ₁ (x / R) / R) x ∧
      HasDerivAt (fun x => χ₁ (x / R) / R) (χ₂ (x / R) / R ^ 2) x := by
  have hl : HasDerivAt (fun x : ℝ => x / R) (1 / R) x := by
    simpa using (hasDerivAt_id x).div_const R
  refine ⟨?_, ?_⟩
  · have := (hχ (x / R)).comp x hl
    exact this.congr_deriv (by field_simp)
  · have := ((hχ₁ (x / R)).comp x hl).div_const R
    exact this.congr_deriv (by field_simp)

end ReactionDiffusionLib.Heat
