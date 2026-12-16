/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.SecondOrder

/-!
# The half-space lift: pointwise bounds of the multipliers

With `s = √λ ≥ 1`, `r = s x_k` and the cut-off `χ` (`liftCut`), the multipliers of the lift are
`m = x_k χ(r)` (`liftMult`), `m₁ = χ(r) + r χ'(r)` (`liftMult1`) and
`m₂ = s (2 χ'(r) + r χ''(r))` (`liftMult2`). Since `χ`, `χ'`, `χ''` vanish for `|r| > 1`
(`liftCut1_of_one_lt_abs`, `liftCut2_of_one_lt_abs`), for `x_k ≥ 0` and a bound `B ≥ 1` of
`|χ'|`, `|χ''|` (`exists_liftCut_bound`):
* `|m| ≤ s⁻¹` (`HalfSpaceLift.abs_liftMult_le`) and `|x_k m| ≤ s⁻¹ · s⁻¹` (`abs_mul_liftMult_le`);
* `|m₁| ≤ 2B` (`abs_liftMult1_le`) and `|x_k m₁| ≤ 2B s⁻¹` (`abs_mul_liftMult1_le`);
* `|m₂| ≤ 3B s` (`abs_liftMult2_le`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open Filter Topology Set

variable {d : ℕ}

theorem liftCut_eventuallyEq_zero {r : ℝ} (hr : 1 < |r|) : liftCut =ᶠ[𝓝 r] fun _ => 0 := by
  have hU : {r' : ℝ | 1 < |r'|} ∈ 𝓝 r := (isOpen_lt continuous_const continuous_abs).mem_nhds hr
  filter_upwards [hU] with r' hr' using liftCut_of_one_le_abs (le_of_lt hr')

theorem liftCut1_eventuallyEq_zero {r : ℝ} (hr : 1 < |r|) : liftCut1 =ᶠ[𝓝 r] fun _ => 0 := by
  have hU : {r' : ℝ | 1 < |r'|} ∈ 𝓝 r := (isOpen_lt continuous_const continuous_abs).mem_nhds hr
  filter_upwards [hU] with r' hr'
  rw [liftCut1, (liftCut_eventuallyEq_zero hr').deriv_eq, deriv_const]

theorem liftCut1_of_one_lt_abs {r : ℝ} (hr : 1 < |r|) : liftCut1 r = 0 :=
  (liftCut1_eventuallyEq_zero hr).eq_of_nhds

theorem liftCut2_of_one_lt_abs {r : ℝ} (hr : 1 < |r|) : liftCut2 r = 0 := by
  rw [liftCut2, (liftCut1_eventuallyEq_zero hr).deriv_eq, deriv_const]

/-- A common bound `B ≥ 1` of `|χ'|` and `|χ''|`. -/
theorem exists_liftCut_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r, |liftCut1 r| ≤ B ∧ |liftCut2 r| ≤ B := by
  have hc1 : HasCompactSupport liftCut1 :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun r hr => by
      refine liftCut1_of_one_lt_abs ?_
      by_contra h
      push Not at h
      exact hr (abs_le.1 h)
  have hc2 : HasCompactSupport liftCut2 :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun r hr => by
      refine liftCut2_of_one_lt_abs ?_
      by_contra h
      push Not at h
      exact hr (abs_le.1 h)
  obtain ⟨B₁, hB₁⟩ := contDiff_liftCut1.continuous.bounded_above_of_compact_support hc1
  obtain ⟨B₂, hB₂⟩ :=
    (contDiff_liftCut1.continuous_deriv (by simp)).bounded_above_of_compact_support hc2
  refine ⟨max 1 (max B₁ B₂), le_max_left _ _, fun r => ⟨?_, ?_⟩⟩
  · exact (by simpa [Real.norm_eq_abs] using hB₁ r : |liftCut1 r| ≤ B₁).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (by simpa [Real.norm_eq_abs, liftCut2] using hB₂ r : |liftCut2 r| ≤ B₂).trans
      ((le_max_right _ _).trans (le_max_right _ _))

variable {B lam : ℝ} (hB1 : 1 ≤ B) (hB : ∀ r, |liftCut1 r| ≤ B ∧ |liftCut2 r| ≤ B)
  (hlam : 1 ≤ lam) (k : Fin d) {z : ℝ × (Fin d → ℝ)} (hz : 0 ≤ z.2 k)
include hB1 hB hlam hz

omit hB1 hB in
theorem abs_mul_liftMult_le :
    |z.2 k * liftMult k lam z| ≤ (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 (by linarith)
  rw [liftMult, abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg (liftCut_nonneg _)]
  by_cases h : 1 ≤ Real.sqrt lam * z.2 k
  · rw [liftCut_of_one_le_abs (by rwa [abs_of_nonneg (by positivity)])]
    simp only [mul_zero]; positivity
  · push Not at h
    have hx : z.2 k ≤ (Real.sqrt lam)⁻¹ := by
      rw [show z.2 k = (Real.sqrt lam)⁻¹ * (Real.sqrt lam * z.2 k) by field_simp]
      exact mul_le_of_le_one_right (by positivity) h.le
    have := liftCut_le_one (Real.sqrt lam * z.2 k)
    calc z.2 k * (z.2 k * liftCut (Real.sqrt lam * z.2 k)) ≤ z.2 k * (z.2 k * 1) := by gcongr
      _ ≤ (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ := by rw [mul_one]; gcongr

theorem abs_liftMult1_le : |liftMult1 k lam z| ≤ 2 * B := by
  have hs : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  set r := Real.sqrt lam * z.2 k with hr
  have hr0 : 0 ≤ r := by positivity
  rw [liftMult1, ← hr]
  by_cases h : 1 < r
  · rw [liftCut_of_one_le_abs (by rw [abs_of_nonneg hr0]; exact h.le),
      liftCut1_of_one_lt_abs (by rwa [abs_of_nonneg hr0])]
    simp; linarith
  · push Not at h
    calc |liftCut r + r * liftCut1 r| ≤ |liftCut r| + |r| * |liftCut1 r| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + 1 * B := by
          rw [abs_of_nonneg (liftCut_nonneg _), abs_of_nonneg hr0]
          gcongr
          · exact liftCut_le_one _
          · exact (hB r).1
      _ ≤ 2 * B := by linarith

theorem abs_mul_liftMult1_le : |z.2 k * liftMult1 k lam z| ≤ 2 * B * (Real.sqrt lam)⁻¹ := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 (by linarith)
  set r := Real.sqrt lam * z.2 k with hr
  have hr0 : 0 ≤ r := by positivity
  by_cases h : 1 < r
  · rw [liftMult1, ← hr, liftCut_of_one_le_abs (by rw [abs_of_nonneg hr0]; exact h.le),
      liftCut1_of_one_lt_abs (by rwa [abs_of_nonneg hr0])]
    simp only [mul_zero, add_zero, abs_zero]; positivity
  · push Not at h
    have hx : z.2 k ≤ (Real.sqrt lam)⁻¹ := by
      rw [show z.2 k = (Real.sqrt lam)⁻¹ * (Real.sqrt lam * z.2 k) by field_simp]
      exact mul_le_of_le_one_right (by positivity) h
    rw [abs_mul, abs_of_nonneg hz, mul_comm (2 * B)]
    exact mul_le_mul hx (abs_liftMult1_le hB1 hB hlam k hz) (abs_nonneg _) (by positivity)

theorem abs_liftMult2_le : |liftMult2 k lam z| ≤ 3 * B * Real.sqrt lam := by
  have hs : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  set r := Real.sqrt lam * z.2 k with hr
  have hr0 : 0 ≤ r := by positivity
  have heq : liftMult2 k lam z = Real.sqrt lam * (2 * liftCut1 r + r * liftCut2 r) := by
    rw [liftMult2, ← hr]; ring
  rw [heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt lam), mul_comm (3 * B)]
  gcongr
  by_cases h : 1 < r
  · rw [liftCut1_of_one_lt_abs (by rwa [abs_of_nonneg hr0]),
      liftCut2_of_one_lt_abs (by rwa [abs_of_nonneg hr0])]
    simp; linarith
  · push Not at h
    calc |2 * liftCut1 r + r * liftCut2 r| ≤ |2 * liftCut1 r| + |r * liftCut2 r| :=
          abs_add_le _ _
      _ = 2 * |liftCut1 r| + |r| * |liftCut2 r| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * B + 1 * B := by
          rw [abs_of_nonneg hr0]
          gcongr
          · exact (hB r).1
          · exact (hB r).2
      _ = 3 * B := by ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
