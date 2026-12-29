/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Derivatives of powers of the positive part (internal)

`x ↦ (max x 0)^(k+2)` is differentiable with derivative `(k + 2) (max x 0)^(k+1)`. Used for the
compactly supported barrier `E^{−m} (1 − |y|²/(R² E))₊⁴` of the expansion-of-positivity
argument (Chen, Ch. 7, Lemma 3.2, with the fourth power in place of the square so that the
barrier is `C²`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.hasDerivAt_posPart_pow`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open Filter Asymptotics
open scoped Topology

/-- `x ↦ (max x 0)^(k+2)` has derivative `(k + 2) (max x 0)^(k+1)` everywhere. -/
theorem hasDerivAt_posPart_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ (k + 2)) (((k + 2 : ℕ) : ℝ) * (max x 0) ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ => (max y 0) ^ (k + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [max_eq_right (le_of_lt hy)]; simp
    rw [max_eq_right hx.le, zero_pow (Nat.succ_ne_zero k), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, zero_pow (Nat.succ_ne_zero k), mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, smul_eq_mul, mul_zero, sub_zero]
    have h1 : (fun y : ℝ => (max y 0) ^ (k + 2)) =O[𝓝 0] fun y => y ^ 2 := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
      have hy1 : |y| < 1 := by simpa using hy
      have hm : |max y 0| ≤ |y| := by
        rcases le_total y 0 with h | h
        · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left h]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
      calc |max y 0| ^ (k + 2) ≤ |y| ^ (k + 2) := pow_le_pow_left₀ (abs_nonneg _) hm _
        _ ≤ |y| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hy1.le (by omega)
    have e : (fun y : ℝ => (max y 0) ^ (k + 2) - 0 ^ (k + 2)) = fun y => (max y 0) ^ (k + 2) := by
      funext y; simp
    rw [e]
    exact h1.trans_isLittleO (isLittleO_pow_id (by norm_num))
  · have hev : (fun y : ℝ => (max y 0) ^ (k + 2)) =ᶠ[𝓝 x] fun y => y ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [max_eq_left (le_of_lt hy)]
    rw [max_eq_left hx.le]
    exact (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq hev |>.congr_deriv (by
      push_cast; ring_nf)

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
