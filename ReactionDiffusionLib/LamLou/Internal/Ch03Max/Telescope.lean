/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin

/-!
# Linearization of a difference by telescoping (internal)

Lam–Lou, proof of Theorem 3.1.5 (p. 62): `f(u) − f(v) = ∑_ℓ c_ℓ (u_ℓ − v_ℓ)`. Instead of the
printed `c_ℓ = ∫₀¹ D_ℓ f(τu + (1 − τ)v) dτ` we use difference quotients along the coordinate path
`v = z₀, z₁, …, z_K = u`, where `z_j` has the first `j` coordinates of `u` and the others of `v`:
`c_ℓ = (f(z_{ℓ+1}) − f(z_ℓ)) / (u_ℓ − v_ℓ)` (`0` if `u_ℓ = v_ℓ`). Then
* `sub_eq_sum_telCoeff`: `f(u) − f(v) = ∑_ℓ c_ℓ (u_ℓ − v_ℓ)`;
* `telCoeff_nonneg`: `c_ℓ ≥ 0` if `f` is nondecreasing in the `ℓ`-th variable;
* `abs_telCoeff_le`: `|c_ℓ| ≤ B` if `‖Df‖ ≤ B` on a ball containing `u` and `v` (mean value
  theorem).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Max

open Metric

variable {K : ℕ}

/-- The point with the first `j` coordinates of `u` and the remaining ones of `v`. -/
def mixPt (u v : Fin K → ℝ) (j : ℕ) : Fin K → ℝ := fun i => if (i : ℕ) < j then u i else v i

/-- The telescoping difference quotient in the `ℓ`-th variable. -/
noncomputable def telCoeff (F : (Fin K → ℝ) → ℝ) (u v : Fin K → ℝ) (l : Fin K) : ℝ :=
  (F (mixPt u v (l + 1)) - F (mixPt u v l)) / (u l - v l)

theorem mixPt_zero (u v : Fin K → ℝ) : mixPt u v 0 = v := by
  funext i; simp [mixPt]

theorem mixPt_card (u v : Fin K → ℝ) : mixPt u v K = u := by
  funext i; simp [mixPt, i.isLt]

theorem mixPt_apply_self (u v : Fin K → ℝ) (l : Fin K) : mixPt u v l l = v l := by
  simp [mixPt]

theorem mixPt_succ (u v : Fin K → ℝ) (l : Fin K) :
    mixPt u v (l + 1) = Function.update (mixPt u v l) l (u l) := by
  funext i
  rcases eq_or_ne i l with rfl | hi
  · simp [mixPt]
  · have hi' : (i : ℕ) ≠ l := fun h => hi (Fin.ext h)
    simp only [mixPt, Function.update_of_ne hi]
    congr 1
    exact propext ⟨fun h => lt_of_le_of_ne (Nat.lt_succ_iff.1 h) hi', fun h => h.trans
      (Nat.lt_succ_self _)⟩

theorem mixPt_eq_update (u v : Fin K → ℝ) (l : Fin K) :
    mixPt u v l = Function.update (mixPt u v l) l (v l) := by
  rw [← mixPt_apply_self u v l, Function.update_eq_self]

theorem telCoeff_mul (F : (Fin K → ℝ) → ℝ) (u v : Fin K → ℝ) (l : Fin K) :
    telCoeff F u v l * (u l - v l) = F (mixPt u v (l + 1)) - F (mixPt u v l) := by
  by_cases h : u l - v l = 0
  · have huv : u l = v l := sub_eq_zero.1 h
    rw [h, mul_zero, mixPt_succ, huv, ← mixPt_apply_self u v l, Function.update_eq_self,
      sub_self]
  · exact div_mul_cancel₀ _ h

/-- **Telescoping.** `f(u) − f(v) = ∑_ℓ c_ℓ (u_ℓ − v_ℓ)`. -/
theorem sub_eq_sum_telCoeff (F : (Fin K → ℝ) → ℝ) (u v : Fin K → ℝ) :
    F u - F v = ∑ l, telCoeff F u v l * (u l - v l) := by
  simp_rw [telCoeff_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => F (mixPt u v (j + 1)) - F (mixPt u v j)) K,
    Finset.sum_range_sub (fun j => F (mixPt u v j)), mixPt_card, mixPt_zero]

/-- The coefficient is nonnegative if `f` is nondecreasing in the `ℓ`-th variable. -/
theorem telCoeff_nonneg (F : (Fin K → ℝ) → ℝ) (u v : Fin K → ℝ) (l : Fin K)
    (hmono : Monotone fun s => F (Function.update (mixPt u v l) l s)) :
    0 ≤ telCoeff F u v l := by
  unfold telCoeff
  rw [mixPt_succ]
  conv => rhs; arg 1; arg 2; rw [mixPt_eq_update u v l]
  rcases le_total (v l) (u l) with h | h
  · exact div_nonneg (sub_nonneg.2 (hmono h)) (sub_nonneg.2 h)
  · exact div_nonneg_of_nonpos (sub_nonpos.2 (hmono h)) (sub_nonpos.2 h)

theorem mixPt_mem_closedBall {u v : Fin K → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ i, |u i| ≤ R) (hv : ∀ i, |v i| ≤ R) (j : ℕ) :
    mixPt u v j ∈ closedBall (0 : Fin K → ℝ) R := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
  intro i
  simp only [mixPt, Real.norm_eq_abs]
  split_ifs
  · exact hu i
  · exact hv i

theorem norm_mixPt_succ_sub (u v : Fin K → ℝ) (l : Fin K) :
    ‖mixPt u v (l + 1) - mixPt u v l‖ ≤ |u l - v l| := by
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  rw [mixPt_succ, Pi.sub_apply, Real.norm_eq_abs]
  rcases eq_or_ne i l with rfl | hi
  · rw [Function.update_self, mixPt_apply_self]
  · rw [Function.update_of_ne hi, sub_self, abs_zero]
    exact abs_nonneg _

/-- **Bound** by the mean value theorem: if `‖Df‖ ≤ B` on the ball `‖z‖ ≤ R` and `|u_i|, |v_i| ≤ R`,
then `|c_ℓ| ≤ B`. -/
theorem abs_telCoeff_le (F : (Fin K → ℝ) → ℝ) {u v : Fin K → ℝ} {R B : ℝ} (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ R) (hv : ∀ i, |v i| ≤ R)
    (hd : ∀ z ∈ closedBall (0 : Fin K → ℝ) R, DifferentiableAt ℝ F z)
    (hbd : ∀ z ∈ closedBall (0 : Fin K → ℝ) R, ‖fderiv ℝ F z‖ ≤ B) (l : Fin K) :
    |telCoeff F u v l| ≤ B := by
  have hmvt := (convex_closedBall (0 : Fin K → ℝ) R).norm_image_sub_le_of_norm_fderiv_le hd hbd
    (mixPt_mem_closedBall hR hu hv l) (mixPt_mem_closedBall hR hu hv (l + 1))
  rw [Real.norm_eq_abs] at hmvt
  have h2 := hmvt.trans (mul_le_mul_of_nonneg_left (norm_mixPt_succ_sub u v l) hB)
  unfold telCoeff
  rw [abs_div]
  rcases eq_or_ne (u l - v l) 0 with h | h
  · rw [h, abs_zero, div_zero]; exact hB
  · rw [div_le_iff₀ (abs_pos.2 h)]
    exact h2

end ReactionDiffusionLib.LamLou.Internal.Ch03Max
