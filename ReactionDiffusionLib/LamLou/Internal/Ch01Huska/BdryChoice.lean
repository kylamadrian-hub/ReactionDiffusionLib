/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The choice of the cutoff ball at a boundary point (internal)

Elementary inequalities for the cutoff ball `B(x̃, ρ)`, `x̃ = x₀ + s ν₀`, `ρ = s (1 + θ²/4)`, at a
boundary point `x₀` with inward normal `ν₀`, when `Ω̄` is trapped between the paraboloids
`⟪x − x₀, ν₀⟫ = ± K ‖x − x₀‖²` and `s K ≤ 1/4`:

* `norm_sub_le_of_trap`: boundary points in `B̄(x̃, s(1 + θ²/2))` are within `2θs` of `x₀`;
* `cutoff_ge_of_trap`: on `Ω̄ ∩ B(x₀, θ s/4)` the cutoff `1 − ‖x − x̃‖²/ρ²` is at least `θ²/4`;
* `inner_ge_of_dir`: a unit direction `d` close to a unit `e` with `⟪e, ν₀⟫ ≤ −κ` (`θ = κ/4`)
  satisfies `⟪d, y − x̃⟫ ≥ s κ / 4` at such boundary points;
* `norm_div_sub_div_le`: `‖a/‖a‖ − b/‖b‖‖ ≤ 2 ‖a − b‖ / ‖b‖`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_sub_le_of_trap {x₀ ν y : E} {s K θ : ℝ} (hs : 0 < s) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hsK : s * K ≤ 1 / 4) (hν : ‖ν‖ = 1)
    (htr : ⟪y - x₀, ν⟫ ≤ K * ‖y - x₀‖ ^ 2) (hy : ‖y - (x₀ + s • ν)‖ ≤ s * (1 + θ ^ 2 / 2)) :
    ‖y - x₀‖ ≤ 2 * θ * s := by
  have e : y - (x₀ + s • ν) = (y - x₀) - s • ν := by abel
  rw [e] at hy
  have h1 : ‖(y - x₀) - s • ν‖ ^ 2 ≤ (s * (1 + θ ^ 2 / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [@norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs.le, hν, real_inner_smul_right] at h1
  have h2 : ‖y - x₀‖ ^ 2 ≤ 4 * θ ^ 2 * s ^ 2 := by
    have h3 : s * ⟪y - x₀, ν⟫ ≤ s * (K * ‖y - x₀‖ ^ 2) := mul_le_mul_of_nonneg_left htr hs.le
    have h4 : 0 ≤ θ ^ 4 := by positivity
    have h5 : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one hθ hθ1 (by norm_num)
    nlinarith [sq_nonneg ‖y - x₀‖]
  have h6 : (2 * θ * s) ^ 2 = 4 * θ ^ 2 * s ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1
    (h6 ▸ h2)

theorem cutoff_ge_of_trap {x₀ ν x : E} {s K θ : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hsK : s * K ≤ 1 / 4) (hν : ‖ν‖ = 1)
    (htr : -(K * ‖x - x₀‖ ^ 2) ≤ ⟪x - x₀, ν⟫) (hx : ‖x - x₀‖ < θ * s / 4) :
    θ ^ 2 / 4 ≤ 1 - ‖x - (x₀ + s • ν)‖ ^ 2 / (s * (1 + θ ^ 2 / 4)) ^ 2 := by
  have e : x - (x₀ + s • ν) = (x - x₀) - s • ν := by abel
  rw [e, @norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs.le, hν, real_inner_smul_right]
  have hρ : 0 < (s * (1 + θ ^ 2 / 4)) ^ 2 := by positivity
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hρ]
  have hx2 : ‖x - x₀‖ ^ 2 ≤ θ ^ 2 * s ^ 2 / 16 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
    calc ‖x - x₀‖ ^ 2 ≤ (θ * s / 4) ^ 2 := this
      _ = θ ^ 2 * s ^ 2 / 16 := by ring
  have h3 : -(s * ⟪x - x₀, ν⟫) ≤ s * (K * ‖x - x₀‖ ^ 2) := by nlinarith
  have h4 : s * (K * ‖x - x₀‖ ^ 2) ≤ ‖x - x₀‖ ^ 2 / 4 := by nlinarith [sq_nonneg ‖x - x₀‖]
  have h5 : 0 ≤ θ ^ 4 := by positivity
  have h6 : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one hθ.le hθ1 (by norm_num)
  nlinarith [sq_nonneg ‖x - x₀‖]

theorem inner_ge_of_dir {x₀ ν y d e : E} {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (he : ‖e‖ = 1) (heν : ⟪e, ν⟫ ≤ -κ)
    (hde : ‖d - e‖ ≤ κ / 8) (hy0 : ‖y - x₀‖ ≤ 2 * (κ / 4) * s)
    (hy1 : ‖y - (x₀ + s • ν)‖ ≤ 2 * s) :
    s * κ / 4 ≤ ⟪d, y - (x₀ + s • ν)⟫ := by
  have e1 : y - (x₀ + s • ν) = (y - x₀) - s • ν := by abel
  have h1 : ⟪e, y - (x₀ + s • ν)⟫ ≥ s * κ / 2 := by
    rw [e1, inner_sub_right, real_inner_smul_right]
    have := real_inner_le_norm e (y - x₀)
    have h2 : -‖y - x₀‖ ≤ ⟪e, y - x₀⟫ := by
      have := abs_real_inner_le_norm e (y - x₀)
      rw [he, one_mul] at this
      linarith [neg_abs_le ⟪e, y - x₀⟫]
    nlinarith
  have h3 : |⟪d - e, y - (x₀ + s • ν)⟫| ≤ κ / 8 * (2 * s) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul hde hy1 (norm_nonneg _) (by positivity)
  have h4 : ⟪d, y - (x₀ + s • ν)⟫ = ⟪e, y - (x₀ + s • ν)⟫ + ⟪d - e, y - (x₀ + s • ν)⟫ := by
    rw [inner_sub_left]; ring
  rw [h4]
  have := neg_abs_le ⟪d - e, y - (x₀ + s • ν)⟫
  nlinarith

theorem norm_div_sub_div_le {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • a := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb'.le), Real.norm_eq_abs]
  have h1 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖a‖ = |‖b‖ - ‖a‖| / ‖b‖ := by
    rw [inv_sub_inv ha'.ne' hb'.ne', abs_div, abs_of_pos (mul_pos ha' hb')]
    field_simp
  rw [h1]
  have h2 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  rw [inv_mul_eq_div]
  have : |‖b‖ - ‖a‖| / ‖b‖ ≤ ‖a - b‖ / ‖b‖ := div_le_div_of_nonneg_right h2 hb'.le
  linarith [show 2 * ‖a - b‖ / ‖b‖ = ‖a - b‖ / ‖b‖ + ‖a - b‖ / ‖b‖ by ring]

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
