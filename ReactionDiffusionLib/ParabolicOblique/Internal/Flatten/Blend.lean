/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.BoundaryClass

/-!
# Globally defined boundary coefficients by blending with a constant

Flattening layer of the bounded-domain assembly. A boundary coefficient `f(t, y′)` that is only
controlled for `y′` in a ball `S = B_{2ρ}(y₀′)` (bounded, Lipschitz in `y′`, Hölder in `t` there)
is replaced by the blend `χ(y′) f(t, y′) + (1 − χ(y′)) b` with a constant `b` and the Lipschitz
cut-off `χ = clamp(2 − |y′ − y₀′|/ρ, 0, 1)` (`ballCut`), equal to `1` on `B̄_ρ(y₀′)` and `0`
off `S`. The blend is defined everywhere, lies in the class `M_θ(K, L, H)` of
`BoundaryStraightening.IsBoundaryCoeff` (`isBoundaryCoeff_blend`), agrees with `f` on `B̄_ρ(y₀′)`
(`blend_eq_of_mem`), and keeps a lower bound `c ≤ f`, `c ≤ b` (`le_blend`); the last point keeps
the obliqueness `β̂^0 ≥ δ′` after blending.

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems; local straightening and extension
  of the boundary data).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open Set Metric ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped NNReal

variable {E : Type*}

/-- The blend `χ(y′) f(t, y′) + (1 − χ(y′)) b`. -/
def blend (χ : E → ℝ) (f : ℝ × E → ℝ) (b : ℝ) (q : ℝ × E) : ℝ :=
  χ q.2 * f q + (1 - χ q.2) * b

theorem blend_eq_of_mem {χ : E → ℝ} {f : ℝ × E → ℝ} {b : ℝ} {q : ℝ × E} (h : χ q.2 = 1) :
    blend χ f b q = f q := by
  simp [blend, h]

theorem le_blend {χ : E → ℝ} (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) {S : Set E}
    (hχS : ∀ y ∉ S, χ y = 0) {f : ℝ × E → ℝ} {b c : ℝ} (hb : c ≤ b)
    (hf : ∀ t, ∀ y ∈ S, c ≤ f (t, y)) (q : ℝ × E) : c ≤ blend χ f b q := by
  obtain ⟨t, y⟩ := q
  simp only [blend]
  by_cases hy : y ∈ S
  · have h1 := hf t y hy
    have := hχ0 y
    have := hχ1 y
    nlinarith
  · rw [hχS y hy]; simpa using hb

variable [NormedAddCommGroup E]

/-- **The blend is a boundary coefficient.** -/
theorem isBoundaryCoeff_blend {χ : E → ℝ} (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    {Lχ : ℝ≥0} (hχL : LipschitzWith Lχ χ) {S : Set E} (hχS : ∀ y ∉ S, χ y = 0)
    {f : ℝ × E → ℝ} {b θ K L H : ℝ} (hK0 : 0 ≤ K) (hL0 : 0 ≤ L) (hH0 : 0 ≤ H)
    (hfK : ∀ t, ∀ y ∈ S, |f (t, y)| ≤ K)
    (hfL : ∀ t, ∀ y ∈ S, ∀ y' ∈ S, |f (t, y) - f (t, y')| ≤ L * ‖y - y'‖)
    (hfH : ∀ t t', ∀ y ∈ S, |f (t, y) - f (t', y)| ≤ H * |t - t'| ^ θ) :
    IsBoundaryCoeff θ (K + |b|) (L + (K + |b|) * Lχ) H (blend χ f b) := by
  -- `blend = χ (f − b) + b`
  have e : ∀ q : ℝ × E, blend χ f b q = χ q.2 * (f q - b) + b := fun q => by
    simp only [blend]; ring
  have hFK : ∀ t, ∀ y ∈ S, |f (t, y) - b| ≤ K + |b| := fun t y hy =>
    (abs_sub _ _).trans (add_le_add (hfK t y hy) le_rfl)
  have hKb : 0 ≤ K + |b| := add_nonneg hK0 (abs_nonneg _)
  have hχd : ∀ y y', |χ y - χ y'| ≤ Lχ * ‖y - y'‖ := fun y y' => by
    rw [← Real.dist_eq, ← dist_eq_norm]; exact hχL.dist_le_mul y y'
  refine ⟨fun q => ?_, fun t y y' => ?_, fun t t' y => ?_⟩
  · obtain ⟨t, y⟩ := q
    simp only [blend]
    have h0 := hχ0 y
    have h1 := hχ1 y
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - χ y)]
    by_cases hy : y ∈ S
    · have := hfK t y hy
      nlinarith [abs_nonneg b, abs_nonneg (f (t, y))]
    · rw [hχS y hy]
      simp only [zero_mul, sub_zero, one_mul, zero_add]
      linarith
  · rw [e, e]
    simp only [add_sub_add_right_eq_sub]
    by_cases hy : y ∈ S <;> by_cases hy' : y' ∈ S
    · calc |χ y * (f (t, y) - b) - χ y' * (f (t, y') - b)|
          = |χ y * (f (t, y) - f (t, y')) + (χ y - χ y') * (f (t, y') - b)| := by ring_nf
        _ ≤ |χ y * (f (t, y) - f (t, y'))| + |(χ y - χ y') * (f (t, y') - b)| := abs_add_le _ _
        _ ≤ 1 * (L * ‖y - y'‖) + Lχ * ‖y - y'‖ * (K + |b|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ0 y)]
          exact add_le_add (mul_le_mul (hχ1 y) (hfL t y hy y' hy') (abs_nonneg _) zero_le_one)
            (mul_le_mul (hχd y y') (hFK t y' hy') (abs_nonneg _) (by positivity))
        _ = (L + (K + |b|) * Lχ) * ‖y - y'‖ := by ring
    · rw [hχS y' hy', zero_mul, sub_zero]
      calc |χ y * (f (t, y) - b)| = |(χ y - χ y') * (f (t, y) - b)| := by rw [hχS y' hy', sub_zero]
        _ ≤ Lχ * ‖y - y'‖ * (K + |b|) := by
          rw [abs_mul]
          exact mul_le_mul (hχd y y') (hFK t y hy) (abs_nonneg _) (by positivity)
        _ ≤ (L + (K + |b|) * Lχ) * ‖y - y'‖ := by
          nlinarith [norm_nonneg (y - y'), Lχ.2]
    · rw [hχS y hy, zero_mul, zero_sub, abs_neg]
      calc |χ y' * (f (t, y') - b)| = |(χ y' - χ y) * (f (t, y') - b)| := by rw [hχS y hy, sub_zero]
        _ ≤ Lχ * ‖y' - y‖ * (K + |b|) := by
          rw [abs_mul]
          exact mul_le_mul (hχd y' y) (hFK t y' hy') (abs_nonneg _) (by positivity)
        _ ≤ (L + (K + |b|) * Lχ) * ‖y - y'‖ := by
          rw [norm_sub_rev]
          nlinarith [norm_nonneg (y - y'), Lχ.2]
    · rw [hχS y hy, hχS y' hy']
      simp only [zero_mul, sub_self, abs_zero]
      positivity
  · rw [e, e]
    simp only [add_sub_add_right_eq_sub]
    by_cases hy : y ∈ S
    · calc |χ y * (f (t, y) - b) - χ y * (f (t', y) - b)| = χ y * |f (t, y) - f (t', y)| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hχ0 y)]; ring_nf
        _ ≤ 1 * (H * |t - t'| ^ θ) :=
            mul_le_mul (hχ1 y) (hfH t t' y hy) (abs_nonneg _) zero_le_one
        _ = H * |t - t'| ^ θ := one_mul _
    · rw [hχS y hy]
      simp only [zero_mul, sub_self, abs_zero]
      exact mul_nonneg hH0 (Real.rpow_nonneg (abs_nonneg _) _)

/-- The Lipschitz cut-off `χ(y) = clamp(2 − |y − y₀|/ρ, 0, 1)`. -/
noncomputable def ballCut (y₀ : E) (ρ : ℝ) (y : E) : ℝ :=
  min 1 (max 0 (2 - dist y y₀ / ρ))

theorem ballCut_nonneg (y₀ : E) (ρ : ℝ) (y : E) : 0 ≤ ballCut y₀ ρ y :=
  le_min zero_le_one (le_max_left _ _)

theorem ballCut_le_one (y₀ : E) (ρ : ℝ) (y : E) : ballCut y₀ ρ y ≤ 1 := min_le_left _ _

theorem ballCut_eq_one {y₀ : E} {ρ : ℝ} (hρ : 0 < ρ) {y : E} (hy : y ∈ closedBall y₀ ρ) :
    ballCut y₀ ρ y = 1 := by
  rw [mem_closedBall] at hy
  have : dist y y₀ / ρ ≤ 1 := (div_le_one hρ).2 hy
  unfold ballCut
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

theorem ballCut_eq_zero {y₀ : E} {ρ : ℝ} (hρ : 0 < ρ) {y : E} (hy : y ∉ ball y₀ (2 * ρ)) :
    ballCut y₀ ρ y = 0 := by
  rw [mem_ball, not_lt] at hy
  have : 2 ≤ dist y y₀ / ρ := (le_div_iff₀ hρ).2 (by linarith)
  unfold ballCut
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem lipschitzWith_ballCut (y₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (ρ⁻¹).toNNReal (ballCut y₀ ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 : LipschitzWith 1 fun y : E => dist y y₀ := LipschitzWith.dist_left y₀
  have h2 : dist (2 - dist x y₀ / ρ) (2 - dist y y₀ / ρ) ≤ ρ⁻¹ * dist x y := by
    rw [Real.dist_eq, show 2 - dist x y₀ / ρ - (2 - dist y y₀ / ρ) =
      -((dist x y₀ - dist y y₀) * ρ⁻¹) by ring, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hρ),
      mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hρ).le
    have := h1.dist_le_mul x y
    simpa [Real.dist_eq] using this
  have h3 : dist (max 0 (2 - dist x y₀ / ρ)) (max 0 (2 - dist y y₀ / ρ)) ≤ ρ⁻¹ * dist x y := by
    refine le_trans ?_ h2
    rw [Real.dist_eq, Real.dist_eq, max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h4 : dist (ballCut y₀ ρ x) (ballCut y₀ ρ y) ≤
      dist (max 0 (2 - dist x y₀ / ρ)) (max 0 (2 - dist y y₀ / ρ)) := by
    simpa [ballCut, Real.dist_eq] using abs_min_sub_min_le_max (1 : ℝ) (max 0 (2 - dist x y₀ / ρ))
      1 (max 0 (2 - dist y y₀ / ρ))
  rw [Real.coe_toNNReal _ (inv_pos.2 hρ).le]
  exact h4.trans h3

/-- **Global boundary coefficient from a coefficient on a ball.** For `f` bounded, Lipschitz
in `y′` and Hölder in `t` on `ℝ × B_{2ρ}(y₀′)`, the blend with `ballCut y₀′ ρ` and a constant
`b` is in `M_θ(K + |b|, L + (K + |b|)/ρ, H)`, equals `f` on `ℝ × B̄_ρ(y₀′)`, and inherits a
common lower bound of `f` and `b`. -/
theorem isBoundaryCoeff_ballBlend {y₀ : E} {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ × E → ℝ}
    {b θ K L H : ℝ} (hK0 : 0 ≤ K) (hL0 : 0 ≤ L) (hH0 : 0 ≤ H)
    (hfK : ∀ t, ∀ y ∈ ball y₀ (2 * ρ), |f (t, y)| ≤ K)
    (hfL : ∀ t, ∀ y ∈ ball y₀ (2 * ρ), ∀ y' ∈ ball y₀ (2 * ρ),
      |f (t, y) - f (t, y')| ≤ L * ‖y - y'‖)
    (hfH : ∀ t t', ∀ y ∈ ball y₀ (2 * ρ), |f (t, y) - f (t', y)| ≤ H * |t - t'| ^ θ) :
    IsBoundaryCoeff θ (K + |b|) (L + (K + |b|) * (ρ⁻¹).toNNReal) H (blend (ballCut y₀ ρ) f b) ∧
      (∀ t, ∀ y ∈ closedBall y₀ ρ, blend (ballCut y₀ ρ) f b (t, y) = f (t, y)) ∧
      ∀ c : ℝ, c ≤ b → (∀ t, ∀ y ∈ ball y₀ (2 * ρ), c ≤ f (t, y)) →
        ∀ q, c ≤ blend (ballCut y₀ ρ) f b q :=
  ⟨isBoundaryCoeff_blend (ballCut_nonneg y₀ ρ) (ballCut_le_one y₀ ρ)
      (lipschitzWith_ballCut y₀ hρ) (fun _ hy => ballCut_eq_zero hρ hy) hK0 hL0 hH0 hfK hfL hfH,
    fun _ _ hy => blend_eq_of_mem (ballCut_eq_one hρ hy),
    fun _ hcb hcf q => le_blend (ballCut_nonneg y₀ ρ) (ballCut_le_one y₀ ρ)
      (fun _ hy => ballCut_eq_zero hρ hy) hcb hcf q⟩

/-- Non-vacuity: blending the constant `2` with `b = 1` on `ℝ × ℝ` gives a boundary coefficient
equal to `2` on `B̄_1(0)` and `≥ 1` everywhere. -/
example : IsBoundaryCoeff 1 (2 + |(1 : ℝ)|) (2 + (2 + |(1 : ℝ)|) * ((1 : ℝ)⁻¹).toNNReal) 0
      (blend (ballCut (0 : ℝ) 1) (fun _ => 2) 1) ∧
    (∀ t, ∀ y ∈ closedBall (0 : ℝ) 1, blend (ballCut (0 : ℝ) 1) (fun _ => 2) 1 (t, y) = 2) ∧
    ∀ q, (1 : ℝ) ≤ blend (ballCut (0 : ℝ) 1) (fun _ => 2) 1 q := by
  obtain ⟨h1, h2, h3⟩ := isBoundaryCoeff_ballBlend (E := ℝ) (y₀ := 0) (ρ := 1) one_pos
    (f := fun _ => (2 : ℝ)) (b := 1) (θ := 1) (K := 2) (L := 2) (H := 0) (by norm_num)
    (by norm_num) le_rfl (fun _ _ _ => by norm_num) (fun _ _ _ _ _ => by simp)
    (fun _ _ _ _ => by simp)
  refine ⟨h1, h2, h3 1 le_rfl fun _ _ _ => by norm_num⟩

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
