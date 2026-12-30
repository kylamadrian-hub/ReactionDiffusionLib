/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIPieces
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Smoothing a concave kink from below

Internal lemmas for Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a
competition–diffusion model with three species* (arXiv:1910.04217v2), Definition 2.1, p. 12: a
minimum of two classical sub-solutions is replaced by the `C¹` function
`(P₁ + P₂)/2 − huber δ ((P₁ − P₂)/2)`, which equals `min(P₁, P₂)` where `|P₁ − P₂| ≥ 2δ`.

* `huber`: `x²/(2δ) + δ/2` for `|x| ≤ δ`, `|x|` otherwise; `hasDerivAt_huber` with slope
  `huberDeriv δ x ∈ [−1, 1]`;
* `huber_residual_nonneg`: `huber δ x − x · huberDeriv δ x ≥ 0`;
* `smooth_residual_le`: the residual of the smoothed function is at most the convex combination
  of the residuals of `P₁`, `P₂` (convexity of `q ↦ d q²`).
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set

/-- The Huber function. -/
noncomputable def huber (δ : ℝ) (x : ℝ) : ℝ :=
  if x ≤ -δ then -x else if x ≤ δ then x ^ 2 / (2 * δ) + δ / 2 else x

/-- Its slope. -/
noncomputable def huberDeriv (δ : ℝ) (x : ℝ) : ℝ :=
  if x ≤ -δ then -1 else if x ≤ δ then x / δ else 1

theorem hasDerivAt_huber {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (huber δ) (huberDeriv δ x) x := by
  have hq : ∀ y, HasDerivAt (fun x : ℝ => x ^ 2 / (2 * δ) + δ / 2) (y / δ) y := fun y => by
    have := ((hasDerivAt_pow 2 y).div_const (2 * δ)).add_const (δ / 2)
    convert this using 1
    field_simp
    ring
  have hin : ∀ y, HasDerivAt (fun x : ℝ => if x ≤ δ then x ^ 2 / (2 * δ) + δ / 2 else x)
      (if y ≤ δ then y / δ else 1) y := fun y =>
    hasDerivAt_ite_le (by field_simp; ring) (hq y) (hasDerivAt_id y)
      (fun hy => by rw [hy]; field_simp)
  have hout := hasDerivAt_ite_le (a := -δ) (g := fun x => -x)
    (h := fun x : ℝ => if x ≤ δ then x ^ 2 / (2 * δ) + δ / 2 else x)
    (by
      show -(-δ) = if -δ ≤ δ then (-δ) ^ 2 / (2 * δ) + δ / 2 else -δ
      rw [ite_eq_left (by linarith : -δ ≤ δ)]
      field_simp; ring)
    (hasDerivAt_neg x) (hin x) (fun hx => by
      rw [hx, ite_eq_left (by linarith : -δ ≤ δ)]
      field_simp)
  exact hout

theorem huberDeriv_mem {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    -1 ≤ huberDeriv δ x ∧ huberDeriv δ x ≤ 1 := by
  unfold huberDeriv
  split_ifs with h1 h2
  · norm_num
  · push Not at h1
    constructor
    · rw [le_div_iff₀ hδ]; linarith
    · rw [div_le_iff₀ hδ]; linarith
  · norm_num

theorem huber_residual_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ huber δ x - x * huberDeriv δ x := by
  unfold huber huberDeriv
  split_ifs with h1 h2
  · ring_nf; exact le_rfl
  · push Not at h1
    have : x ^ 2 ≤ δ ^ 2 := by nlinarith
    have e : x ^ 2 / (2 * δ) + δ / 2 - x * (x / δ) = (δ ^ 2 - x ^ 2) / (2 * δ) := by
      field_simp; ring
    rw [e]; apply div_nonneg <;> nlinarith
  · ring_nf; exact le_rfl

theorem huber_ge_abs {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |x| ≤ huber δ x := by
  unfold huber
  split_ifs with h1 h2
  · rw [abs_of_neg (by linarith)]
  · have : 0 ≤ (|x| - δ) ^ 2 / (2 * δ) := by positivity
    have e : x ^ 2 / (2 * δ) + δ / 2 - |x| = (|x| - δ) ^ 2 / (2 * δ) := by
      rw [← sq_abs x]; field_simp; ring
    linarith
  · push Not at h2; rw [abs_of_pos (by linarith)]

theorem huber_le_abs_add {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : huber δ x ≤ |x| + δ / 2 := by
  unfold huber
  split_ifs with h1 h2
  · rw [abs_of_neg (by linarith)]; linarith
  · push Not at h1
    have : x ^ 2 / (2 * δ) ≤ |x| := by
      rw [div_le_iff₀ (by positivity)]
      have : |x| ≤ δ := abs_le.2 ⟨by linarith, h2⟩
      nlinarith [abs_nonneg x, sq_abs x]
    linarith
  · push Not at h2; rw [abs_of_pos (by linarith)]; linarith

/-- **Residual of the smoothing.** With `x = (P₁ − P₂)/2`, `S = (P₁ + P₂)/2 − f(x)`,
`S' = θ p₁ + (1 − θ) p₂` (`θ = (1 − f'(x))/2 ∈ [0, 1]`) and `f(x) − x f'(x) ≥ 0`, the residual of
`S` is at most the convex combination of the residuals of `P₁`, `P₂`. -/
theorem smooth_residual_le {d s P₁ P₂ p₁ p₂ f f' R₀ : ℝ} (hd : 0 ≤ d) (hf' : -1 ≤ f' ∧ f' ≤ 1)
    (hres : 0 ≤ f - (P₁ - P₂) / 2 * f') :
    ((P₁ + P₂) / 2 - f) - s * ((1 - f') / 2 * p₁ + (1 + f') / 2 * p₂) +
        d * ((1 - f') / 2 * p₁ + (1 + f') / 2 * p₂) ^ 2 + R₀ ≤
      (1 - f') / 2 * (P₁ - s * p₁ + d * p₁ ^ 2 + R₀) +
        (1 + f') / 2 * (P₂ - s * p₂ + d * p₂ ^ 2 + R₀) := by
  have hθ : 0 ≤ (1 - f') / 2 * ((1 + f') / 2) := by
    apply mul_nonneg <;> linarith [hf'.1, hf'.2]
  have hconv : d * ((1 - f') / 2 * p₁ + (1 + f') / 2 * p₂) ^ 2 ≤
      (1 - f') / 2 * (d * p₁ ^ 2) + (1 + f') / 2 * (d * p₂ ^ 2) := by
    have : (1 - f') / 2 * (d * p₁ ^ 2) + (1 + f') / 2 * (d * p₂ ^ 2) -
        d * ((1 - f') / 2 * p₁ + (1 + f') / 2 * p₂) ^ 2 =
        d * ((1 - f') / 2 * ((1 + f') / 2)) * (p₁ - p₂) ^ 2 := by ring
    have : 0 ≤ d * ((1 - f') / 2 * ((1 + f') / 2)) * (p₁ - p₂) ^ 2 := by positivity
    linarith
  nlinarith

end LiuLiuLam.Internal
