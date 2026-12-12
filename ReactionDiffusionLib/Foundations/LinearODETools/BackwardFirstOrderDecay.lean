/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.FirstOrderTailDecay

/-!
# The backward first-order equation `Z' = ρZ + f`, `ρ > 0`

For `ρ > 0` the only solutions of `Z' = ρZ + f` that do not grow exponentially are the ones
given by integrating from `+∞`. We use this without improper integrals, by comparison:

* `growth_of_pos`: if `D' ≥ ρD` and `D(x₁) > 0` then `D ≥ D(x₁)(1 + ρ(x − x₁))`;
* `bounded_of_W`: if `W` is bounded and `W' = Z − γW`, then `|Z| ≤ F/ρ` where `|f| ≤ F`;
* `backward_decay`: if `Z` is bounded and `|f| ≤ He^{−σξ}` with `ρ + σ > 0`, then
  `|Z| ≤ H/(ρ + σ) · e^{−σξ}`;
* `nonneg_of_backward`: if `Z` is bounded and `f ≤ 0`, then `Z ≥ 0`.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- **Exponential growth.** If `D' ≥ ρD` on `[x₁, ∞)` with `ρ > 0` and `D(x₁) > 0`, then
`D(x) ≥ D(x₁)(1 + ρ(x − x₁))`. -/
theorem growth_of_pos {D D' : ℝ → ℝ} {ρ x₁ : ℝ} (_hρ : 0 < ρ)
    (hD : ∀ x, x₁ ≤ x → HasDerivAt D (D' x) x) (h : ∀ x, x₁ ≤ x → ρ * D x ≤ D' x)
    (hpos : 0 < D x₁) : ∀ x, x₁ ≤ x → D x₁ * (1 + ρ * (x - x₁)) ≤ D x := by
  intro x hx
  have hφ := le_of_deriv_nonneg_Ici (f := fun y => Real.exp (-(ρ * y)) * D y)
    (fun y hy => (hasDerivAt_expNeg ρ y).mul (hD y hy))
    (fun y hy => by
      have := h y hy
      have he := Real.exp_pos (-(ρ * y))
      nlinarith) le_rfl hx
  -- `D(x) ≥ D(x₁) e^{ρ(x − x₁)}`
  have e : Real.exp (-(ρ * x₁)) = Real.exp (-(ρ * x)) * Real.exp (ρ * (x - x₁)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e] at hφ
  have hx' : D x₁ * Real.exp (ρ * (x - x₁)) ≤ D x := by
    have hp := Real.exp_pos (-(ρ * x))
    nlinarith
  have h1 : 1 + ρ * (x - x₁) ≤ Real.exp (ρ * (x - x₁)) := by
    linarith [Real.add_one_le_exp (ρ * (x - x₁))]
  nlinarith

/-- One side of `bounded_of_W`. -/
theorem bounded_of_W_upper {W W' Z Z' f : ℝ → ℝ} {ρ γ F B ξ₀ : ℝ} (hρ : 0 < ρ)
    (hW : ∀ x, ξ₀ ≤ x → HasDerivAt W (W' x) x) (hWZ : ∀ x, ξ₀ ≤ x → W' x = Z x - γ * W x)
    (hZ : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x) (hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + f x)
    (hf : ∀ x, ξ₀ ≤ x → |f x| ≤ F) (hB : ∀ x, ξ₀ ≤ x → |W x| ≤ B) :
    ∀ x, ξ₀ ≤ x → Z x ≤ F / ρ := by
  intro x₁ hx₁
  by_contra hcon
  push Not at hcon
  set D₁ := Z x₁ - F / ρ with hD₁
  have hD₁0 : 0 < D₁ := by rw [hD₁]; linarith
  have hgrow := growth_of_pos (D := fun x => Z x - F / ρ) hρ
    (fun x hx => (hZ x (hx₁.trans hx)).sub_const _)
    (fun x hx => by
      rw [hZe x (hx₁.trans hx)]
      have := hf x (hx₁.trans hx)
      have : ρ * (F / ρ) = F := by field_simp
      nlinarith [neg_abs_le (f x)]) hD₁0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ξ₀ le_rfl)
  -- `W' ≥ 1` on `[x₂, ∞)`
  set x₂ := x₁ + (|γ| * B + |F / ρ| + 1) / (D₁ * ρ) with hx₂
  have hx₁₂ : x₁ ≤ x₂ := by
    have : 0 ≤ (|γ| * B + |F / ρ| + 1) / (D₁ * ρ) := by positivity
    linarith
  have hW1 : ∀ x, x₂ ≤ x → 1 ≤ W' x := fun x hx => by
    have hx1 : x₁ ≤ x := hx₁₂.trans hx
    have hg := hgrow x hx1
    have hγW : γ * W x ≤ |γ| * B := by
      calc γ * W x ≤ |γ * W x| := le_abs_self _
        _ = |γ| * |W x| := abs_mul _ _
        _ ≤ |γ| * B := mul_le_mul_of_nonneg_left (hB x (hx₁.trans hx1)) (abs_nonneg _)
    have hlin : |γ| * B + |F / ρ| + 1 ≤ D₁ * ρ * (x - x₁) := by
      have : (|γ| * B + |F / ρ| + 1) / (D₁ * ρ) ≤ x - x₁ := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      calc |γ| * B + |F / ρ| + 1 ≤ (x - x₁) * (D₁ * ρ) := this
        _ = D₁ * ρ * (x - x₁) := mul_comm _ _
    rw [hWZ x (hx₁.trans hx1)]
    nlinarith [neg_abs_le (F / ρ), le_abs_self (F / ρ)]
  have hlin := le_of_deriv_ge (m := 1) (fun x hx => hW x ((hx₁.trans hx₁₂).trans hx)) hW1
    (x₂ + 2 * B + 1) (by linarith)
  have h1 := hB x₂ (hx₁.trans hx₁₂)
  have h2 := hB (x₂ + 2 * B + 1) (by linarith)
  rw [abs_le] at h1 h2
  linarith

/-- **`Z` is bounded when `W` is.** -/
theorem bounded_of_W {W W' Z Z' f : ℝ → ℝ} {ρ γ F B ξ₀ : ℝ} (hρ : 0 < ρ)
    (hW : ∀ x, ξ₀ ≤ x → HasDerivAt W (W' x) x) (hWZ : ∀ x, ξ₀ ≤ x → W' x = Z x - γ * W x)
    (hZ : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x) (hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + f x)
    (hf : ∀ x, ξ₀ ≤ x → |f x| ≤ F) (hB : ∀ x, ξ₀ ≤ x → |W x| ≤ B) :
    ∀ x, ξ₀ ≤ x → |Z x| ≤ F / ρ := by
  intro x hx
  have h1 := bounded_of_W_upper hρ hW hWZ hZ hZe hf hB x hx
  have h2 := bounded_of_W_upper (W := fun x => -W x) (W' := fun x => -W' x)
    (Z := fun x => -Z x) (Z' := fun x => -Z' x) (f := fun x => -f x) hρ
    (fun x hx => (hW x hx).neg) (fun x hx => by rw [hWZ x hx]; ring)
    (fun x hx => (hZ x hx).neg) (fun x hx => by rw [hZe x hx]; ring)
    (fun x hx => by simpa using hf x hx) (fun x hx => by simpa using hB x hx) x hx
  rw [abs_le]; constructor <;> linarith

/-- One side of `backward_decay`. -/
theorem backward_decay_upper {Z Z' f : ℝ → ℝ} {ρ σ H B ξ₀ : ℝ} (hρ : 0 < ρ)
    (hρσ : 0 < ρ + σ) (hZ : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x)
    (hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + f x)
    (hf : ∀ x, ξ₀ ≤ x → |f x| ≤ H * Real.exp (-(σ * x))) (hB : ∀ x, ξ₀ ≤ x → |Z x| ≤ B) :
    ∀ x, ξ₀ ≤ x → Z x ≤ H / (ρ + σ) * Real.exp (-(σ * x)) := by
  intro x₁ hx₁
  by_contra hcon
  push Not at hcon
  have hH : 0 ≤ H := by
    have := (abs_nonneg _).trans (hf ξ₀ le_rfl)
    by_contra hn; push Not at hn
    have := mul_neg_of_neg_of_pos hn (Real.exp_pos (-(σ * ξ₀))); linarith
  set K := H / (ρ + σ) with hK
  have hK0 : 0 ≤ K := div_nonneg hH hρσ.le
  have hgrow := growth_of_pos (D := fun x => Z x - K * Real.exp (-(σ * x)))
    (D' := fun x => Z' x - K * (-σ * Real.exp (-(σ * x)))) hρ
    (fun x hx => (hZ x (hx₁.trans hx)).sub ((hasDerivAt_expNeg σ x).const_mul K))
    (fun x hx => by
      rw [hZe x (hx₁.trans hx)]
      have h1 := hf x (hx₁.trans hx)
      have h2 : K * (ρ + σ) = H := by rw [hK]; field_simp
      nlinarith [neg_abs_le (f x), Real.exp_pos (-(σ * x))])
    (by linarith)
  set D₁ := Z x₁ - K * Real.exp (-(σ * x₁))
  have hD₁ : 0 < D₁ := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ξ₀ le_rfl)
  set x := x₁ + (B + 1) / (D₁ * ρ)
  have hx : x₁ ≤ x := by
    have : 0 ≤ (B + 1) / (D₁ * ρ) := by positivity
    linarith
  have hg := hgrow x hx
  have hlin : D₁ * ρ * (x - x₁) = B + 1 := by
    simp only [x]; field_simp; ring
  have := hB x (hx₁.trans hx)
  rw [abs_le] at this
  have := mul_nonneg hK0 (Real.exp_pos (-(σ * x))).le
  nlinarith

/-- **Backward decay.** If `Z' = ρZ + f` with `ρ > 0`, `Z` bounded, `|f| ≤ He^{−σξ}` and
`ρ + σ > 0`, then `|Z| ≤ H/(ρ + σ) · e^{−σξ}` on `[ξ₀, ∞)`. -/
theorem backward_decay {Z Z' f : ℝ → ℝ} {ρ σ H B ξ₀ : ℝ} (hρ : 0 < ρ) (hρσ : 0 < ρ + σ)
    (hZ : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x) (hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + f x)
    (hf : ∀ x, ξ₀ ≤ x → |f x| ≤ H * Real.exp (-(σ * x))) (hB : ∀ x, ξ₀ ≤ x → |Z x| ≤ B) :
    ∀ x, ξ₀ ≤ x → |Z x| ≤ H / (ρ + σ) * Real.exp (-(σ * x)) := by
  intro x hx
  have h1 := backward_decay_upper hρ hρσ hZ hZe hf hB x hx
  have h2 := backward_decay_upper (Z := fun x => -Z x) (Z' := fun x => -Z' x)
    (f := fun x => -f x) hρ hρσ (fun x hx => (hZ x hx).neg)
    (fun x hx => by rw [hZe x hx]; ring) (fun x hx => by simpa using hf x hx)
    (fun x hx => by simpa using hB x hx) x hx
  rw [abs_le]; constructor <;> linarith

/-- **Sign.** If `Z' = ρZ + f` with `ρ > 0`, `Z` bounded and `f ≤ 0`, then `Z ≥ 0`. -/
theorem nonneg_of_backward {Z Z' f : ℝ → ℝ} {ρ B ξ₀ : ℝ} (hρ : 0 < ρ)
    (hZ : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x) (hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + f x)
    (hf : ∀ x, ξ₀ ≤ x → f x ≤ 0) (hB : ∀ x, ξ₀ ≤ x → |Z x| ≤ B) :
    ∀ x, ξ₀ ≤ x → 0 ≤ Z x := by
  intro x₁ hx₁
  by_contra hcon
  push Not at hcon
  have hgrow := growth_of_pos (D := fun x => -Z x) (D' := fun x => -Z' x) hρ
    (fun x hx => (hZ x (hx₁.trans hx)).neg)
    (fun x hx => by
      rw [hZe x (hx₁.trans hx)]; have := hf x (hx₁.trans hx); linarith)
    (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ξ₀ le_rfl)
  set D₁ := -Z x₁
  have hD₁ : 0 < D₁ := by linarith
  set x := x₁ + (B + 1) / (D₁ * ρ)
  have hx : x₁ ≤ x := by
    have : 0 ≤ (B + 1) / (D₁ * ρ) := by positivity
    linarith
  have hg := hgrow x hx
  have hlin : D₁ * ρ * (x - x₁) = B + 1 := by
    simp only [x]; field_simp; ring
  have := hB x (hx₁.trans hx)
  rw [abs_le] at this
  nlinarith

end ReactionDiffusionLib.ODE

end
