/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.BackwardFirstOrderDecay
public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSuperRightBlock

/-!
# Bootstrap of the decay rate of `W`

Abstract setting on `[ξ₀, ∞)`: `W ≥ 0` with `W' = Z − γW`, and `Z` bounded with
`Z' = ρZ + g/d`, where `ρ, γ, d > 0` and `|g| ≤ Ae^{−λξ} + rW²`. For a Lotka–Volterra wave,
`W = 1 − V`, `Z = W' + γW`, and `g = −rβUV − rW²` (see `TailFactorizationW`).

* `boot_step`: `W ≤ Me^{−σξ}` gives `W ≤ M'e^{−min(2σ, τ)ξ}` for `0 ≤ σ` and `τ < γ`, `τ ≤ λ`;
* `W_le_exp_bootstrap`: starting from any exponential rate, `W ≤ Me^{−τξ}`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

variable {W W' Z Z' g : ℝ → ℝ} {ρ γ d lam A r B ξ₀ : ℝ}

/-- **One bootstrap step.** -/
private theorem boot_step (hρ : 0 < ρ) (hd : 0 < d) (hA : 0 ≤ A) (hr : 0 ≤ r) (h₀ : 0 ≤ ξ₀)
    (hW : ∀ x, ξ₀ ≤ x → HasDerivAt W (W' x) x) (hWZ : ∀ x, ξ₀ ≤ x → W' x = Z x - γ * W x)
    (hZ : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x)
    (hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + g x / d) (hZB : ∀ x, ξ₀ ≤ x → |Z x| ≤ B)
    (hW0 : ∀ x, ξ₀ ≤ x → 0 ≤ W x)
    (hg : ∀ x, ξ₀ ≤ x → |g x| ≤ A * Real.exp (-(lam * x)) + r * W x ^ 2)
    {σ τ M : ℝ} (hσ : 0 ≤ σ) (hτγ : τ < γ) (hτl : τ ≤ lam) (hτ : 0 ≤ τ)
    (hWM : ∀ x, ξ₀ ≤ x → W x ≤ M * Real.exp (-(σ * x))) :
    ∃ M', 0 ≤ M' ∧ ∀ x, ξ₀ ≤ x → W x ≤ M' * Real.exp (-(min (2 * σ) τ * x)) := by
  set σ' := min (2 * σ) τ with hσ'
  have hσ'0 : 0 ≤ σ' := le_min (by linarith) hτ
  -- `|g/d| ≤ ((A + rM²)/d) e^{−σ'x}`
  have hgd : ∀ x, ξ₀ ≤ x → |g x / d| ≤ (A + r * M ^ 2) / d * Real.exp (-(σ' * x)) := by
    intro x hx
    have hx0 : 0 ≤ x := h₀.trans hx
    have h1 := hg x hx
    have hWx := hWM x hx
    have hW0x := hW0 x hx
    have e1 : Real.exp (-(lam * x)) ≤ Real.exp (-(σ' * x)) :=
      expNeg_le_expNeg ((min_le_right _ _).trans hτl) hx0
    have e2 : W x ^ 2 ≤ M ^ 2 * Real.exp (-(σ' * x)) := by
      have h2 : W x ^ 2 ≤ (M * Real.exp (-(σ * x))) ^ 2 := pow_le_pow_left₀ hW0x hWx 2
      have h3 : Real.exp (-(σ * x)) ^ 2 ≤ Real.exp (-(σ' * x)) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; nlinarith [min_le_left (2 * σ) τ])
      calc W x ^ 2 ≤ (M * Real.exp (-(σ * x))) ^ 2 := h2
        _ = M ^ 2 * Real.exp (-(σ * x)) ^ 2 := by ring
        _ ≤ M ^ 2 * Real.exp (-(σ' * x)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg M)
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    calc |g x| ≤ A * Real.exp (-(lam * x)) + r * W x ^ 2 := h1
      _ ≤ A * Real.exp (-(σ' * x)) + r * (M ^ 2 * Real.exp (-(σ' * x))) := by
          gcongr
      _ = (A + r * M ^ 2) / d * Real.exp (-(σ' * x)) * d := by field_simp
  have hZd := backward_decay (f := fun x => g x / d) hρ (by linarith) hZ hZe hgd hZB
  obtain ⟨C, hC⟩ := first_order_decay (Y := W) (Y' := W') (f := Z) (Λ := γ) (σ := σ')
    ((min_le_right _ _).trans_lt hτγ) h₀ hW (fun x hx => by rw [hWZ x hx]; ring) hZd
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  exact (le_abs_self _).trans ((hC x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))

/-- **The bootstrap.** From `W ≤ M₁e^{−ν₁ξ}` (`ν₁ > 0`), `W ≤ Me^{−τξ}` for `0 < τ < γ`,
`τ ≤ λ`. -/
theorem W_le_exp_bootstrap (hρ : 0 < ρ) (hd : 0 < d) (hA : 0 ≤ A) (hr : 0 ≤ r) (h₀ : 0 ≤ ξ₀)
    (hW : ∀ x, ξ₀ ≤ x → HasDerivAt W (W' x) x) (hWZ : ∀ x, ξ₀ ≤ x → W' x = Z x - γ * W x)
    (hZ : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x)
    (hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + g x / d) (hZB : ∀ x, ξ₀ ≤ x → |Z x| ≤ B)
    (hW0 : ∀ x, ξ₀ ≤ x → 0 ≤ W x)
    (hg : ∀ x, ξ₀ ≤ x → |g x| ≤ A * Real.exp (-(lam * x)) + r * W x ^ 2)
    {τ ν₁ M₁ : ℝ} (hτγ : τ < γ) (hτl : τ ≤ lam) (hτ : 0 < τ) (hν₁ : 0 < ν₁) (hM₁ : 0 ≤ M₁)
    (hW1 : ∀ x, ξ₀ ≤ x → W x ≤ M₁ * Real.exp (-(ν₁ * x))) :
    ∃ M, 0 ≤ M ∧ ∀ x, ξ₀ ≤ x → W x ≤ M * Real.exp (-(τ * x)) := by
  set σ₀ := min ν₁ τ with hσ₀
  have hσ₀ : 0 < σ₀ := lt_min hν₁ hτ
  have step : ∀ n : ℕ, ∃ M, 0 ≤ M ∧ ∀ x, ξ₀ ≤ x →
      W x ≤ M * Real.exp (-(min (2 ^ n * σ₀) τ * x)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨M₁, hM₁, fun x hx => (hW1 x hx).trans ?_⟩
      refine mul_le_mul_of_nonneg_left (expNeg_le_expNeg ?_ (h₀.trans hx)) hM₁
      simp only [pow_zero, one_mul]
      exact (min_le_left _ _).trans (min_le_left _ _)
    | succ n ih =>
      obtain ⟨M, hM, hWM⟩ := ih
      obtain ⟨M', hM', hW'⟩ := boot_step hρ hd hA hr h₀ hW hWZ hZ hZe hZB hW0 hg
        (le_min (by positivity) hτ.le) hτγ hτl hτ.le hWM
      have e : min (2 * min (2 ^ n * σ₀) τ) τ = min (2 ^ (n + 1) * σ₀) τ := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), min_assoc,
          min_eq_right (by linarith : τ ≤ 2 * τ), pow_succ]
        ring_nf
      refine ⟨M', hM', fun x hx => ?_⟩
      rw [← e]; exact hW' x hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (τ / σ₀) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨M, hM, hWM⟩ := step n
  have hmin : min (2 ^ n * σ₀) τ = τ := by
    apply min_eq_right
    rw [div_lt_iff₀ hσ₀] at hn; linarith
  exact ⟨M, hM, fun x hx => by simpa [hmin] using hWM x hx⟩

end ReactionDiffusionLib.LV

end
