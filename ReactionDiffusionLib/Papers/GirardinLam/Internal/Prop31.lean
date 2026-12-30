/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.VInvasion
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.SpreadingLower
import ReactionDiffusionLib.Papers.GirardinLam.Internal.T1LowerBound
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Beta

/-!
# Proposition 3.1(1) of Girardin–Lam

Girardin–Lam (arXiv:1803.00454v5), Proposition 3.1(1): for `u₀ ≢ 0` supported in a left
half-line, `v₀ ≢ 0` compactly supported, both in `[0, 1]`, and `2√(rd) > 2`:
* `(u, v) → (1, 0)` on `0 ≤ x < (c_LLW − ε)t` (`spreading_ge_minimal_speed`; stated for every
  `c₀ > 0` below some lower bound `c₁` of the nonnegative wave speeds);
* `(u, v) → (0, 0)` on `x > (2√(rd) + ε)t` (`extinction_ahead`, exponential barriers; only
  `2 ≤ 2√(rd)` is used);
* `(u, v) → (0, 1)` on `(2 + ε)t < x < (2√(rd) − ε)t` (`v_invasion`).

## Main statements

* `extinction_ahead`, `prop3_1_i`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Extinction ahead of `2√(rd)`**: `(u, v) → (0, 0)` on `x > (2√(rd) + ε)t` when
`2 ≤ 2√(rd)`. This is the third limit of `thm1_1_ii` and `thm1_1_iii`. -/
theorem extinction_ahead (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hu₀supp : ∃ x₀, tsupport u₀ ⊆ Iic x₀)
    (hv₀supp : HasCompactSupport v₀) (hrd : 2 ≤ 2 * Real.sqrt (r * d)) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
      |u t x| + |v t x| ≤ η := by
  intro ε hε η hη
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨x₁, hx₁⟩ := u_le_exp hd hr ha hb hu₀I hv₀I hsol hu₀supp
  set c₁ := 2 * Real.sqrt (r * d) + ε / 2 with hc₁
  have hc₁a : 2 * Real.sqrt (r * d) ≤ c₁ := by rw [hc₁]; linarith
  have hc₁0 : 0 < c₁ := by rw [hc₁]; linarith
  obtain ⟨M, hM0, hvexp⟩ := exists_v_exp_bound hd hr ha hb hu₀I hv₀I hsol hv₀supp hc₁a
  have hlam0 : 0 < lambdaV d r c₁ := lambdaV_pos hd hr hc₁0
  have hexpu : Tendsto (fun t : ℝ => exp (-(ε * t - x₁))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ε * t - x₁) atTop atTop :=
      tendsto_atTop_add_const_right _ (-x₁) (tendsto_id.const_mul_atTop hε)
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  have hexpv : Tendsto (fun t : ℝ => M * exp (-(lambdaV d r c₁ * (ε / 2 * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => lambdaV d r c₁ * (ε / 2 * t)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by positivity)).const_mul_atTop hlam0
    simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul M
  filter_upwards [hexpu.eventually (gt_mem_nhds (show 0 < η / 2 by positivity)),
    hexpv.eventually (gt_mem_nhds (show 0 < η / 2 by positivity)), eventually_ge_atTop 0]
    with t h1 h2 ht x hx
  rw [abs_of_nonneg (hmem t ht x).1.1, abs_of_nonneg (hmem t ht x).2.1]
  have hu := hx₁ t ht x
  have hv := hvexp t ht x
  have e1 : exp (-(x - 2 * t - x₁)) ≤ exp (-(ε * t - x₁)) := by
    apply exp_le_exp.2
    have : 2 * t ≤ 2 * Real.sqrt (r * d) * t := mul_le_mul_of_nonneg_right hrd ht
    nlinarith
  have e2 : exp (-(lambdaV d r c₁ * (x - c₁ * t))) ≤ exp (-(lambdaV d r c₁ * (ε / 2 * t))) := by
    apply exp_le_exp.2
    have : ε / 2 * t ≤ x - c₁ * t := by rw [hc₁]; nlinarith
    nlinarith
  have := mul_le_mul_of_nonneg_left e2 hM0
  linarith

/-- **Girardin–Lam, Proposition 3.1(1)** (`b > 1`, `2√(rd) > 2`). -/
theorem prop3_1_i (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0) (hu₀supp : ∃ x₀, tsupport u₀ ⊆ Iic x₀)
    (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0) (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hrd : 2 < 2 * Real.sqrt (r * d)) :
    (∀ c₀ > (0 : ℝ), (∃ c₁ > c₀, ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c₁ ≤ c') →
        ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x →
        x < (2 * Real.sqrt (r * d) - ε) * t → |u t x| + |v t x - 1| ≤ η) := by
  have hb0 : 0 < b := by linarith
  refine ⟨fun c₀ hc₀ hmin η hη => ?_, extinction_ahead hd hr ha₀.le hb0.le hu₀I hv₀I hsol
    hu₀supp hv₀supp hrd.le, v_invasion hd hr ha₀.le hb0 hu₀I hv₀I hsol hu₀supp hv₀ne⟩
  filter_upwards [spreading_ge_minimal_speed hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hu₀ne hc₀ hmin η hη]
    with t h x hx0 hx
  exact h x (by rw [abs_of_nonneg hx0]; exact hx.le)

end GirardinLam.Internal

end
