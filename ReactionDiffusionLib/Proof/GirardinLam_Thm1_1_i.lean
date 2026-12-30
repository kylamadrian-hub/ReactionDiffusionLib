/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
import ReactionDiffusionLib.Papers.GirardinLam.Internal.T1LowerBound
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Beta

/-!
# Provider of `GirardinLam.thm1_1_i`

Provider of the theorem
`GirardinLam.thm1_1_i` (Girardin–Lam, Theorem 1.1(1)). Exports
`ReactionDiffusionLib.Proof.GirardinLam.thm1_1_i` with exactly the type of that statement.

Route (differs from the paper's: no Lewis–Li–Weinberger, no Du–Lin steady state):
exponential barriers
(`u_le_exp`, `v_le_exp`); hair-trigger cone, moving and stationary cosine bumps
(`t1_lower_bound`); convergence on cones by compactness of translates and the Liouville theorem
(`tendsto_one_zero_of_cone_lower`, packaged in `t1_convergence`).
-/

public section

namespace ReactionDiffusionLib.Proof.GirardinLam

open Filter Topology Real ReactionDiffusionLib.Competition _root_.GirardinLam
  _root_.GirardinLam.Internal

/-- **Girardin–Lam, Theorem 1.1(1)** (pp. 5–6), proof. -/
theorem thm1_1_i {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (_hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (_hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (_hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd : 2 * Real.sqrt (r * d) < 2) :
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < (2 - ε) * t →
        |u t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x → |u t x| ≤ η) := by
  have hb0 : 0 < b := by linarith
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb0.le hu₀I hv₀I hsol
  have hconv := t1_convergence hd hr ha₀ ha₁ hb hu₀I hv₀I hu₀ne hv₀supp hsol hrd
  refine ⟨fun η hη => ?_, fun ε hε hε2 η hη => ?_, fun ε hε η hη => ?_⟩
  · -- `v → 0` on `x ≥ 0`
    set c₁ := (2 * Real.sqrt (r * d) + 2) / 2 with hc₁
    have hc₁a : 2 * Real.sqrt (r * d) ≤ c₁ := by rw [hc₁]; linarith
    have hc₁b : c₁ < 2 := by rw [hc₁]; linarith
    have hc₁0 : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁a
    obtain ⟨M, hM0, hvexp⟩ := exists_v_exp_bound hd hr ha₀.le hb0.le hu₀I hv₀I hsol hv₀supp hc₁a
    set lam := lambdaV d r c₁ with hlam
    have hlam0 : 0 < lam := lambdaV_pos hd hr hc₁0
    set ε₂ := (2 - c₁) / 2 with hε₂
    have hε₂0 : 0 < ε₂ := by rw [hε₂]; linarith
    have hexp : Tendsto (fun t : ℝ => M * exp (-(lam * ((2 - ε₂ - c₁) * t)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => lam * ((2 - ε₂ - c₁) * t)) atTop atTop :=
        (tendsto_id.const_mul_atTop (show 0 < 2 - ε₂ - c₁ by rw [hε₂]; linarith)).const_mul_atTop
          hlam0
      simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul M
    filter_upwards [hconv ε₂ hε₂0 (by rw [hε₂]; linarith) η hη,
      hexp.eventually (gt_mem_nhds hη), eventually_ge_atTop 0] with t h1 h2 ht x hx
    rw [abs_of_nonneg (hmem t ht x).2.1]
    rcases lt_or_ge x ((2 - ε₂) * t) with h | h
    · have := h1 x hx h
      have := abs_nonneg (u t x - 1)
      have := le_abs_self (v t x)
      linarith
    · have h3 := hvexp t ht x
      have h4 : exp (-(lam * (x - c₁ * t))) ≤ exp (-(lam * ((2 - ε₂ - c₁) * t))) := by
        apply exp_le_exp.2
        have : (2 - ε₂ - c₁) * t ≤ x - c₁ * t := by nlinarith
        nlinarith
      have := mul_le_mul_of_nonneg_left h4 hM0
      linarith
  · -- `u → 1` on `0 ≤ x < (2 − ε)t`
    filter_upwards [hconv ε hε hε2 η hη] with t h x hx0 hx
    have := h x hx0 hx
    have := abs_nonneg (v t x)
    linarith
  · -- `u → 0` on `x > (2 + ε)t`
    obtain ⟨x₁, hx₁⟩ := u_le_exp hd hr ha₀.le hb0.le hu₀I hv₀I hsol hu₀supp
    have hexp : Tendsto (fun t : ℝ => exp (-(ε * t - x₁))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => ε * t - x₁) atTop atTop :=
        tendsto_atTop_add_const_right _ (-x₁) (tendsto_id.const_mul_atTop hε)
      exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    filter_upwards [hexp.eventually (gt_mem_nhds hη), eventually_ge_atTop 0] with t h ht x hx
    rw [abs_of_nonneg (hmem t ht x).1.1]
    have h1 := hx₁ t ht x
    have h2 : exp (-(x - 2 * t - x₁)) ≤ exp (-(ε * t - x₁)) := by
      apply exp_le_exp.2
      nlinarith
    linarith

end ReactionDiffusionLib.Proof.GirardinLam

end
