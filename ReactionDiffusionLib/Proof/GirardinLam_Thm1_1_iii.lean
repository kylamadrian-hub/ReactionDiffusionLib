/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Papers.GirardinLam.CNlp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SecondLimit
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Prop31
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SpreadingLower
import ReactionDiffusionLib.Papers.GirardinLam.Internal.FSpeedFacts
import ReactionDiffusionLib.Competition.CLLWLtTwo

/-!
# Provider of `GirardinLam.thm1_1_iii`

Provider of the theorem
`GirardinLam.thm1_1_iii` (Girardin–Lam, Theorem 1.1(3)). Exports
`ReactionDiffusionLib.Proof.GirardinLam.thm1_1_iii` with exactly the type of that statement.

Route:
* `2 < 2√(rd)`: at `rd = 1` the first alternative of `hrd₂` contradicts
  `1 < √(1 − a) + √a`, the second (`c_nlp = 2` is a lower bound of all wave speeds) contradicts
  `cLLW_lt_two`;
* first limit: spreading at the minimal wave speed (`spreading_ge_minimal_speed`);
* second limit: Proposition 1.5 (`secondLimit`; `hf` from `hrd₂`);
* third limit: barriers (`extinction_ahead`).
-/

public section

namespace ReactionDiffusionLib.Proof.GirardinLam

open Filter Topology Real ReactionDiffusionLib.Competition _root_.GirardinLam
  _root_.GirardinLam.Internal

/-- **Girardin–Lam, Theorem 1.1(3)** (p. 6), proof. -/
theorem thm1_1_iii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (_hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (_hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d) ∨
      ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V → (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        cNlp d r a ≤ c') :
    (∀ c₀ > (0 : ℝ), (∃ c₁ > c₀, ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c₁ ≤ c') →
        ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < c₀ * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ c₀ : ℝ, (∃ c' < c₀, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
          ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
          x < (2 * Real.sqrt (r * d) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η) := by
  have hb0 : 0 < b := by linarith
  -- `2 < 2√(rd)`
  have hrd : 2 < 2 * Real.sqrt (r * d) := by
    rcases hrd₁.lt_or_eq with h | h
    · exact h
    exfalso
    have hs : Real.sqrt (r * d) = 1 := by linarith
    have hrd1 : r * d = 1 := by
      have := Real.sq_sqrt (mul_pos hr hd).le
      rw [hs] at this
      linarith
    rcases hrd₂ with h2 | h2
    · have := one_lt_sqrt_add_sqrt ha₀ ha₁
      linarith
    · obtain ⟨c, -, hc2, U, V, hW, hn, -⟩ := cLLW_lt_two hd hr ha₀ ha₁ hb0
      have := h2 c U V hW hn
      rw [cNlp_of_mul_eq_one ha₀.le ha₁ hrd1] at this
      linarith
  refine ⟨fun c₀ hc₀ hmin η hη => ?_, fun c₀ hw => ?_,
    extinction_ahead hd hr ha₀.le hb0.le hu₀I hv₀I hsol hu₀supp hv₀supp hrd₁⟩
  · filter_upwards [spreading_ge_minimal_speed hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hu₀ne hc₀ hmin η
      hη] with t h x hx0 hx
    exact h x (by rw [abs_of_nonneg hx0]; exact hx.le)
  · have hf : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d) ∨
        cNlp d r a < c₀ := by
      rcases hrd₂ with h2 | h2
      · exact Or.inl h2
      · obtain ⟨c', hc', U, V, hW, hn⟩ := hw
        exact Or.inr ((h2 c' U V hW hn).trans_lt hc')
    exact secondLimit hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hu₀supp hv₀ne hrd hw hf

end ReactionDiffusionLib.Proof.GirardinLam

end
