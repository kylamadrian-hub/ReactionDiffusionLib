/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Papers.GirardinLam.FSpeed
public import ReactionDiffusionLib.Papers.GirardinLam.LambdaV
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Thm12Core
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave

/-!
# Provider of `GirardinLam.thm1_2`

Provider of the theorem
`GirardinLam.thm1_2` (Girardin–Lam, Theorem 1.2). Exports
`ReactionDiffusionLib.Proof.GirardinLam.thm1_2` with exactly the type of that statement.

Route (differs from the paper's in §4.5.1: the profile of Lemma 4.18 is replaced by `χ̂`,
see `docs/ERRATA-AND-DEVIATIONS.md`): `c₂ ≥ c_LLW` is used only as
`c₂ ≥ 2√(1 − a)` (every nonnegative wave has speed `≥ 2√(1 − a)`), and then
`thm1_2_core` (sub-solution of Proposition 1.4 on a moving right half-line).
-/

public section

namespace ReactionDiffusionLib.Proof.GirardinLam

open Filter Topology Real ReactionDiffusionLib.Competition _root_.GirardinLam
  _root_.GirardinLam.Internal

/-- **Girardin–Lam, Theorem 1.2** (p. 7), proof. -/
theorem thm1_2 {d r a b c₁ c₂ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) (hc₂₁ : c₂ ≤ c₁)
    (hc₂ : ∀ c'' > c₂, ∃ c' < c'', ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (_hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (_hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hspeed : IsLUB {c : ℝ | 0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x ≤ c * t →
      |u t x - 1| + |v t x| ≤ η} c₂)
    (hv : (∃ M : ℝ, ∀ x, |v 0 x * Real.exp (lambdaV d r c₁ * x)| ≤ M) ∨
      ∀ c' > c₁, ∃ c : ℝ, (0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t ≤ x →
        |v t x| ≤ η) ∧ c < c') :
    fSpeed a c₂ ≤ c₁ := by
  have hb0 : 0 < b := by linarith
  have hc₂a : 2 * Real.sqrt (1 - a) ≤ c₂ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c', hc', U, V, hW, hn⟩ := hc₂ ((c₂ + 2 * Real.sqrt (1 - a)) / 2) (by linarith)
    have := Competition.Internal.Wave.lvWave_two_mul_sqrt_le ha₀ ha₁ hb0 hW hn
    linarith
  exact thm1_2_core hd hr ha₀ ha₁ hb hc₁ hc₂a hc₂₁ hu₀I hv₀I hsol hspeed hv

end ReactionDiffusionLib.Proof.GirardinLam

end
