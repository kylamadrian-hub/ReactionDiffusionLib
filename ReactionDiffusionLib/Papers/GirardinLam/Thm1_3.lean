/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Papers.GirardinLam.FSpeed
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Proof.GirardinLam_Thm1_3

/-!
# Theorem 1.3: generalized propagating terraces for every admissible pair `c₁ > f(c₂)`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Theorem 1.3, p. 7: "Let `c₁ ∈ (2√(rd), +∞)` and `c₂ ∈ (c_LLW, c₁)`. Assume
`c₁ > f(c₂)`. Then there exists `(u_{c₁,c₂}, v_{c₁,c₂}) ∈ C(ℝ, [0,1]²)` such that the solution
`(u, v)` of (1.1) with initial value `(u₀, v₀) = (u_{c₁,c₂}, v_{c₁,c₂})` satisfies
`lim_{t→+∞} sup_{x<(c₂−ε)t} (|u(t,x) − 1| + |v(t,x)|) = 0` for each `ε ∈ (0, c₂)`,
`lim_{t→+∞} sup_{(c₂+ε)t<x<(c₁−ε)t} (|u(t,x)| + |v(t,x) − 1|) = 0` for each `ε ∈ (0, (c₁ − c₂)/2)`,
`lim_{t→+∞} sup_{(c₁+ε)t<x} (|u(t,x)| + |v(t,x)|) = 0` for each `ε > 0`."

## Main statements

* `GirardinLam.thm1_3`
-/

public section

namespace GirardinLam

open Filter ReactionDiffusionLib ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Girardin–Lam, Theorem 1.3** (p. 7). The hypothesis `c₂ > c_LLW` (`c_LLW` the infimum of the
speeds of nonnegative traveling waves) is expressed as: some nonnegative wave has a speed `c' < c₂`.
The data are continuous, `[0,1]`-valued and nonzero (standing assumption of (1.1)); the conclusion
holds for every bounded classical solution with these data (existence of the solution is
proved separately and is not part of the statement). -/
theorem thm1_3 {d r a b c₁ c₂ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) < c₁) (hc₂₁ : c₂ < c₁)
    (hc₂ : ∃ c' < c₂, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hf : fSpeed a c₂ < c₁) :
    ∃ u₀ v₀ : ℝ → ℝ, Continuous u₀ ∧ Continuous v₀ ∧
      (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1 ∧ v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧ u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
      ∀ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution d r a b u₀ v₀ u v →
        (∀ ε, 0 < ε → ε < c₂ → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < (c₂ - ε) * t →
          |u t x - 1| + |v t x| ≤ η) ∧
        (∀ ε, 0 < ε → ε < (c₁ - c₂) / 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
          (c₂ + ε) * t < x → x < (c₁ - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
        (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
          |u t x| + |v t x| ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.GirardinLam.thm1_3
      hd hr ha₀ ha₁ hb hc₁ hc₂₁ hc₂ hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GirardinLam

end
-- FROZEN_ANCHOR_SUFFIX_END
