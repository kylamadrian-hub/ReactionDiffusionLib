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
import ReactionDiffusionLib.Proof.GirardinLam_Thm1_1_iii

/-!
# Theorem 1.1(3): the second invasion at speed `c_LLW`, `2√(rd) ≥ f(c_LLW)`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Theorem 1.1, pp. 5–6 (hypotheses on `u₀, v₀` as in (1)): "(3) Assume
`2√(rd) ≥ f(c_LLW)`. Then `lim_{t→+∞} sup_{0≤x<(c_LLW−ε)t} (|u(t,x) − 1| + |v(t,x)|) = 0` for each
`ε ∈ (0, c_LLW)`, `lim_{t→+∞} sup_{(c_LLW+ε)t<x<(2√(rd)−ε)t} (|u(t,x)| + |v(t,x) − 1|) = 0` for each
`ε ∈ (0, (2√(rd) − c_LLW)/2)`, `lim_{t→+∞} sup_{(2√(rd)+ε)t<x} (|u(t,x)| + |v(t,x)|) = 0` for each
`ε > 0`."

## Main statements

* `GirardinLam.thm1_1_iii`
-/

public section

namespace GirardinLam

open Filter ReactionDiffusionLib ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Girardin–Lam, Theorem 1.1(3)** (p. 6). The minimal wave speed `c_LLW` is not introduced as an
object: writing `W` for the set of speeds of nonnegative traveling waves (`IsLVTravelingWave` with
`U, V ≥ 0`), `c_LLW = inf W`, and the case hypothesis `2√(rd) ≥ f(c_LLW)` is expressed as
`2√(rd) ≥ 2` and either `2√(rd) ≥ 2(√(1−a) + √a)` (then `f(c_LLW) ≤ max f ≤ 2√(rd)`) or every
nonnegative wave has speed `≥ c_nlp = f⁻¹(2√(rd))` (i.e. `c_LLW ≥ f⁻¹(2√(rd))`). The hypothesis
`hrd₁` follows from the printed one because `c_LLW ≤ 2`, and it excludes the junk value of `f⁻¹`
(`cNlp = 0` at `rd = a`). The limits at `(c_LLW ∓ ε)t` are stated for every `c₀ > 0` such that some
`c₁ > c₀` is at most every nonnegative wave speed (that is, `c₀ < c_LLW = inf W`, whether or not the
infimum is attained), and for every `c₀` above some nonnegative wave speed (`c₀ > c_LLW`) with an
independent `ε > 0` on the right (equivalent to the printed coupled range). -/
theorem thm1_1_iii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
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
        |u t x| + |v t x| ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.GirardinLam.thm1_1_iii
      hd hr ha₀ ha₁ hb hu₀ hu₀I hu₀ne hu₀supp hv₀ hv₀I hv₀ne hv₀supp hsol hrd₁ hrd₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GirardinLam

end
-- FROZEN_ANCHOR_SUFFIX_END
