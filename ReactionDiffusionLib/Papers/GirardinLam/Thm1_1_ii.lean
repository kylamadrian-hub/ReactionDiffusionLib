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
import ReactionDiffusionLib.Proof.GirardinLam_Thm1_1_ii

/-!
# Theorem 1.1(2): nonlocal pulling, `2 < 2√(rd) < f(c_LLW)`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Theorem 1.1, pp. 5–6 (hypotheses on `u₀, v₀` as in (1)): "(2) Assume
`2√(rd) ∈ (2, f(c_LLW))` and define
`c_nlp = f⁻¹(2√(rd)) = √(rd) − √a + (1−a)/(√(rd) − √a) ∈ (c_LLW, 2)`. Then
`lim_{t→+∞} sup_{0≤x<(c_nlp−ε)t} (|u(t,x) − 1| + |v(t,x)|) = 0` for each `ε ∈ (0, c_nlp)`,
`lim_{t→+∞} sup_{(c_nlp+ε)t<x<(2√(rd)−ε)t} (|u(t,x)| + |v(t,x) − 1|) = 0` for each
`ε ∈ (0, (2√(rd) − c_nlp)/2)`, `lim_{t→+∞} sup_{(2√(rd)+ε)t<x} (|u(t,x)| + |v(t,x)|) = 0` for each
`ε > 0`."

## Main statements

* `GirardinLam.thm1_1_ii`
-/

public section

namespace GirardinLam

open Filter ReactionDiffusionLib ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Girardin–Lam, Theorem 1.1(2)** (p. 6). The minimal wave speed `c_LLW` is not introduced as an
object: writing `W` for the set of speeds of nonnegative traveling waves (`IsLVTravelingWave` with
`U, V ≥ 0`), `c_LLW = inf W`, and the case hypothesis `2√(rd) ∈ (2, f(c_LLW))` is expressed as
`2 < 2√(rd) < 2(√(1−a) + √a)` (the range of `f`) together with "some nonnegative wave has a speed
`c' < c_nlp`", i.e. `c_LLW < c_nlp = f⁻¹(2√(rd))`; this is equivalent because `f` is a decreasing
bijection onto its range. The printed "`c_nlp = … ∈ (c_LLW, 2)`" gives the closed form and
`c_nlp < 2` in the conclusion (`c_LLW < c_nlp` is the hypothesis `hNP`). -/
theorem thm1_1_ii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 < 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) < 2 * (Real.sqrt (1 - a) + Real.sqrt a))
    (hNP : ∃ c' < cNlp d r a, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    cNlp d r a = Real.sqrt (r * d) - Real.sqrt a + (1 - a) / (Real.sqrt (r * d) - Real.sqrt a) ∧
      cNlp d r a < 2 ∧
      (∀ ε, 0 < ε → ε < cNlp d r a → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x →
        x < (cNlp d r a - ε) * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < (2 * Real.sqrt (r * d) - cNlp d r a) / 2 → ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, (cNlp d r a + ε) * t < x → x < (2 * Real.sqrt (r * d) - ε) * t →
        |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.GirardinLam.thm1_1_ii
      hd hr ha₀ ha₁ hb hu₀ hu₀I hu₀ne hu₀supp hv₀ hv₀I hv₀ne hv₀supp hsol hrd₁ hrd₂ hNP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GirardinLam

end
-- FROZEN_ANCHOR_SUFFIX_END
