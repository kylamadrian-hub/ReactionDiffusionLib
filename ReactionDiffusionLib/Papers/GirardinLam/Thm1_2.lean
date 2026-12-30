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
import ReactionDiffusionLib.Proof.GirardinLam_Thm1_2

/-!
# Theorem 1.2: necessary condition `f(c₂) ≤ c₁` on admissible pairs of speeds

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Theorem 1.2, p. 7: "Let `c₁ ∈ [2√(rd), +∞)` and `c₂ ∈ [c_LLW, c₁]`. Let
`(u, v)` be a solution of (1.1) such that
`c₂ = sup {c > 0 | lim_{t→+∞} sup_{0≤x≤ct} (|u(t,x) − 1| + |v(t,x)|) = 0}` and such that at least
one of the following two properties holds true: (1) `x ↦ v(0,x) e^{λ_v(c₁)x}` is bounded in `ℝ`; or
(2) `c₁` satisfies `c₁ ≥ inf {c > 0 | lim_{t→+∞} sup_{x≥ct} |v(t,x)| = 0}`. Then `f(c₂) ≤ c₁`."

## Main statements

* `GirardinLam.thm1_2`
-/

public section

namespace GirardinLam

open Filter ReactionDiffusionLib ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Girardin–Lam, Theorem 1.2** (p. 7). The minimal wave speed `c_LLW` is not introduced as an
object: writing `W` for the set of speeds of nonnegative traveling waves (`IsLVTravelingWave` with
`U, V ≥ 0`), `c_LLW = inf W`, and `c₂ ≥ c_LLW` is expressed as: for every `c'' > c₂` some
nonnegative wave has a speed `< c''`. "`(u, v)` a solution of (1.1)": a bounded classical solution
with data `u₀, v₀ ∈ C(ℝ, [0,1])`; the standing assumption `u₀, v₀ ≠ 0` of (1.1) is not needed (the
Discussion, p. 47, applies the theorem with `v₀ = 0`). The supremum defining `c₂` is `IsLUB` (false
for an empty or unbounded set, as `sup = c₂ ∈ ℝ` requires). In (2), `c₁ ≥ inf T` is written
`∀ c' > c₁, ∃ c ∈ T, c < c'` (false for `T = ∅`, where `inf T = +∞`). -/
theorem thm1_2 {d r a b c₁ c₂ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) (hc₂₁ : c₂ ≤ c₁)
    (hc₂ : ∀ c'' > c₂, ∃ c' < c'', ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hspeed : IsLUB {c : ℝ | 0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x ≤ c * t →
      |u t x - 1| + |v t x| ≤ η} c₂)
    (hv : (∃ M : ℝ, ∀ x, |v 0 x * Real.exp (lambdaV d r c₁ * x)| ≤ M) ∨
      ∀ c' > c₁, ∃ c : ℝ, (0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t ≤ x →
        |v t x| ≤ η) ∧ c < c') :
    fSpeed a c₂ ≤ c₁ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.GirardinLam.thm1_2
      hd hr ha₀ ha₁ hb hc₁ hc₂₁ hc₂ hu₀ hu₀I hv₀ hv₀I hsol hspeed hv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GirardinLam

end
-- FROZEN_ANCHOR_SUFFIX_END
