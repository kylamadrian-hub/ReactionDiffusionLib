/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Proof.GirardinLam_Thm1_1_i

/-!
# Theorem 1.1(1): extinction of `v` when `2√(rd) < 2`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Theorem 1.1, pp. 5–6: "Let `u₀ ∈ C(ℝ, [0,1]) \ {0}` with support included in a
left half-line and `v₀ ∈ C(ℝ, [0,1]) \ {0}` with compact support. Let `(u, v)` be the solution of
(1.1). (1) Assume `2√(rd) < 2`. Then `lim_{t→+∞} sup_{x≥0} |v(t,x)| = 0`,
`lim_{t→+∞} sup_{0≤x<(2−ε)t} |u(t,x) − 1| = 0` for each `ε ∈ (0, 2)`,
`lim_{t→+∞} sup_{(2+ε)t<x} |u(t,x)| = 0` for each `ε > 0`."

## Main statements

* `GirardinLam.thm1_1_i`
-/

public section

namespace GirardinLam

open Filter ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Girardin–Lam, Theorem 1.1(1)** (pp. 5–6). Standing assumptions of (1.1): `d > 0`, `a ∈ (0,1)`,
`b > 1`, `r > 0`. Each `lim_{t→+∞} sup_{x ∈ A(t)} |g(t,x)| = 0` is written
`∀ η > 0, eventually in t, ∀ x ∈ A(t), |g(t,x)| ≤ η`. -/
theorem thm1_1_i {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd : 2 * Real.sqrt (r * d) < 2) :
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < (2 - ε) * t →
        |u t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x → |u t x| ≤ η) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.GirardinLam.thm1_1_i
      hd hr ha₀ ha₁ hb hu₀ hu₀I hu₀ne hu₀supp hv₀ hv₀I hv₀ne hv₀supp hsol hrd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GirardinLam

end
-- FROZEN_ANCHOR_SUFFIX_END
