/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real

/-!
# Maximal and minimal spreading speeds

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), p. 3: "we introduce the maximal and minimal spreading speeds for each
of `uᵢ` as follows (see, e.g. [Hamel–Nadin 2012, Definition 1.2]):
`c̄ᵢ = inf {c > 0 | limsup_{t→∞} sup_{x>ct} uᵢ(t,x) = 0}`,
`c̲ᵢ = sup {c > 0 | liminf_{t→∞} inf_{ct−1<x<ct} uᵢ(t,x) > 0}`."

The speeds are not introduced as numbers (an empty set or an unbounded set would give junk values
of `sInf`/`sSup`); statements use the two sets and express `c̄ ≤ M`, `c̲ ≥ m`, `x > (c̄ + η)t`, …
through them.

* `upperSpeedSet w`: the set in the infimum. "`limsup_{t→∞} sup_{x>ct} w(t,x) = 0`" is written
  `∀ η > 0, eventually ∀ x > ct, w(t,x) ≤ η` (that is, `limsup ≤ 0`); for `w ≥ 0`, the case of the
  papers (densities of nonnegative solutions), this is the printed condition.
* `lowerSpeedSet w`: the set in the supremum. "`liminf_{t→∞} inf_{ct−1<x<ct} w(t,x) > 0`" is
  written `∃ δ > 0, eventually ∀ x ∈ (ct − 1, ct), δ ≤ w(t,x)` (equivalent).

## Main definitions

* `ReactionDiffusionLib.Spreading.lowerSpeedSet`
-/

@[expose] public section

namespace ReactionDiffusionLib.Spreading

open Filter

/-- **The set whose supremum is the minimal spreading speed `c̲`**:
`{c > 0 | liminf_{t→∞} inf_{ct−1<x<ct} w(t,x) > 0}`. -/
def lowerSpeedSet (w : ℝ → ℝ → ℝ) : Set ℝ :=
  {c | 0 < c ∧ ∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t - 1 < x → x < c * t → δ ≤ w t x}

end ReactionDiffusionLib.Spreading

end
