/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Cones (Lam–Lou, Definition B.2.1(1), p. 255)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Definition B.2.1 (= Definition 1.3.1, p. 13), item 1: a subset `K` of a Banach space `X` is
called a cone when (i) it is closed and convex, (ii) `μK ⊂ K` for every `μ ≥ 0`, and
(iii) `K ∩ (−K) = {0}`.

Encoding. `X` is a real normed space (completeness is not used by the definition).
`μK` and `−K` are pointwise images.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsCone`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Definition B.2.1(1)** (p. 255). In the book: `K` is a cone when (i) it is closed
and convex, (ii) `μK ⊂ K` for every `μ ≥ 0`, and (iii) `K ∩ (−K) = {0}`. -/
def IsCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X) : Prop :=
  (IsClosed K ∧ Convex ℝ K) ∧ (∀ μ : ℝ, 0 ≤ μ → μ • K ⊆ K) ∧ K ∩ -K = {0}
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
