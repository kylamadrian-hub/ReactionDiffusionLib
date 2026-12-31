/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppB.IsCone

/-!
# Total cones (Lam–Lou, Definition B.2.1(2), p. 255)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Definition B.2.1(2) (= Definition 1.3.1(2), p. 13). In the book, a total cone is a cone `K`
for which the set of differences `K − K = {x − y : x, y ∈ K}` is dense in `X`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsTotalCone`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Definition B.2.1(2)** (p. 255). In the book, a total cone is a cone `K` whose
set of differences `K − K = {x − y : x, y ∈ K}` is dense in `X`. -/
def IsTotalCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X) : Prop :=
  IsCone K ∧ Dense {z : X | ∃ x ∈ K, ∃ y ∈ K, z = x - y}
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
