/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppB.IsCone

/-!
# Solid cones (Lam–Lou, Definition B.2.1(3), p. 255)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Definition B.2.1(3) (= Definition 1.3.1(3), p. 13): "`K` is a solid cone if it is a cone with
nonempty interior."

## Main definitions

* `ReactionDiffusionLib.LamLou.IsSolidCone`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Definition B.2.1(3)** (p. 255). "`K` is a solid cone if it is a cone with
nonempty interior." -/
def IsSolidCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set X) : Prop :=
  IsCone K ∧ (interior K).Nonempty
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
