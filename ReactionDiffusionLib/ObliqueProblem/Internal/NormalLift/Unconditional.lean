/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Main

/-!
# The normal lift, unconditionally

`normalLiftStatement`: `NormalLiftStatement` holds, by `normalLiftStatement_of_domainBridge`
and the domain bridge `ReactionDiffusionLib.ObliqueProblem.domainBridgeStatement`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblem

/-- **Normal lift.** -/
theorem normalLiftStatement : NormalLiftStatement :=
  normalLiftStatement_of_domainBridge domainBridgeStatement

end ReactionDiffusionLib.ObliqueProblem.BaseProblem

end
