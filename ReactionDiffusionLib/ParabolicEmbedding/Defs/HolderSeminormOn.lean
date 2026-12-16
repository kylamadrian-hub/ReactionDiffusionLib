/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.ParabolicDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The parabolic Hölder seminorm

The seminorm `[f]_{α;Q}` of Chen, (3.10), p. 37, with respect to the parabolic distance,
valued in `[0, ∞]`.

Part of the formalization of the parabolic Sobolev embedding
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)`, in the formulation of
Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.

## Main definitions

* `ReactionDiffusionLib.ParabolicEmbedding.holderSeminormOn`
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Chen, (3.10), p. 37:** `[f]_{α;Q} = sup_{X, Y ∈ Q, X ≠ Y} |f(X) − f(Y)| / δ(X, Y)^α`
(valued in `[0, ∞]`; `δ(X, Y) > 0` for `X ≠ Y`). -/
def holderSeminormOn (α : ℝ) (Q : Set (E × ℝ)) (f : E × ℝ → F) : ℝ≥0∞ :=
  ⨆ X ∈ Q, ⨆ Y ∈ Q, ⨆ (_ : X ≠ Y),
    ENNReal.ofReal (‖f X - f Y‖ / parabolicDist X Y ^ α)

end ReactionDiffusionLib.ParabolicEmbedding

end

end
