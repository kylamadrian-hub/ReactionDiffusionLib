/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# The parabolic distance

The parabolic distance of Chen, Ch. 1, (1.1), p. 1,
`δ(X, Y) = max {|x − y|, |t − s|^{1/2}}`, used in the Hölder seminorms (3.10)–(3.12).

Part of the formalization of the parabolic Sobolev embedding
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)`, in the formulation of
Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.

## Main definitions

* `ReactionDiffusionLib.ParabolicEmbedding.parabolicDist`
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Chen, Ch. 1, (1.1), p. 1: the parabolic distance**
`δ(X, Y) = max {|x − y|, |t − s|^{1/2}}` for `X = (x, t)`, `Y = (y, s)`. -/
def parabolicDist (X Y : E × ℝ) : ℝ :=
  max ‖X.1 - Y.1‖ (Real.sqrt |X.2 - Y.2|)

end ReactionDiffusionLib.ParabolicEmbedding

end

end
