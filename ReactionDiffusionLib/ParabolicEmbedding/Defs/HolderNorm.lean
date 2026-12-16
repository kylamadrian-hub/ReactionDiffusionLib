/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.SupNormOn
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderSeminormOn

/-!
# The parabolic Hölder norm of order `α`

The norm `|f|_{α;Q} = |f|_{0;Q} + [f]_{α;Q}` of Chen, Ch. 1, Definition 1.3, p. 3, and
(3.10), p. 37.

Part of the formalization of the parabolic Sobolev embedding
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)`, in the formulation of
Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.

## Main definitions

* `ReactionDiffusionLib.ParabolicEmbedding.holderNorm`
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Chen, Ch. 1, Definition 1.3, p. 3, and (3.10), p. 37:** the norm of `C^α(Q̄; δ)`,
`|f|_{α;Q} = |f|_{0;Q} + [f]_{α;Q}`, `0 < α < 1`. -/
def holderNorm (α : ℝ) (Q : Set (E × ℝ)) (f : E × ℝ → F) : ℝ≥0∞ :=
  supNormOn Q f + holderSeminormOn α Q f

end ReactionDiffusionLib.ParabolicEmbedding

end

end
