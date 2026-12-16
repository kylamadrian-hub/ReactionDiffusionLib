/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.SupNormOn
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderSeminormOn
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.TimeHolderSeminormOn

/-!
# The parabolic Hölder norm of order `1 + α`

The norm `|f|_{1+α;Q}` of Chen, (3.11)–(3.12), p. 38, case `k = 1`.

Part of the formalization of the parabolic Sobolev embedding
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)`, in the formulation of
Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.

## Main definitions

* `ReactionDiffusionLib.ParabolicEmbedding.holderNormOnePlus`
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Chen, (3.11)–(3.12), p. 38, `k = 1`:** the norm of `C^{1+α,(1+α)/2}` on `Q = Ω × J`,
`|f|_{1+α;Q} = |f|_{0;Q} + Σ_i |D_i f|_{0;Q} + Σ_i [D_i f]_{α;Q} + [f]^t_{(1+α)/2}`, where the
time seminorm is taken over `x ∈ Ω`, `t, τ ∈ I` (Chen: `I = [0, T]`, `J = (0, T]`), and
`G i` stands for the spatial derivative `D_i f`. -/
def holderNormOnePlus {ι : Type*} [Fintype ι] (α : ℝ) (Ω : Set E) (J I : Set ℝ)
    (f : E × ℝ → F) (G : ι → E × ℝ → F) : ℝ≥0∞ :=
  supNormOn (Ω ×ˢ J) f + ∑ i, supNormOn (Ω ×ˢ J) (G i) +
    ∑ i, holderSeminormOn α (Ω ×ˢ J) (G i) + timeHolderSeminormOn ((1 + α) / 2) Ω I f

end ReactionDiffusionLib.ParabolicEmbedding

end

end
