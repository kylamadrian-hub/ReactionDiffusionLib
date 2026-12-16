/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# The Hölder seminorm in time

The seminorm `[f]^t_{β}` of Chen, (3.10), p. 37, valued in `[0, ∞]`.

Part of the formalization of the parabolic Sobolev embedding
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)`, in the formulation of
Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.

## Main definitions

* `ReactionDiffusionLib.ParabolicEmbedding.timeHolderSeminormOn`
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Chen, (3.10), p. 37:** the time Hölder seminorm
`[f]^t_{β} = sup_{x ∈ Ω; t, τ ∈ I, t ≠ τ} |f(x, t) − f(x, τ)| / |t − τ|^β`
(Chen: `x ∈ Ω`, `t, τ ∈ [0, T]`). -/
def timeHolderSeminormOn (β : ℝ) (Ω : Set E) (I : Set ℝ) (f : E × ℝ → F) : ℝ≥0∞ :=
  ⨆ x ∈ Ω, ⨆ t ∈ I, ⨆ τ ∈ I, ⨆ (_ : t ≠ τ),
    ENNReal.ofReal (‖f (x, t) - f (x, τ)‖ / |t - τ| ^ β)

end ReactionDiffusionLib.ParabolicEmbedding

end

end
