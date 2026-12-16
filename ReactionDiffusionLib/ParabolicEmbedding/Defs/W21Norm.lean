/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# The norm of `W^{2,1}_p`

The norm (1.3) of Chen, Definition 1.1, p. 16, case `l = 2`.

Part of the formalization of the parabolic Sobolev embedding
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)`, in the formulation of
Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.

## Main definitions

* `ReactionDiffusionLib.ParabolicEmbedding.w21Norm`
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Chen, Definition 1.1, p. 16, `l = 2`, norm (1.3):**
`‖u‖_{W^{2,1}_p} = (‖u‖_p^p + Σ_i ‖D_i u‖_p^p + Σ_{i ≤ j} ‖D_i D_j u‖_p^p + ‖D_t u‖_p^p)^{1/p}`
(the second-order sum runs over multi-indices `|β| = 2`, i.e. pairs `i ≤ j`, p. 15). Here
`ux i = D_i u`, `uxx i j = D_j D_i u`, `ut = D_t u`, all norms in `L^p(μ)`. -/
def w21Norm {X : Type*} [MeasurableSpace X] {n : ℕ} (μ : Measure X) (p : ℝ) (u ut : X → F)
    (ux : Fin n → X → F) (uxx : Fin n → Fin n → X → F) : ℝ≥0∞ :=
  (eLpNorm u (ENNReal.ofReal p) μ ^ p + ∑ i, eLpNorm (ux i) (ENNReal.ofReal p) μ ^ p +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), eLpNorm (uxx i j) (ENNReal.ofReal p) μ ^ p +
      eLpNorm ut (ENNReal.ofReal p) μ ^ p) ^ (1 / p)

end ReactionDiffusionLib.ParabolicEmbedding

end

end
