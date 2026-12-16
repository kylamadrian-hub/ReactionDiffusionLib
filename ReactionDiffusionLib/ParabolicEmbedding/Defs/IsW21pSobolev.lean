/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The space `W^{2,1}_p` with weak derivatives

Membership in `W^{2,1}_p(Q)` (Chen, Definition 1.1, p. 16, case `l = 2`), with generalised
(weak) derivatives in the sense of `TauCeti.HasWeakLineDerivOn`.

Part of the formalization of the parabolic Sobolev embedding
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)`, in the formulation of
Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.

## Main definitions

* `ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev`
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

/-- **Chen, Definition 1.1, p. 16, `l = 2`:** `u ∈ W^{2,1}_p(Q)` with generalised (weak)
derivatives `ux i = D_i u`, `uxx i j = D_j D_i u`, `ut = D_t u` on the interior of `Q ⊆ ℝⁿ × ℝ`:
`u` and these derivatives are in `L^p(Q)`, and the integration-by-parts identities hold against
every test function supported in `interior Q` (`TauCeti.HasWeakLineDerivOn` in the directions
`(e_i, 0)` and `(0, 1)`). -/
def IsW21pSobolev {n : ℕ} (p : ℝ) (Q : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ) (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
    (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict Q) ∧
    (∀ i, MemLp (ux i) (ENNReal.ofReal p) (volume.restrict Q)) ∧
    (∀ i j, MemLp (uxx i j) (ENNReal.ofReal p) (volume.restrict Q)) ∧
    MemLp ut (ENNReal.ofReal p) (volume.restrict Q) ∧
    (∀ i, HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ u (ux i)
      (EuclideanSpace.single i 1, 0)) ∧
    (∀ i j, HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ (ux i) (uxx i j)
      (EuclideanSpace.single j 1, 0)) ∧
    HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ u ut (0, 1)

end ReactionDiffusionLib.ParabolicEmbedding

end

end
