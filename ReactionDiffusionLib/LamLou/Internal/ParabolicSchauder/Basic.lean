/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Very weak solutions of the heat equation `Θ_t − dΔΘ = f` (internal)

Points of `ℝ^N × ℝ` are written `X = (x, t)`. For a test function `φ`,
`heatAdj d φ = −φ_t − dΔφ` is the formal adjoint of the heat operator `∂_t − dΔ` applied to `φ`
(derivatives through `fderiv` on `ℝ^N × ℝ`).

`IsLocVeryWeakHeat d U Θ f`: near every point `X` of `U` there is a ball `B ⊆ U` such that
`∫ Θ (−φ_t − dΔφ) = ∫ f φ` for every smooth `φ` with compact support in `B`. A strong
(`W^{2,1}_q`) solution of `Θ_t − dΔΘ = f` is a very weak solution (integration by parts against
the test function); the interior regularity theorem of this folder starts from this notion.

## Main definitions

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.heatAdj`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.IsLocVeryWeakHeat`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open MeasureTheory Metric
open scoped ContDiff

variable {N : ℕ}

/-- `heatAdj d φ X = −φ_t(X) − dΔφ(X)`, the formal adjoint of `∂_t − dΔ` applied to `φ`. -/
@[expose] def heatAdj (d : ℝ) (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  -(fderiv ℝ φ X (0, 1)) -
    d * ∑ i, fderiv ℝ (fderiv ℝ φ) X (EuclideanSpace.single i 1, 0)
      (EuclideanSpace.single i 1, 0)

/-- `Θ` is a very weak solution of `Θ_t − dΔΘ = f` near every point of `U`: every `X ∈ U` has a
ball `B ⊆ U` around it with `∫ Θ (−φ_t − dΔφ) = ∫ f φ` for all smooth `φ` with compact support
in `B`. -/
@[expose] def IsLocVeryWeakHeat (d : ℝ) (U : Set (EuclideanSpace ℝ (Fin N) × ℝ))
    (Θ f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ X ∈ U, ∃ r : ℝ, 0 < r ∧ ball X r ⊆ U ∧
    ∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball X r → ∫ Y, Θ Y * heatAdj d φ Y = ∫ Y, f Y * φ Y

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
