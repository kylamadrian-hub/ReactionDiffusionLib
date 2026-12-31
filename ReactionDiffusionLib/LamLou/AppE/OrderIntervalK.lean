/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Dynamics.OmegaLimit
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
public import ReactionDiffusionLib.LamLou.AppB.BonsallConeSpectralRadius
public import ReactionDiffusionLib.LamLou.AppC.IsCompactMapOn

/-!
# Order intervals for the competitive order (Lam–Lou, Appendix E, p. 292)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
p. 292: "If `x <_K y`, then `[x, y]_K = {z ∈ C : x ≤_K z ≤_K y}`", where
`K = X₁^+ × (−X₂^+)` and `C = C₁ × C₂` (p. 291).

## Main definitions

* `ReactionDiffusionLib.LamLou.orderIntervalK`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, order interval `[x, y]_K`** (p. 292). "If `x <_K y`, then
`[x, y]_K = {z ∈ C : x ≤_K z ≤_K y}`", with `K = X₁^+ × (−X₂^+)`, `C = C₁ × C₂`.

Encoding. `X_i^+` is `P_i`; `x ≤_K z` is `z - x ∈ P₁ ×ˢ (-P₂)`. The set is defined for all
`x, y` (the book writes it when `x <_K y`). -/
def orderIntervalK {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] (P₁ : Set X₁) (P₂ : Set X₂) (C₁ : Set X₁)
    (C₂ : Set X₂) (x y : X₁ × X₂) : Set (X₁ × X₂) :=
  {z ∈ C₁ ×ˢ C₂ | z - x ∈ P₁ ×ˢ (-P₂) ∧ y - z ∈ P₁ ×ˢ (-P₂)}
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
