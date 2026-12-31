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
# Hypothesis (H5) for discrete-time competition systems (Lam–Lou, Appendix E.1, p. 298)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
p. 298. In the book, (H5) asks that `S` be continuously differentiable near `E₁` and near `E₂`,
and that:
• `DS(E₂) : X → X` is compact with `r(D₂S₂(E₂)) < 1`, and, in case `r(DS(E₂)) ≥ 1`, some
  `v = (v₁, v₂) ∈ Int C₁ × (−Int X₂^+)` satisfies `DS(E₂)[v] ≥_K v`;
• `DS(E₁) : X → X` is compact with `r(D₁S₁(E₁)) < 1`, and, in case `r(DS(E₁)) ≥ 1`, some
  `v = (v₁, v₂) ∈ Int X₁^+ × (−Int C₂)` satisfies `DS(E₁)[v] ≥_K v`.

## Main definitions

* `ReactionDiffusionLib.LamLou.CompetitionH5`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, hypothesis (H5)** (p. 298). In the book: `S` is continuously differentiable near
`E₁` and near `E₂`; • `DS(E₂) : X → X` is compact with `r(D₂S₂(E₂)) < 1`, and if
`r(DS(E₂)) ≥ 1` then `DS(E₂)[v] ≥_K v` for some `v = (v₁, v₂) ∈ Int C₁ × (−Int X₂^+)`;
• `DS(E₁) : X → X` is compact with `r(D₁S₁(E₁)) < 1`, and if `r(DS(E₁)) ≥ 1` then
`DS(E₁)[v] ≥_K v` for some `v = (v₁, v₂) ∈ Int X₁^+ × (−Int C₂)`.

Encoding.
* `S` is defined on `C` only, and `E₁`, `E₂` lie on the boundary of `C`: "continuously
  differentiable in a neighborhood of `E_i`" is `ContDiffOn ℝ 1 S (U ∩ C)` for a neighbourhood
  `U` of `E_i`, and `DS(E_i)` is `fderivWithin ℝ S C E_i` (unique, as `C` is convex with
  nonempty interior). This is weaker than asking for a `C¹` extension of `S` to `U`.
* `D_jS_i(E)` is `fst/snd ∘ DS(E) ∘ inl/inr`; `r(·)` is `gelfandRadius` ((B.1)).
* `K = P₁ ×ˢ (-P₂)`; `Int C₁ × (−Int X₂^+)` is `interior C₁ ×ˢ (-interior P₂)`. -/
def CompetitionH5 {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] (P₁ : Set X₁) (P₂ : Set X₂) (C₁ : Set X₁)
    (C₂ : Set X₂) (S : X₁ × X₂ → X₁ × X₂) (xhat₁ : X₁) (xhat₂ : X₂) : Prop :=
  ((∃ U ∈ 𝓝 (xhat₁, (0 : X₂)), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
    ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
  (IsCompactOperator (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) ∧
      gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) < 1 ∧
      (1 ≤ gelfandRadius (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) →
        ∃ v ∈ interior C₁ ×ˢ (-interior P₂),
          fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) v - v ∈ P₁ ×ˢ (-P₂))) ∧
  (IsCompactOperator (fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂))) ∧
      gelfandRadius
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inl ℝ X₁ X₂) < 1 ∧
      (1 ≤ gelfandRadius (fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂))) →
        ∃ v ∈ interior P₁ ×ˢ (-interior C₂),
          fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) v - v ∈ P₁ ×ˢ (-P₂)))
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
