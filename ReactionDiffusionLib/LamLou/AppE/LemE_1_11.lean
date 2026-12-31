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
public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.AppE.OrderIntervalK
import ReactionDiffusionLib.Proof.LamLou_E_1_11

/-!
# A sufficient condition for (H5) at `E₂` (Lam–Lou, Lemma E.1.11, p. 298)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Lemma E.1.11. In the book: if `S` is continuously differentiable near `E₂`, `DS(E₂) : X → X`
is compact, and
1. `D₂S₂(E₂) : X₂ → X₂` is strongly monotone for `X₂^+` with `r(D₂S₂(E₂)) < 1`,
2. `D₁S₁(E₂) : X₁ → X₁` is strongly monotone for `C₁`,
3. `D₁S₂(E₂)(v₁') ≠ 0` for every `v₁' ∈ Int C₁`,
then the part of (H5) about `DS(E₂)` holds.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_E_1_11`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma E.1.11, p. 298**.
In the book: if `S` is continuously differentiable near `E₂`, `DS(E₂) : X → X` is compact,
and 1. `D₂S₂(E₂) : X₂ → X₂` is strongly monotone for `X₂^+` with `r(D₂S₂(E₂)) < 1`;
2. `D₁S₁(E₂) : X₁ → X₁` is strongly monotone for `C₁`; 3. `D₁S₂(E₂)(v₁') ≠ 0` for every
`v₁' ∈ Int C₁`; then the part of (H5) about `DS(E₂)` holds.

Setting (pp. 291–292): for `i = 1, 2`, `X_i` is a Banach space whose positive cone `X_i^+` has
nonempty interior `Int X_i^+`; `X = X₁ × X₂`, with the order cone `K = X₁^+ × (−X₂^+)` playing
the main role. The state space is the solid cone `C = C₁ × C₂` of `X^+`, where each
`C_i ⊂ X_i^+` is a cone with nonempty interior `Int C_i`, and `S : C → C` is continuous. For
`x <_K y`, `[x, y]_K = {z ∈ C : x ≤_K z ≤_K y}`; `E₀ = (0, 0)`, `E₁ = (x̂₁, 0)`,
`E₂ = (0, x̂₂)` (p. 292).

Encoding (common to Section E.1).
* `X_i` real Banach; `X = X₁ × X₂` with the product norm (all norms used enter only through
  limits and small balls, so any equivalent product norm gives the same statements).
* `X_i^+` is `P_i`, `C_i` is `C_i` (solid cones, Def. B.2.1(3)); `C = C₁ ×ˢ C₂`;
  `K = P₁ ×ˢ (-P₂)`; `x ≤_K y`, `x <_K y`, `x ≪_K y` are `y - x ∈ K`, `∈ K \ {0}`,
  `∈ interior K`; `Int C = interior (C₁ ×ˢ C₂)`.
* `S : X₁ × X₂ → X₁ × X₂`; only its values on `C` are used. `Sⁿ` is `S^[n]`. `x̂_i` is `xhat_i`.
* `I = [E₂, E₁]_K` is `orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)`.
* `ω(x)` is Mathlib's `omegaLimit atTop (fun n x => S^[n] x) {x}` (the set of limits of
  subsequences of `Sⁿ(x)`, in a metric space).
* "`S` has no fixed points in `I \ {E₀, E₁, E₂}`": every fixed point in `I` is `E₀`, `E₁` or
  `E₂`.
* Deviation: (H1)–(H4) are assumed (`hS`). The lemma does not list them,
  but `E₂` is defined by (H3), and the proof uses (H1) (monotonicity of `DS(E₂)`) and (H3)
  (`D₂S₁(E₂) = 0`).
* Differentiability and `DS(E₂)` as in `CompetitionH5`; strongly monotone for a linear map:
  `T(cone \ {0}) ⊆ Int cone` (p. 258).
* Conclusion: the first bullet of (H5) (compactness of `DS(E₂)`, `r(D₂S₂(E₂)) < 1`, and the
  vector `v`). -/
theorem lamlou_lem_E_1_11
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hdiff : ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂))
    (hcpt : IsCompactOperator (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)))
    (h1 : (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) ''
        (P₂ \ {0}) ⊆ interior P₂ ∧
      gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) < 1)
    (h2 : (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
      (C₁ \ {0}) ⊆ interior C₁)
    (h3 : ∀ v ∈ interior C₁,
      (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) v ≠ 0) :
    IsCompactOperator (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) ∧
      gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) < 1 ∧
      (1 ≤ gelfandRadius (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) →
        ∃ v ∈ interior C₁ ×ˢ (-interior P₂),
          fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) v - v ∈ P₁ ×ˢ (-P₂)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_E_1_11 hS hdiff hcpt h1 h2 h3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
