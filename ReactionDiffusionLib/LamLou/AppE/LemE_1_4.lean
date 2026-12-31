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
import ReactionDiffusionLib.Proof.LamLou_E_1_4

/-!
# Orbits on the axes leave `E₀` (Lam–Lou, Lemma E.1.4, p. 293)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Lemma E.1.4: under (H3), `Sⁿ(x) ↛ E₀` for every `x ∈ C` with `x <_K E₀` or `x >_K E₀`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_E_1_4`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma E.1.4, p. 293**.
In the book: under (H3), `Sⁿ(x) ↛ E₀` for every `x ∈ C` with `x <_K E₀` or `x >_K E₀`.

Setting (pp. 291–292): for `i = 1, 2`, `X_i` is a Banach space with a positive cone `X_i^+`
whose interior `Int X_i^+` is nonempty; `X = X₁ × X₂`, ordered mainly by the cone
`K = X₁^+ × (−X₂^+)`. The state space is the solid cone `C = C₁ × C₂` of `X^+`, where
`C_i ⊂ X_i^+` are cones with nonempty interior `Int C_i`; for `x <_K y`,
`[x, y]_K = {z ∈ C : x ≤_K z ≤_K y}`. `S : C → C` is continuous, and
`E₀ = (0, 0)`, `E₁ = (x̂₁, 0)`, `E₂ = (0, x̂₂)` (p. 292).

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
* Only the standing setting and (H3) are assumed (as printed), not the full
  `IsCompetitionSystem`: the binders `hP₁ … hS3₂` correspond to the fields
  `solid_P₁ … h3_tendsto₂` of `IsCompetitionSystem`. -/
theorem lamlou_lem_E_1_4
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hP₁ : IsSolidCone P₁) (hP₂ : IsSolidCone P₂) (hC₁ : IsSolidCone C₁) (hC₂ : IsSolidCone C₂)
    (hC₁P : C₁ ⊆ P₁) (hC₂P : C₂ ⊆ P₂) (hSC : MapsTo S (C₁ ×ˢ C₂) (C₁ ×ˢ C₂))
    (hScont : ContinuousOn S (C₁ ×ˢ C₂))
    (hS3₁ : MapsTo S (C₁ ×ˢ {(0 : X₂)}) (C₁ ×ˢ {(0 : X₂)}) ∧ xhat₁ ∈ interior C₁ ∧
      S (xhat₁, 0) = (xhat₁, 0) ∧
      ∀ x₁ ∈ C₁ \ {0}, Tendsto (fun n : ℕ => S^[n] (x₁, 0)) atTop (𝓝 (xhat₁, 0)))
    (hS3₂ : MapsTo S ({(0 : X₁)} ×ˢ C₂) ({(0 : X₁)} ×ˢ C₂) ∧ xhat₂ ∈ interior C₂ ∧
      S (0, xhat₂) = (0, xhat₂) ∧
      ∀ x₂ ∈ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] (0, x₂)) atTop (𝓝 (0, xhat₂))) :
    ∀ x ∈ C₁ ×ˢ C₂, (0 - x ∈ P₁ ×ˢ (-P₂) \ {0} ∨ x - 0 ∈ P₁ ×ˢ (-P₂) \ {0}) →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_E_1_4
      hP₁ hP₂ hC₁ hC₂ hC₁P hC₂P hSC hScont hS3₁ hS3₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
