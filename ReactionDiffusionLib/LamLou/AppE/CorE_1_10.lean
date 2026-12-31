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
import ReactionDiffusionLib.Proof.LamLou_E_1_10

/-!
# Coexistence under mutual invasibility (Lam–Lou, Corollary E.1.10, p. 298)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Corollary E.1.10. In the book: under (H1)–(H4), if `E₁` and `E₂` are both linearly unstable
(for `E₂`: at least one of the two conditions of Proposition E.1.9 holds; for `E₁`: the
symmetric statement), then `S` has at least one positive fixed point `E*`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_E_1_10`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary E.1.10, p. 298**.
In the book: under (H1)–(H4), if `E₁` and `E₂` are both linearly unstable (for `E₂`: at least
one of the two conditions of Proposition E.1.9 holds; for `E₁`: the symmetric statement), then
`S` has at least one positive fixed point `E*`.

Setting (pp. 291–292): for `i = 1, 2`, `X_i` is a Banach space whose positive cone `X_i^+` has
nonempty interior `Int X_i^+`; `X = X₁ × X₂`, ordered mainly by the cone `K = X₁^+ × (−X₂^+)`;
the state space is a solid cone `C = C₁ × C₂` of `X^+`, with cones `C_i ⊂ X_i^+` of nonempty
interior `Int C_i`; for `x <_K y`, `[x, y]_K = {z ∈ C : x ≤_K z ≤_K y}`. `S : C → C` is
continuous; `E₀ = (0, 0)`, `E₁ = (x̂₁, 0)`, `E₂ = (0, x̂₂)` (p. 292).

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
* "linearly unstable" is defined in the statement: `hE₂` is the disjunction of conditions 1, 2
  of Proposition E.1.9; `hE₁` is the symmetric disjunction (roles of the components swapped:
  `S₂(x₁, tu₂) ≥ tu₂` near `E₁`; `D₂S₂(E₁)` compact, strongly positive w.r.t. `C₂`,
  `r(D₂S₂(E₁)) > 1`).
* "positive fixed point": a fixed point in `Int C` (p. 293: a fixed point `E*` is called positive
  if it lies in the interior of `C`). -/
theorem lamlou_cor_E_1_10
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hE₂ : (∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
        ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁) ∨
      ((∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
        IsCompactOperator
          (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ∧
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
          (C₁ \ {0}) ⊆ interior C₁ ∧
        1 < gelfandRadius
          (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂)))
    (hE₁ : (∃ δ > 0, ∃ u₂ ∈ C₂ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ C₁,
        ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ → (S (x₁, t • u₂)).2 - t • u₂ ∈ P₂) ∨
      ((∃ U ∈ 𝓝 (xhat₁, (0 : X₂)), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
        IsCompactOperator
          (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ∧
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ''
          (C₂ \ {0}) ⊆ interior C₂ ∧
        1 < gelfandRadius
          (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂))) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_E_1_10
      hS hE₂ hE₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
