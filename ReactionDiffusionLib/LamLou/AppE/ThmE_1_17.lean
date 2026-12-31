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
import ReactionDiffusionLib.Proof.LamLou_E_1_17

/-!
# Compression result of Hess and Lazer (Lam–Lou, Theorem E.1.17, p. 303)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem E.1.17 (Hess and Lazer's compression result). In the book: assume (H1)–(H4), that
`S : C → C` is continuously differentiable near `E₁` and near `E₂`, and that
• `D₂S₂(E₁) : X₂ → X₂` is compact, strongly positive for `C₂`, with `r(D₂S₂(E₁)) > 1`;
• `D₁S₁(E₂) : X₁ → X₁` is compact, strongly positive for `C₁`, with `r(D₁S₁(E₂)) > 1`.
Then `S` has fixed points `E_*, E^*` with `E₂ ≪_K E_* ≤_K E^* ≪_K E₁` such that
1. `Sⁿ(x) → E_*` for `x = (x₁, x₂) ∈ [E₂, E_*]` with `x₁ ≠ 0`;
2. `Sⁿ(x) → E^*` for `x = (x₁, x₂) ∈ [E^*, E₁]` with `x₂ ≠ 0`;
3. `ω(x) ⊂ [E_*, E^*]` for every `x = (x₁, x₂) ∈ C` with `x₁ ≠ 0` and `x₂ ≠ 0`.
Moreover, when `E_* = E^*`, `Sⁿ(x) → E^*` for all such `x`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_E_1_17`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem E.1.17, p. 303**.
Theorem E.1.17 (Hess and Lazer's compression result). In the book: assume (H1)–(H4), that
`S : C → C` is continuously differentiable near `E₁` and near `E₂`, and that
• `D₂S₂(E₁) : X₂ → X₂` is compact, strongly positive for `C₂`, with `r(D₂S₂(E₁)) > 1`;
• `D₁S₁(E₂) : X₁ → X₁` is compact, strongly positive for `C₁`, with `r(D₁S₁(E₂)) > 1`.
Then `S` has fixed points `E_*, E^*` with `E₂ ≪_K E_* ≤_K E^* ≪_K E₁` such that
1. `Sⁿ(x) → E_*` for `x = (x₁, x₂) ∈ [E₂, E_*]` with `x₁ ≠ 0`;
2. `Sⁿ(x) → E^*` for `x = (x₁, x₂) ∈ [E^*, E₁]` with `x₂ ≠ 0`;
3. the omega limit set satisfies `ω(x) ⊂ [E_*, E^*]` for every `x = (x₁, x₂) ∈ C` with
   `x₁ ≠ 0` and `x₂ ≠ 0`.
Moreover, when `E_* = E^*`, `Sⁿ(x) → E^*` for all such `x`.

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
* "continuously differentiable in a neighborhood of `E₁` and `E₂`": as in `CompetitionH5`
  (`ContDiffOn ℝ 1 S (U ∩ C)` for a neighbourhood `U` of `E_i`; `DS(E_i)` is
  `fderivWithin ℝ S C E_i`). `D_jS_j(E)` is `fst/snd ∘L DS(E) ∘L inl/inr`; `r` is
  `gelfandRadius`; "compact" is `IsCompactOperator`; "strongly positive w.r.t. `C_j`" is
  `T(C_j \ {0}) ⊆ Int C_j` (as in Prop. E.1.9).
* The maps are `D₂S₂(E₁) : X₂ → X₂` and `D₁S₁(E₂) : X₁ → X₁`, the spaces on which these
  partial derivatives act (the book writes `X₁ → X₁` and `X₂ → X₂`); the Lean types follow this.
* `E_*`, `E^*` are `Elo`, `Ehi`, fixed points in `C`; `[E₂, E_*]`, `[E^*, E₁]`, `[E_*, E^*]`
  are `orderIntervalK` (`{z ∈ C : … ≤_K z ≤_K …}`).
* The final sentence ("If, in addition, `E_* = E^*`, …") is the last conjunct, inside the
  existential. -/
theorem lamlou_thm_E_1_17
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hdiff : (∃ U ∈ 𝓝 (xhat₁, (0 : X₂)), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
      ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂))
    (hE₁ : IsCompactOperator
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ∧
      (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ''
        (C₂ \ {0}) ⊆ interior C₂ ∧
      1 < gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂))
    (hE₂ : IsCompactOperator
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ∧
      (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
        (C₁ \ {0}) ⊆ interior C₁ ∧
      1 < gelfandRadius
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂))
    :
    ∃ Elo ∈ C₁ ×ˢ C₂, ∃ Ehi ∈ C₁ ×ˢ C₂, S Elo = Elo ∧ S Ehi = Ehi ∧
      Elo - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)) ∧ Ehi - Elo ∈ P₁ ×ˢ (-P₂) ∧
      (xhat₁, (0 : X₂)) - Ehi ∈ interior (P₁ ×ˢ (-P₂)) ∧
      (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) Elo, x.1 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Elo)) ∧
      (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ Ehi (xhat₁, (0 : X₂)), x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Ehi)) ∧
      (∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆ orderIntervalK P₁ P₂ C₁ C₂ Elo Ehi) ∧
      (Elo = Ehi → ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Ehi)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_E_1_17
      hS hdiff hE₁ hE₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
