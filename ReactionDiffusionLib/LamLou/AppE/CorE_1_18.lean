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
public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
import ReactionDiffusionLib.Proof.LamLou_E_1_18

/-!
# Uniqueness and attractivity under compression (Lam–Lou, Corollary E.1.18, p. 303)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Corollary E.1.18: if, besides the assumptions of Theorem E.1.17, every positive fixed point is
locally asymptotically stable, then there is a unique positive fixed point `E^*`, and
`Sⁿ(x) → E^*` for every `x = (x₁, x₂) ∈ C` with `x_i ≠ 0` for `i = 1, 2`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_E_1_18`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary E.1.18, p. 303**.
In the book: if, besides the assumptions of Theorem E.1.17, every positive fixed point is
locally asymptotically stable, then there is a unique positive fixed point `E^*`, and
`Sⁿ(x) → E^*` for every `x = (x₁, x₂) ∈ C` with `x_i ≠ 0` for `i = 1, 2`.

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
* The assumptions of Theorem E.1.17 are the binders `hS … hE₂`, verbatim as
  in `lamlou_thm_E_1_17`.
* "continuously differentiable in a neighborhood of `E₁` and `E₂`": as in `CompetitionH5`
  (`ContDiffOn ℝ 1 S (U ∩ C)` for a neighbourhood `U` of `E_i`; `DS(E_i)` is
  `fderivWithin ℝ S C E_i`). `D_jS_j(E)` is `fst/snd ∘L DS(E) ∘L inl/inr`; `r` is
  `gelfandRadius`; "compact" is `IsCompactOperator`; "strongly positive w.r.t. `C_j`" is
  `T(C_j \ {0}) ⊆ Int C_j` (as in Prop. E.1.9).
* In Theorem E.1.17 the maps are `D₂S₂(E₁) : X₂ → X₂` and `D₁S₁(E₂) : X₁ → X₁`, as in the
  Lean types (the book writes `X₁ → X₁` and `X₂ → X₂`).
* "positive fixed point": a fixed point in `Int C` (p. 293).
* "every positive fixed point is locally asymptotically stable": relative to the state space
  `C` (`IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E`); since
  `E ∈ Int C`, this is the same as relative to `I` or to the whole space.
* "there is a unique positive fixed point `E*` such that `Sⁿ(x) → E*` for every [...]": there
  is exactly one positive fixed point, and it attracts every `x ∈ C` with `x₁, x₂ ≠ 0`
  (equivalent to the other reading, since a positive fixed point has both
  components nonzero and is fixed, so it converges to `E*` only if it equals `E*`). -/
theorem lamlou_cor_E_1_18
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
    (hlas : ∀ E ∈ interior (C₁ ×ˢ C₂), S E = E →
      IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es ∧
      (∀ E ∈ interior (C₁ ×ˢ C₂), S E = E → E = Es) ∧
      ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_E_1_18 hS hdiff hE₁ hE₂ hlas
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
