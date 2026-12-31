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
import ReactionDiffusionLib.Proof.LamLou_E_1_9

/-!
# Invasion criterion at `E₂` (Lam–Lou, Proposition E.1.9, p. 297)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Proposition E.1.9. In the book: assume (H1)–(H4) and that "`S` has no fixed points in
`I \ {E₀, E₁, E₂}`". If at least one of the following conditions holds:
1. for some `δ > 0` and `u₁ ∈ C₁ \ {0}`, `S₁(tu₁, x₂) ≥ tu₁` for all `0 ≤ t ≤ 1` and
   `(0, x₂) ∈ B_δ(E₂)` (E.4);
2. `S : C → C` is "continuously differentiable in a neighborhood of `E₂`",
   `D₁S₁(E₂) : X₁ → X₁` is compact and "strongly positive w.r.t. `C₁`", and
   `r(D₁S₁(E₂)) > 1`;
then `Sⁿ(x) → E₁` for all `x = (x₁, x₂) ∈ C` with `x_i ≠ 0`.
(Cited as "Theorem E.1.9" in Section 2.3, p. 51.)

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_prop_E_1_9`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Proposition E.1.9, p. 297**.
Proposition E.1.9. In the book: assume (H1)–(H4) and that "`S` has no fixed points in
`I \ {E₀, E₁, E₂}`". If at least one of the following conditions holds:
1. for some `δ > 0` and `u₁ ∈ C₁ \ {0}`, `S₁(tu₁, x₂) ≥ tu₁` for all `0 ≤ t ≤ 1` and
   `(0, x₂) ∈ B_δ(E₂)` (E.4);
2. `S : C → C` is "continuously differentiable in a neighborhood of `E₂`",
   `D₁S₁(E₂) : X₁ → X₁` is compact and "strongly positive w.r.t. `C₁`", and
   `r(D₁S₁(E₂)) > 1`;
then `Sⁿ(x) → E₁` for all `x = (x₁, x₂) ∈ C` with `x_i ≠ 0`.
(Cited as "Theorem E.1.9" in Section 2.3, p. 51.)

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
* `S₁` is the first component; `≥` in `X₁` is the order of `X₁^+ = P₁`.
* `B_δ(E₂)` (not defined for `E₂` in the book; for `E₀`, Lemma E.1.5: `{x ∈ I : ‖x‖ ≤ δ}`) is
  read as the closed ball of radius `δ` about `E₂` in `C`: `x₂ ∈ C₂`, `‖(0, x₂) − E₂‖ ≤ δ`
  (`(tu₁, x₂)` must lie in `C`).
* Condition 2: "continuously differentiable in a neighborhood of `E₂`" as in `CompetitionH5`
  (`ContDiffOn ℝ 1 S (U ∩ C)`, derivative within `C`); `D₁S₁(E₂)` is
  `fst ∘ DS(E₂) ∘ inl`; "strongly positive w.r.t. `C₁`": `T(C₁ \ {0}) ⊆ Int C₁` (as in the
  proof, p. 297); `r` is `gelfandRadius`. -/
theorem lamlou_prop_E_1_9
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hnofix : ∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
      S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂))
    (hcond : (∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
        ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁) ∨
      ((∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
        IsCompactOperator
          (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ∧
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
          (C₁ \ {0}) ⊆ interior C₁ ∧
        1 < gelfandRadius
          (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂))) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_prop_E_1_9
      hS hnofix hcond
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
