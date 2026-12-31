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
import ReactionDiffusionLib.Proof.LamLou_E_1_7

/-!
# Dichotomy for competition systems (Lam–Lou, Theorem E.1.7, p. 294)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem E.1.7. In the book: assume (H1)–(H4) and put `I = [E₂, E₁]_K`. Then `ω(x) ⊂ I` for
every `x ∈ C`. If moreover "`S` has no fixed points in `I \ {E₀, E₁, E₂}`", then every
`x ∈ C \ {E₀}` has `Sⁿ(x) → E₁` or `Sⁿ(x) → E₂` as `n → ∞`, and "exactly one of the following
holds":
1. `Sⁿ(x) → E₁` as `n → ∞` for every `x = (x₁, x₂) ∈ I` with `x_i ≠ 0`, `i = 1, 2`;
2. `Sⁿ(x) → E₂` as `n → ∞` for every `x = (x₁, x₂) ∈ I` with `x_i ≠ 0`, `i = 1, 2`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_E_1_7`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem E.1.7, p. 294**.
Theorem E.1.7. In the book: assume (H1)–(H4) and put `I = [E₂, E₁]_K`. Then `ω(x) ⊂ I` for
every `x ∈ C`. If moreover "`S` has no fixed points in `I \ {E₀, E₁, E₂}`", then every
`x ∈ C \ {E₀}` has `Sⁿ(x) → E₁` or `Sⁿ(x) → E₂` as `n → ∞`, and "exactly one of the following
holds":
1. `Sⁿ(x) → E₁` as `n → ∞` for every `x = (x₁, x₂) ∈ I` with `x_i ≠ 0`, `i = 1, 2`;
2. `Sⁿ(x) → E₂` as `n → ∞` for every `x = (x₁, x₂) ∈ I` with `x_i ≠ 0`, `i = 1, 2`.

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
* "exactly one of the following holds": `Xor` of the two alternatives. -/
theorem lamlou_thm_E_1_7
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (∀ x ∈ C₁ ×ˢ C₂, omegaLimit atTop (fun n : ℕ => S^[n]) {x} ⊆
      orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0)) ∧
    ((∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
        S x = x → x = 0 ∨ x = (xhat₁, 0) ∨ x = (0, xhat₂)) →
      (∀ x ∈ C₁ ×ˢ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))) ∨
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂))) ∧
      Xor (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
          x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 (xhat₁, (0 : X₂))))
        (∀ x ∈ orderIntervalK P₁ P₂ C₁ C₂ (0, xhat₂) (xhat₁, 0),
          x.1 ≠ 0 → x.2 ≠ 0 →
        Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_E_1_7 hS
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
