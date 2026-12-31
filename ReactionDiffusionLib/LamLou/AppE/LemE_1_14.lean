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
public import ReactionDiffusionLib.LamLou.AppE.CompetitionH5
import ReactionDiffusionLib.Proof.LamLou_E_1_14

/-!
# `E₂` is repelling (Lam–Lou, Lemma E.1.14, p. 300)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Lemma E.1.14. In the book: assume (H1)–(H5), and that
1. `E₂` is an isolated fixed point;
2. some fixed point `E*` satisfies `E₂ ≪_K E* ≤_K E₁`, and `Sⁿ(x) → E*` for every
   `x = (x₁, x₂) ∈ [E₂, E*]` with `x₁ ≠ 0`.
Then `Sⁿ(x₁, x₂) ↛ E₂` whenever `x_i ≠ 0` for `i = 1, 2`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_E_1_14`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma E.1.14, p. 300**.
Lemma E.1.14. In the book: assume (H1)–(H5), and that
1. `E₂` is an isolated fixed point;
2. some fixed point `E*` satisfies `E₂ ≪_K E* ≤_K E₁`, and `Sⁿ(x) → E*` for every
   `x = (x₁, x₂) ∈ [E₂, E*]` with `x₁ ≠ 0`.
Then `Sⁿ(x₁, x₂) ↛ E₂` whenever `x_i ≠ 0` for `i = 1, 2`.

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
* "isolated fixed point": some neighbourhood of `E₂` contains no other fixed point in `C`.
* `E*` is the parameter `Es ∈ C`; `[E₂, E*]` is `[E₂, E*]_K = {z ∈ C : E₂ ≤_K z ≤_K E*}`.
* The conclusion is for `x ∈ C`. -/
theorem lamlou_lem_E_1_14
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hiso : ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ∀ y ∈ U ∩ C₁ ×ˢ C₂, S y = y → y = (0, xhat₂))
    {Es : X₁ × X₂} (hEsC : Es ∈ C₁ ×ˢ C₂) (hEsfix : S Es = Es)
    (hEs₂ : Es - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)))
    (hEs₁ : (xhat₁, (0 : X₂)) - Es ∈ P₁ ×ˢ (-P₂))
    (hEsattr : ∀ x ∈ C₁ ×ˢ C₂, x - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) → Es - x ∈ P₁ ×ˢ (-P₂) →
      x.1 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es)) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_E_1_14
      hS hH5 hiso hEsC hEsfix hEs₂ hEs₁ hEsattr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
