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
public import ReactionDiffusionLib.LamLou.AppE.OrderIntervalK
import ReactionDiffusionLib.Proof.LamLou_E_1_5

/-!
# `E₀` is an isolated fixed point in `I` (Lam–Lou, Lemma E.1.5, first half, p. 294)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Lemma E.1.5. In the book: under (H2), for some `δ > 0` the point `E₀ = (0, 0)` is the only
fixed point of `S` in `B_δ(E₀) = {x ∈ I : ‖x‖ ≤ δ}`, and `i(S, B_δ(E₀), I) = 0`.
(First half only; the index statement `i(S, B_δ(E₀), I) = 0` is not formalized here.)

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_E_1_5`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma E.1.5 (first half), p. 294**.
In the book: under (H2), for some `δ > 0` the point `E₀ = (0, 0)` is the only fixed point of
`S` in `B_δ(E₀) = {x ∈ I : ‖x‖ ≤ δ}`, and `i(S, B_δ(E₀), I) = 0`.
(First half only; the index statement `i(S, B_δ(E₀), I) = 0` is not formalized here.)

Setting (pp. 291–292). For `i = 1, 2`, `X_i` is a Banach space with a positive cone `X_i^+`
whose interior `Int X_i^+` is nonempty; `X = X₁ × X₂`, and the main cone is
`K = X₁^+ × (−X₂^+)`. The state space is a solid cone `C = C₁ × C₂` of `X^+`, where the
`C_i ⊂ X_i^+` are cones with nonempty interior `Int C_i`; for `x <_K y`,
`[x, y]_K = {z ∈ C : x ≤_K z ≤_K y}`. `S : C → C` is continuous; `E₀ = (0, 0)`,
`E₁ = (x̂₁, 0)`, `E₂ = (0, x̂₂)` (p. 292).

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
* Only the uniqueness assertion is stated; the fixed-point index assertion
  `i(S, B_δ(E₀), I) = 0` needs the index of Appendix A and is not formalized here.
* Hypotheses: the standing setting and (H2), as printed (binders
  `hP₁ … hScont`, `hS2` correspond to the fields `solid_P₁ … continuousOn`, `h2` of
  `IsCompetitionSystem`), plus the
  part of (H3) that defines `E₁`, `E₂` and hence `I`: `x̂_i ∈ Int C_i` (`hxhat`). No other part
  of (H1), (H3), (H4) is assumed.
* "`E₀` is the unique fixed point of `S` in `B_δ(E₀)`": `E₀ ∈ B_δ(E₀)`, `S(E₀) = E₀`, and every
  fixed point in `B_δ(E₀)` is `E₀`. `B_δ(E₀) = {x ∈ I : ‖x‖ ≤ δ}` as printed. -/
theorem lamlou_lem_E_1_5
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hP₁ : IsSolidCone P₁) (hP₂ : IsSolidCone P₂) (hC₁ : IsSolidCone C₁) (hC₂ : IsSolidCone C₂)
    (hC₁P : C₁ ⊆ P₁) (hC₂P : C₂ ⊆ P₂) (hSC : MapsTo S (C₁ ×ˢ C₂) (C₁ ×ˢ C₂))
    (hScont : ContinuousOn S (C₁ ×ˢ C₂))
    (hS2 : ∃ f₁ : X₁ → X₁, ∃ f₂ : X₂ → X₂,
      (MapsTo f₁ C₁ C₁ ∧ IsCompactMapOn C₁ f₁ ∧
        (∀ x ∈ C₁, ∀ t : ℝ, 0 ≤ t → f₁ (t • x) = t • f₁ x) ∧
        (∀ x ∈ C₁, ∀ y ∈ C₁, y - x ∈ C₁ \ {0} → f₁ y - f₁ x ∈ interior C₁) ∧
        1 < bonsallConeSpectralRadius C₁ f₁) ∧
      (MapsTo f₂ C₂ C₂ ∧ IsCompactMapOn C₂ f₂ ∧
        (∀ x ∈ C₂, ∀ t : ℝ, 0 ≤ t → f₂ (t • x) = t • f₂ x) ∧
        (∀ x ∈ C₂, ∀ y ∈ C₂, y - x ∈ C₂ \ {0} → f₂ y - f₂ x ∈ interior C₂) ∧
        1 < bonsallConeSpectralRadius C₂ f₂) ∧
      Tendsto (fun x : X₁ × X₂ => ‖S x - (f₁ x.1, f₂ x.2)‖ / ‖x‖) (𝓝[C₁ ×ˢ C₂ \ {0}] 0) (𝓝 0))
    (hxhat : xhat₁ ∈ interior C₁ ∧ xhat₂ ∈ interior C₂) :
    ∃ δ > (0 : ℝ),
      ((0 : X₁ × X₂) ∈ (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ∧ S 0 = 0) ∧
      ∀ x ∈ (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))),
        ‖x‖ ≤ δ → S x = x → x = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_E_1_5
      hP₁ hP₂ hC₁ hC₂ hC₁P hC₂P hSC hScont hS2 hxhat
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
