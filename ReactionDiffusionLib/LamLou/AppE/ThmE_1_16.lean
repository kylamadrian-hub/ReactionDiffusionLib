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
public import ReactionDiffusionLib.LamLou.AppE.IsLocallyAsymptoticallyStableRelativeTo
import ReactionDiffusionLib.Proof.LamLou_E_1_16

/-!
# Global attractivity of the positive fixed point (Lam–Lou, Theorem E.1.16, p. 302)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem E.1.16. In the book: assume (H1)–(H5), that `S` has at least one positive fixed point,
and that every positive fixed point is locally asymptotically stable. Then there is a unique
positive fixed point `E*` such that `Sⁿ(x) → E*` for every `x = (x₁, x₂) ∈ C` with `x_i ≠ 0`
for `i = 1, 2`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_E_1_16`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem E.1.16, p. 302**.
In the book: assume (H1)–(H5), that `S` has at least one positive fixed point, and that every
positive fixed point is locally asymptotically stable. Then there is a unique positive fixed
point `E*` such that `Sⁿ(x) → E*` for every `x = (x₁, x₂) ∈ C` with `x_i ≠ 0` for `i = 1, 2`.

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
* "positive fixed point": a fixed point in `Int C` (p. 293).
* "every positive fixed point is locally asymptotically stable": relative to the state space
  `C` (`IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E`); since
  `E ∈ Int C`, this is the same as relative to `I` or to the whole space.
* "there is a unique positive fixed point `E*` such that `Sⁿ(x) → E*` for every [...]": there
  is exactly one positive fixed point, and it attracts every `x ∈ C` with `x₁, x₂ ≠ 0`
  (equivalent to the other reading, since a positive fixed point has both
  components nonzero and is fixed, so it converges to `E*` only if it equals `E*`). -/
theorem lamlou_thm_E_1_16
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hpos : ∃ E ∈ interior (C₁ ×ˢ C₂), S E = E)
    (hlas : ∀ E ∈ interior (C₁ ×ˢ C₂), S E = E →
      IsLocallyAsymptoticallyStableRelativeTo S (C₁ ×ˢ C₂) E) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es ∧
      (∀ E ∈ interior (C₁ ×ˢ C₂), S E = E → E = Es) ∧
      ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_E_1_16 hS hH5 hpos hlas
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
