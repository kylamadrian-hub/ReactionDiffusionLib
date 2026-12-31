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
import ReactionDiffusionLib.Proof.LamLou_E_1_8

/-!
# Sufficient conditions for a positive fixed point (Lam–Lou, Corollary E.1.8, p. 296)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Corollary E.1.8. In the book: under (H1)–(H4), `S` has a positive fixed point provided one of
three conditions holds: `E₁` and `E₂` are both locally asymptotically stable relative to `I`;
`E₁` and `E₂` are both unstable relative to `I`; or `ω(x) ∩ Int C` is nonempty for some point
`x ∈ X`.
The second condition is stated as "neither `E₁` nor `E₂` is locally asymptotically stable
relative to `I`"; the third with `x ∈ C`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_E_1_8`
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary E.1.8, p. 296**.
In the book: under (H1)–(H4), `S` has a positive fixed point provided one of three conditions
holds:
• `E₁` and `E₂` are both locally asymptotically stable relative to `I`;
• `E₁` and `E₂` are both unstable relative to `I`;
• `ω(x) ∩ Int C` is nonempty for some point `x ∈ X`.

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
* "locally asymptotically stable relative to `I`" is `IsLocallyAsymptoticallyStableRelativeTo S I`
  (Lyapunov stable and locally attractive within `I`; the book does not define it).
* Second condition: stated as "neither `E₁` nor `E₂` is locally
  asymptotically stable relative to `I`". The book does not define "unstable relative to `I`";
  this form is implied by both readings of the word, so the corollary as stated contains the
  printed one under either reading.
  - Not Lyapunov stable relative to `I` (`IsUnstableRelativeTo`): local asymptotic stability
    includes stability, so it fails.
  - Repelling, in the sense of the book's gloss on p. 296 ("any trajectory in `Int C` does not
    converge to `E₂`"): every neighbourhood of `E₂` in `I` contains points of `I ∩ Int C`
    (e.g. `(t x̂₁, (1 − t) x̂₂)`, `0 < t < 1`), whose orbits do not converge to `E₂`; hence `E₂`
    is not locally attractive relative to `I`, and likewise for `E₁`.
  A stronger reading, "no orbit from `I \ {E₂}` near `E₂` converges to `E₂`", is never
  satisfied in this setting: by (H3), orbits starting on the face `{0} × C₂` of `I` near `E₂`
  (e.g. `(0, s x̂₂)`, `0 < s < 1`) converge to `E₂`, and symmetrically at `E₁`.
* Third condition: "a point `x ∈ X`" reads "a point `x ∈ C`" (`S` is only defined on `C`).
* "positive fixed point": a fixed point in `Int C` (p. 293). -/
theorem lamlou_cor_E_1_8
    {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
    {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hcond : (IsLocallyAsymptoticallyStableRelativeTo S
          (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) (xhat₁, (0 : X₂)) ∧
        IsLocallyAsymptoticallyStableRelativeTo S
          (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ((0 : X₁), xhat₂)) ∨
      (¬ IsLocallyAsymptoticallyStableRelativeTo S
          (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) (xhat₁, (0 : X₂)) ∧
        ¬ IsLocallyAsymptoticallyStableRelativeTo S
          (orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ((0 : X₁), xhat₂)) ∨
      ∃ x ∈ C₁ ×ˢ C₂,
        (omegaLimit atTop (fun n : ℕ => S^[n]) {x} ∩ interior (C₁ ×ˢ C₂)).Nonempty) :
    ∃ Es ∈ interior (C₁ ×ˢ C₂), S Es = Es :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_E_1_8 hS hcond
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
