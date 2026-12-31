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

/-!
# Discrete-time competition systems, hypotheses (H1)–(H4) (Lam–Lou, Appendix E.1, p. 292)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Section E.1, p. 292. For a continuous map `S : C → C`, the book assumes:
(H1) `S` is order compact and strictly monotone for `<_K`: `x <_K x̄` gives `S(x) <_K S(x̄)`.
(H2) There are maps `η : C → X` and `f_i : C_i → C_i` (`i = 1, 2`) with
`S(x₁, x₂) = (f₁(x₁), f₂(x₂)) + η(x₁, x₂)` and `‖η(x)‖/‖x‖ → 0` as `‖x‖ → 0`, where each `f_i`
is compact, positively homogeneous of degree one and strongly monotone for the order generated
by `C_i`, and has Bonsall cone spectral radius `r̃_{C_i}(f_i) > 1`.
(H3) `C₁ × {0}` is invariant under `S`, which has a fixed point `E₁ = (x̂₁, 0)` with
`x̂₁ ∈ Int C₁` such that `Sⁿ((x₁, 0)) → (x̂₁, 0)` for all `x₁ ∈ C₁ \ {0}`; symmetrically on
`{0} × C₂`, with fixed point `E₂ = (0, x̂₂)`.
(H4) For `x, y ∈ C` with `x <_K y` and `x ∈ Int C` or `y ∈ Int C`, `S(x) ≪_K S(y)`; and
`S(x) ∈ Int C` whenever `x = (x₁, x₂) ∈ C` has `x₁ ≠ 0` and `x₂ ≠ 0`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsCompetitionSystem`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology ContinuousLinearMap
open scoped Pointwise

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Section E.1, hypotheses (H1)–(H4)** (p. 292), together with the standing setting
(pp. 291–292). See the module docstring for a summary of the hypotheses.

Setting (pp. 291–292): for `i = 1, 2`, `X_i` is a Banach space whose positive cone `X_i^+` has
nonempty interior `Int X_i^+`; `X = X₁ × X₂`, with the order cone `K = X₁^+ × (−X₂^+)` playing
the main role. The state space is the solid cone `C = C₁ × C₂` of `X^+`, where each
`C_i ⊂ X_i^+` is a cone with nonempty interior `Int C_i`, and `S : C → C` is continuous. For
`x <_K y`, `[x, y]_K = {z ∈ C : x ≤_K z ≤_K y}`; `E₀ = (0, 0)`, `E₁ = (x̂₁, 0)`,
`E₂ = (0, x̂₂)` (p. 292).

Encoding.
* Fields `solid_P₁`, `solid_P₂`: "`X_i^+` [...] with nonempty interior" (a cone, Def. B.2.1);
  `solid_C₁`, `solid_C₂`, `C₁_subset`, `C₂_subset`: "`C_i ⊂ X_i^+` are cones with non-empty
  interior"; `mapsTo`, `continuousOn`: "`S : C → C` [is] a continuous map".
* (H1) "order compact" (p. 293): `S([(0, x₂), (x₁, 0)]_K)` has compact closure in `X` for every
  `(x₁, x₂) ∈ C`, with `[x, y]_K = {z ∈ C : x ≤_K z ≤_K y}` (`orderIntervalK`).
* (H2): the maps `η` are eliminated: `η(x) = S(x) − (f₁(x₁), f₂(x₂))`, and `‖η(x)‖/‖x‖ → 0` is
  the limit along `𝓝[C \ {0}] 0`. `f_i : X_i → X_i` with `MapsTo f_i C_i C_i`; "compact" is
  `IsCompactMapOn` (no continuity, as printed); "positively homogeneous of degree one"
  (Def. B.2.5(2)) on `C_i`; "strongly monotone" (Def. B.2.5(1)) for the cone `C_i`;
  `r̃_{C_i}(f_i)` is `bonsallConeSpectralRadius C_i f_i`. Continuity of `f_i` is not assumed
  (as printed); it follows from (H2) and continuity of `S`: `f₁` is the locally uniform limit
  on `C₁` of `x ↦ t⁻¹ S₁(tx, 0)` as `t → 0+`.
* (H3): `x̂_i` are parameters (`xhat₁`, `xhat₂`) so that `E₁`, `E₂` can be named in statements. -/
structure IsCompetitionSystem {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] (P₁ : Set X₁) (P₂ : Set X₂) (C₁ : Set X₁)
    (C₂ : Set X₂) (S : X₁ × X₂ → X₁ × X₂) (xhat₁ : X₁) (xhat₂ : X₂) : Prop where
  solid_P₁ : IsSolidCone P₁
  solid_P₂ : IsSolidCone P₂
  solid_C₁ : IsSolidCone C₁
  solid_C₂ : IsSolidCone C₂
  C₁_subset : C₁ ⊆ P₁
  C₂_subset : C₂ ⊆ P₂
  mapsTo : MapsTo S (C₁ ×ˢ C₂) (C₁ ×ˢ C₂)
  continuousOn : ContinuousOn S (C₁ ×ˢ C₂)
  h1_orderCompact : ∀ x ∈ C₁ ×ˢ C₂, IsCompact (closure (S ''
    orderIntervalK P₁ P₂ C₁ C₂ ((0 : X₁), x.2) (x.1, (0 : X₂))))
  h1_strictMono : ∀ x ∈ C₁ ×ˢ C₂, ∀ y ∈ C₁ ×ˢ C₂,
    y - x ∈ P₁ ×ˢ (-P₂) \ {0} → S y - S x ∈ P₁ ×ˢ (-P₂) \ {0}
  h2 : ∃ f₁ : X₁ → X₁, ∃ f₂ : X₂ → X₂,
    (MapsTo f₁ C₁ C₁ ∧ IsCompactMapOn C₁ f₁ ∧
      (∀ x ∈ C₁, ∀ t : ℝ, 0 ≤ t → f₁ (t • x) = t • f₁ x) ∧
      (∀ x ∈ C₁, ∀ y ∈ C₁, y - x ∈ C₁ \ {0} → f₁ y - f₁ x ∈ interior C₁) ∧
      1 < bonsallConeSpectralRadius C₁ f₁) ∧
    (MapsTo f₂ C₂ C₂ ∧ IsCompactMapOn C₂ f₂ ∧
      (∀ x ∈ C₂, ∀ t : ℝ, 0 ≤ t → f₂ (t • x) = t • f₂ x) ∧
      (∀ x ∈ C₂, ∀ y ∈ C₂, y - x ∈ C₂ \ {0} → f₂ y - f₂ x ∈ interior C₂) ∧
      1 < bonsallConeSpectralRadius C₂ f₂) ∧
    Tendsto (fun x : X₁ × X₂ => ‖S x - (f₁ x.1, f₂ x.2)‖ / ‖x‖) (𝓝[C₁ ×ˢ C₂ \ {0}] 0) (𝓝 0)
  h3_mapsTo₁ : MapsTo S (C₁ ×ˢ {(0 : X₂)}) (C₁ ×ˢ {(0 : X₂)})
  h3_mem₁ : xhat₁ ∈ interior C₁
  h3_fixed₁ : S (xhat₁, 0) = (xhat₁, 0)
  h3_tendsto₁ : ∀ x₁ ∈ C₁ \ {0}, Tendsto (fun n : ℕ => S^[n] (x₁, 0)) atTop (𝓝 (xhat₁, 0))
  h3_mapsTo₂ : MapsTo S ({(0 : X₁)} ×ˢ C₂) ({(0 : X₁)} ×ˢ C₂)
  h3_mem₂ : xhat₂ ∈ interior C₂
  h3_fixed₂ : S (0, xhat₂) = (0, xhat₂)
  h3_tendsto₂ : ∀ x₂ ∈ C₂ \ {0}, Tendsto (fun n : ℕ => S^[n] (0, x₂)) atTop (𝓝 (0, xhat₂))
  h4_strong : ∀ x ∈ C₁ ×ˢ C₂, ∀ y ∈ C₁ ×ˢ C₂, y - x ∈ P₁ ×ˢ (-P₂) \ {0} →
    (x ∈ interior (C₁ ×ˢ C₂) ∨ y ∈ interior (C₁ ×ˢ C₂)) → S y - S x ∈ interior (P₁ ×ˢ (-P₂))
  h4_interior : ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 → S x ∈ interior (C₁ ×ˢ C₂)
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
