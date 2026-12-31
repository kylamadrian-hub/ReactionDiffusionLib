/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.IndexE15.IndexZero
public import ReactionDiffusionLib.LamLou.Internal.DancerHess.IndexStep

/-!
# Hypothesis (ii) of Lemma D.1.3 at `θ = E₀` (Lam–Lou, Lemma E.1.5)

Lam–Lou, proof of Theorem E.1.7: "By Lemmas E.1.4 and E.1.5, we can now apply Lemma D.1.3".
Hypothesis (ii) of Lemma D.1.3 for `θ = E₀`: "`θ` is an isolated fixed point and
`i(S, B_δ(θ), Ĩ) = 0` for all small `δ`". This file restates
`IndexE15.isolated_and_index_inter_ball_eq_zero` with `DancerHess.IsIsolatedFixedPointIn`, in
exactly the form of the hypothesis `hii` of `DancerHess.lem_D_1_3_of_step4` (with
`K = P₁ ×ˢ (-P₂)`, `C = C₁ ×ˢ C₂`, `u₁ = E₂ = (0, x̂₂)`, `u₂ = E₁ = (x̂₁, 0)`, `θ = 0`).

## Main results

* `ReactionDiffusionLib.LamLou.IndexE15.hypothesisII_E₀`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Lemma E.1.5 and Theorem E.1.7; Appendix D, Lemma D.1.3.
-/

public section

namespace ReactionDiffusionLib.LamLou.IndexE15

open Set Filter Topology Metric
open ReactionDiffusionLib.LamLou.FixedPointIndex ReactionDiffusionLib.LamLou.DancerHess
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- **Lam–Lou, Lemma E.1.5, as hypothesis (ii) of Lemma D.1.3 for `θ = E₀`**: `E₀` is an
isolated fixed point of `S` in `Ĩ = [E₂, E₁]_K` and `i(S, Ĩ ∩ B_δ(E₀), Ĩ) = 0` for all small
`δ > 0` (relatively open balls; see `IndexE15.isolated_and_index_inter_ball_eq_zero`). -/
theorem hypothesisII_E₀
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
    (hxhat : xhat₁ ∈ interior C₁ ∧ xhat₂ ∈ interior C₂)
    (hc : IsCompact (closure (S '' orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂)
      ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)))))
    (hcl : closure (S '' orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂)
      ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) ⊆
      orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) :
    IsIsolatedFixedPointIn S
        (orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂))) 0 ∧
      ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
        index S (orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)) ∩
          ball 0 δ) (orderInterval (P₁ ×ˢ (-P₂)) (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) (xhat₁, (0 : X₂)))
          = 0 :=
  isolated_and_index_inter_ball_eq_zero hP₁ hP₂ hC₁ hC₂ hC₁P hC₂P hSC hScont hS2 hxhat hc hcl

end ReactionDiffusionLib.LamLou.IndexE15

end
