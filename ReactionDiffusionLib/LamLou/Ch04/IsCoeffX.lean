/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch04.IsParabolicHolderOnePlus
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNorm

/-!
# The coefficient set `X_coeff` (Lam–Lou, (4.20))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §4.2
(pp. 80–81): `p^0 ∈ C^{1+β,(1+β)/2}(∂Ω × ℝ)` is nonnegative, `a^{ij}(x), b^i ∈
C^{1+β,(1+β)/2}(Ω̄ × ℝ)` for some `0 < β < 1`, and `(a^{ij})` is symmetric with, for some
`Λ > 1`, (4.17) `(1/Λ)|ξ|² ≤ a^{ij}(x, t) ξ_i ξ_j ≤ Λ|ξ|²` for `x ∈ Ω, t ∈ ℝ, ξ ∈ ℝ^N`. The space
(4.20) is `X_coeff = {(a^{ij}, b^i, c, p^0) ∈ X̂ : p^0 ≥ 0 and (4.17) holds}`, with
`X̂ = [C^{1+β,(1+β)/2}(Ω̄ × ℝ)]^{N²+N} × C^{β,β/2}(Ω̄ × ℝ) × C^{1+β,(1+β)/2}(∂Ω × ℝ)`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsCoeffX`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §4.2,
  (4.16)–(4.17), p. 80; (4.20), p. 81.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open ReactionDiffusionLib.ParabolicEmbedding

/-- **Lam–Lou, (4.20) (p. 81)**, `(a^{ij}, b^i, c, p^0) ∈ X_coeff` for the exponent `β`:
* `a^{ij}, b^i ∈ C^{1+β,(1+β)/2}(Ω̄ × ℝ)` (`IsParabolicHolderOnePlus`, componentwise), time
  dependent as in (4.15), (4.17) and `X̂`;
* `c ∈ C^{β,β/2}(Ω̄ × ℝ)`: the parabolic Hölder norm `|c|_{β}` over `Ω̄ × ℝ` is finite;
* `p^0 ∈ C^{1+β,(1+β)/2}(∂Ω × ℝ)`: `p^0` is the restriction to `∂Ω × ℝ` of some
  `P ∈ C^{1+β,(1+β)/2}(Ω̄ × ℝ)` (for a smooth bounded domain, equivalent to the intrinsic space
  on the boundary);
* `p^0 ≥ 0` on `∂Ω × ℝ`;
* `(a^{ij})` symmetric on `Ω̄ × ℝ` (stated before (4.17));
* (4.17) for some `Λ > 1`. -/
def IsCoeffX {N : ℕ} (β : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (∀ i j, IsParabolicHolderOnePlus β Ω Set.univ (fun X => a X i j)) ∧
    (∀ i, IsParabolicHolderOnePlus β Ω Set.univ (fun X => b X i)) ∧
    holderNorm β (closure Ω ×ˢ Set.univ) c < ⊤ ∧
    (∃ P : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsParabolicHolderOnePlus β Ω Set.univ P ∧
      ∀ X ∈ frontier Ω ×ˢ (Set.univ : Set ℝ), P X = p0 X) ∧
    (∀ X ∈ frontier Ω ×ˢ (Set.univ : Set ℝ), 0 ≤ p0 X) ∧
    (∀ X ∈ closure Ω ×ˢ (Set.univ : Set ℝ), ∀ i j, a X i j = a X j i) ∧
    ∃ Λ : ℝ, 1 < Λ ∧ ∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), ∀ ξ : EuclideanSpace ℝ (Fin N),
      1 / Λ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a X i j * ξ i * ξ j ≤ Λ * ‖ξ‖ ^ 2

end ReactionDiffusionLib.LamLou

end
