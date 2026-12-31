/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
public import ReactionDiffusionLib.LamLou.Ch04.AdjointDivParabolicOp

/-!
# Adjoint bundles (Lam–Lou, Definition 4.2.1, second part)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
4.2.1 (p. 81): `ψ(x, t) ∈ C^{2,1}(Ω̄ × ℝ)` is called the adjoint bundle when (4.19) holds:
`−∂_t ψ + L* ψ = c(x, t) ψ + H(t) ψ` in `Ω × ℝ`, `B* ψ = 0` on `∂Ω × ℝ`,
`∫_Ω φ(x, t) ψ(x, t) dx = 1` and `ψ > 0` in `Ω̄ × ℝ`; here
`L* ψ = −∂_{x_j}(a^{ij} ∂_{x_i} ψ) − b^i ∂_{x_i} ψ` and `B* ψ = n_j a^{ij} ∂_{x_i} ψ + p^0 ψ`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsDivAdjointBundle`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  4.2.1, (4.19), p. 81.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

/-- **Lam–Lou, Definition 4.2.1, (4.19)** (p. 81). `ψ` is the adjoint bundle of the normalized
principal Floquet bundle `(φ, H)` corresponding to `A = (a^{ij}, b^i, c, p^0)`.

Encoding.
* `ψ ∈ C^{2,1}(Ω̄ × ℝ)` (`IsC21UpToBoundary Ω univ ψ`);
* `−∂_t ψ + L* ψ = c ψ + H(t) ψ` at every point of `Ω × ℝ` (`adjointDivParabolicOp`);
* `B* ψ = n_j a^{ij} ∂_{x_i} ψ + p^0 ψ = 0` on `∂Ω × ℝ`, with the continuous extension of the
  spatial derivative and the outward unit normal `n = −inwardUnitNormal Ω`;
* `∫_Ω φ(x, t) ψ(x, t) dx = 1` for every `t ∈ ℝ` (the book's "for all `t`" of (4.18) is read in
  (4.19) as well; cf. (4.26), p. 82), and `ψ > 0` in `Ω̄ × ℝ`. -/
def IsDivAdjointBundle {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (H : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsC21UpToBoundary Ω Set.univ ψ ∧
    (∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ),
      adjointDivParabolicOp a b ψ X = c X * ψ X + H X.2 * ψ X) ∧
    (∃ Dψ : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Dψ (closure Ω ×ˢ Set.univ) ∧
      (∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), HasFDerivAt (fun y => ψ (y, X.2)) (Dψ X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ (Set.univ : Set ℝ),
        ∑ j, (-inwardUnitNormal Ω X.1) j *
            ∑ i, a X i j * Dψ X (EuclideanSpace.single i 1) +
          p0 X * ψ X = 0) ∧
    (∀ t : ℝ, ∫ x in Ω, φ (x, t) * ψ (x, t) = 1) ∧
    ∀ X ∈ closure Ω ×ˢ (Set.univ : Set ℝ), 0 < ψ X

end ReactionDiffusionLib.LamLou

end
