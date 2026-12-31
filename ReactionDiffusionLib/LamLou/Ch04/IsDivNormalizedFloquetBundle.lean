/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
public import ReactionDiffusionLib.LamLou.Ch04.DivParabolicOp

/-!
# Normalized principal Floquet bundles, divergence form (Lam–Lou, Definition 4.2.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
4.2.1 (p. 81), first part. In the book: a pair `(φ(x, t), H(t)) ∈ C^{2,1}(Ω̄ × ℝ) × C(ℝ)` is
the normalized principal Floquet bundle corresponding to `A = (a^{ij}, b^i, c, p^0)` when it
satisfies (4.18) `∂_t φ + L φ = c(x, t) φ + H(t) φ` in `Ω × ℝ`, `B φ = 0` on `∂Ω × ℝ`, `φ > 0`
in `Ω̄ × ℝ` and `∫_Ω φ(x, t) dx = 1` for every `t ∈ ℝ`. Here (4.16) (p. 80):
"`B φ := n_i(x)[a^{ij}(x, t) ∂_{x_j} φ − b^i(x, t) φ] + p^0(x, t) φ` for `x ∈ ∂Ω`."

## Main definitions

* `ReactionDiffusionLib.LamLou.IsDivNormalizedFloquetBundle`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (4.15)–
  (4.16), p. 80; Definition 4.2.1, (4.18), p. 81.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory TauCeti.PDE

/-- **Lam–Lou, Definition 4.2.1, (4.18)** (p. 81). `(φ, H)` is the normalized principal Floquet
bundle corresponding to `A = (a^{ij}, b^i, c, p^0)`.

Encoding.
* `φ ∈ C^{2,1}(Ω̄ × ℝ)` (`IsC21UpToBoundary Ω univ φ`), `H` continuous;
* `∂_t φ + L φ = c φ + H(t) φ` at every point of `Ω × ℝ`, with the divergence-form `L` of (4.15)
  (`divParabolicOp`);
* `B φ = n_i (a^{ij} ∂_{x_j} φ − b^i φ) + p^0 φ = 0` on `∂Ω × ℝ` (4.16), where `D φ` on `∂Ω × ℝ`
  is the continuous extension of the spatial derivative and `n = −inwardUnitNormal Ω` is the
  outward unit normal;
* `φ > 0` in `Ω̄ × ℝ` and `∫_Ω φ(x, t) dx = 1` for every `t`. -/
def IsDivNormalizedFloquetBundle {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (H : ℝ → ℝ) : Prop :=
  IsC21UpToBoundary Ω Set.univ φ ∧ Continuous H ∧
    (∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), divParabolicOp a b φ X = c X * φ X + H X.2 * φ X) ∧
    (∃ Dφ : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Dφ (closure Ω ×ˢ Set.univ) ∧
      (∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), HasFDerivAt (fun y => φ (y, X.2)) (Dφ X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ (Set.univ : Set ℝ),
        ∑ i, (-inwardUnitNormal Ω X.1) i *
            (∑ j, a X i j * Dφ X (EuclideanSpace.single j 1) - b X i * φ X) +
          p0 X * φ X = 0) ∧
    (∀ X ∈ closure Ω ×ˢ (Set.univ : Set ℝ), 0 < φ X) ∧ ∀ t : ℝ, ∫ x in Ω, φ (x, t) = 1

end ReactionDiffusionLib.LamLou

end
