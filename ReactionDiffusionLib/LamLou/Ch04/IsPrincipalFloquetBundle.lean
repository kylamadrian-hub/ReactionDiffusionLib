/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary

/-!
# Principal Floquet bundles (Lam–Lou, Definition 4.1.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
4.1.1 (p. 76). In the book, a principal Floquet bundle for `(L_t, B_t)` is a positive function
`φ_1(x, t) ∈ C^{2,1}_{loc}(Ω̄ × ℝ)` solving `∂_t φ + L_t φ = 0` in `Ω × ℝ` and `B_t φ = 0` on
`∂Ω × ℝ`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsPrincipalFloquetBundle`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  4.1.1, p. 76; (4.1)–(4.2), p. 75.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Definition 4.1.1** (p. 76). In the book, a principal Floquet bundle for
`(L_t, B_t)` is a "positive" function `φ_1(x, t) ∈ C^{2,1}_{loc}(Ω̄ × ℝ)` solving
`∂_t φ + L_t φ = 0` in `Ω × ℝ` and `B_t φ = 0` on `∂Ω × ℝ`.

Encoding.
* `C^{2,1}_{loc}(Ω̄ × ℝ)`: `IsC21UpToBoundary Ω univ φ` (continuity of `φ, φ_t, Dφ, D²φ` up to
  `∂Ω × ℝ` is local).
* "positive": `φ > 0` in `Ω × ℝ`.
* `∂_t φ + L_t φ = φ_t − a^{ij} D_{ij} φ − b^j D_j φ − c φ = 0` at every point of `Ω × ℝ`
  (`parabolicOp`, (4.1) = (1.1)).
* `B_t φ = p^i D_i φ + p^0 φ = 0` on `∂Ω × ℝ`: `B_t φ ≤ 0` and `≥ 0` in the classical sense
  (the Definition 1.1.1(2) encodings with `I = J = ℝ`, `g = 0`). -/
def IsPrincipalFloquetBundle {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsC21UpToBoundary Ω Set.univ φ ∧ (∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), 0 < φ X) ∧
    (∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), parabolicOp a b c φ X = 0) ∧
    IsParabolicClassicalBoundarySubsolution Ω Set.univ Set.univ p p0 (fun _ => 0) φ ∧
    IsParabolicClassicalBoundarySupersolution Ω Set.univ Set.univ p p0 (fun _ => 0) φ

end ReactionDiffusionLib.LamLou

end
