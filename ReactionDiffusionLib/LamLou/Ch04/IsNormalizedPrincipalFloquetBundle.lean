/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary

/-!
# Normalized principal Floquet bundles, non-divergence form (Lam–Lou, Definition 4.1.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
4.1.3 (p. 78): a pair `(ψ_1(x, t), H_1(t)) ∈ C^{2,1}(Ω̄ × ℝ) × C(ℝ)` is called the normalized
principal Floquet bundle corresponding to `(L_t, B_t)` when it satisfies (4.8) in the classical
sense: `∂_t ψ + L_t ψ = H(t) ψ` for `x ∈ Ω, t ∈ ℝ`, `B_t ψ(x, t) = 0` for `x ∈ ∂Ω, t ∈ ℝ`,
`∫_Ω ψ(x, t) dx = 1` for `t ∈ ℝ`, `ψ(x, t) > 0` for `x ∈ Ω, t ∈ ℝ`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsNormalizedPrincipalFloquetBundle`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  4.1.3, (4.8), p. 78.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory

/-- **Lam–Lou, Definition 4.1.3** (p. 78). A pair `(ψ_1(x, t), H_1(t)) ∈
C^{2,1}(Ω̄ × ℝ) × C(ℝ)` satisfying (4.8) in the classical sense is called "the" normalized
principal Floquet bundle corresponding to `(L_t, B_t)`.

Encoding.
* `ψ ∈ C^{2,1}(Ω̄ × ℝ)` (`IsC21UpToBoundary Ω univ ψ`), `H` continuous on `ℝ`;
* `∂_t ψ + L_t ψ = H(t) ψ` at every point of `Ω × ℝ` (`parabolicOp`);
* `B_t ψ = 0` on `∂Ω × ℝ` (the Definition 1.1.1(2) encodings, `I = J = ℝ`, `g = 0`);
* `∫_Ω ψ(x, t) dx = 1` for every `t` (Lebesgue measure on `Ω`; `ψ(·, t)` is continuous on the
  compact set `Ω̄`, so the integral is a genuine one);
* `ψ > 0` in `Ω × ℝ`.
"The" (uniqueness) is the content of Theorem 4.1.4, not of the definition. -/
def IsNormalizedPrincipalFloquetBundle {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (H : ℝ → ℝ) : Prop :=
  IsC21UpToBoundary Ω Set.univ ψ ∧ Continuous H ∧
    (∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), parabolicOp a b c ψ X = H X.2 * ψ X) ∧
    IsParabolicClassicalBoundarySubsolution Ω Set.univ Set.univ p p0 (fun _ => 0) ψ ∧
    IsParabolicClassicalBoundarySupersolution Ω Set.univ Set.univ p p0 (fun _ => 0) ψ ∧
    (∀ t : ℝ, ∫ x in Ω, ψ (x, t) = 1) ∧ ∀ X ∈ Ω ×ˢ (Set.univ : Set ℝ), 0 < ψ X

end ReactionDiffusionLib.LamLou

end
