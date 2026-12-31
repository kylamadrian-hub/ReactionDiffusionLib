/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNormOnePlus

/-!
# The parabolic Hölder class `C^{1+β,(1+β)/2}(Ω̄ × J)` (Lam–Lou, Chapter 4)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 4.1.2
(p. 76): "`p^i ∈ C^{1+β,(1+β)/2}(∂Ω × ℝ)`"; §4.2 (p. 80): "`a^{ij}, b^i ∈
C^{1+β,(1+β)/2}(Ω̄ × ℝ)`", and the space `X̂` of (4.20) (p. 81).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicHolderOnePlus`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Ch. 4,
  pp. 76, 80–81.
* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, (3.11)–(3.12), p. 38 (the norm `|f|_{1+α;Q}`, defined as
  `ReactionDiffusionLib.ParabolicEmbedding.holderNormOnePlus`).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open ReactionDiffusionLib.ParabolicEmbedding

/-- **Lam–Lou, Chapter 4 (pp. 76, 80–81), `f ∈ C^{1+β,(1+β)/2}(Ω̄ × J)`**: `f` is continuous on
`Ω̄ × J`, has a spatial derivative `D f` in `Ω × J` which extends continuously to `Ω̄ × J`, and
the parabolic norm of Chen (3.11)–(3.12), `|f|_{0} + Σ_i |D_i f|_{0} + Σ_i [D_i f]_{β} +
[f]^t_{(1+β)/2}` over `Ω̄ × J` (`holderNormOnePlus`, with `D_i f = D f (e_i)`), is finite. -/
def IsParabolicHolderOnePlus {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (J : Set ℝ)
    (f : EuclideanSpace ℝ (Fin N) × ℝ → F) : Prop :=
  ContinuousOn f (closure Ω ×ˢ J) ∧
    ∃ Df : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] F,
      ContinuousOn Df (closure Ω ×ˢ J) ∧
      (∀ X ∈ Ω ×ˢ J, HasFDerivAt (fun y => f (y, X.2)) (Df X) X.1) ∧
      holderNormOnePlus β (closure Ω) J J f
        (fun (i : Fin N) X => Df X (EuclideanSpace.single i 1)) < ⊤

end ReactionDiffusionLib.LamLou

end
