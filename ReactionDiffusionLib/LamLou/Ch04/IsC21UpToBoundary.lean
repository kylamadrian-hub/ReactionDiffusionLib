/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsC21On

/-!
# The class `C^{2,1}(Ω̄ × J)` (Lam–Lou, Chapter 4)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Chapter 4:
Definition 4.1.1 (p. 76) uses `C^{2,1}_{loc}(Ω̄ × ℝ)`, Definitions 4.1.3 (p. 78) and 4.2.1 (p. 81)
use `C^{2,1}(Ω̄ × ℝ)`, and the classical solutions of (4.23) (p. 82) live on `Ω̄ × [t_0, ∞)`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsC21UpToBoundary`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Ch. 4,
  pp. 76, 78, 81–82; Definition 1.1.1 (pp. 4–5) for `C^{2,1}`.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Chapter 4 (pp. 76, 78, 81), the class `C^{2,1}(Ω̄ × J)`** for an open set
`J ⊆ ℝ` of times: `u` is of class `C^{2,1}` in the open set `Ω × J` (`IsC21On`, Definition
1.1.1), and `u`, `u_t`, `D u`, `D² u` extend continuously to `Ω̄ × J`. Encoding: `u` itself is
continuous on `Ω̄ × J`, and there are fields `u_t`, `D u`, `D² u`, continuous on `Ω̄ × J`, equal in
`Ω × J` to the time derivative, the spatial derivative and the spatial second derivative of `u`.
Continuity is a local property, so the same definition encodes `C^{2,1}_{loc}(Ω̄ × ℝ)` (`J = ℝ`). -/
def IsC21UpToBoundary {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (J : Set ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsC21On (Ω ×ˢ J) u ∧ ContinuousOn u (closure Ω ×ˢ J) ∧
    ∃ (ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
      (D2u : EuclideanSpace ℝ (Fin N) × ℝ →
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ),
      ContinuousOn ut (closure Ω ×ˢ J) ∧ ContinuousOn Du (closure Ω ×ˢ J) ∧
      ContinuousOn D2u (closure Ω ×ˢ J) ∧
      ∀ X ∈ Ω ×ˢ J, HasDerivAt (fun s => u (X.1, s)) (ut X) X.2 ∧
        fderiv ℝ (fun y => u (y, X.2)) X.1 = Du X ∧
        fderiv ℝ (fderiv ℝ (fun y => u (y, X.2))) X.1 = D2u X

end ReactionDiffusionLib.LamLou

end
