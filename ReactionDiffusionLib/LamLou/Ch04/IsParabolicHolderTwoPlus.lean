/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNorm
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.TimeHolderSeminormOn

/-!
# The parabolic Hölder class `C^{2+β,1+β/2}(Ω̄ × J)` (Lam–Lou, Chapter 4)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorems
4.1.2 (p. 76: `C^{2+β,1+β/2}_{loc}(Ω̄ × ℝ)`), 4.1.4 (p. 78: `C^{2+β,1+β/2}(Ω̄ × ℝ)`) and 4.2.2
(p. 81).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicHolderTwoPlus`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Ch. 4,
  pp. 76, 78, 81.
* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, (3.10)–(3.12), pp. 37–38 (case `k = 2`).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open ReactionDiffusionLib.ParabolicEmbedding

/-- **Lam–Lou, Chapter 4 (pp. 76, 78, 81), `u ∈ C^{2+β,1+β/2}(Ω̄ × J)`** (Chen (3.12), `k = 2`):
`u ∈ C^{2,1}(Ω̄ × J)` (`IsC21UpToBoundary`), and with `u_t`, `D u`, `D² u` the derivative fields
(continuous on `Ω̄ × J`, equal to the derivatives in `Ω × J`) the norm
`|u|_0 + |D u|_0 + |D² u|_0 + |u_t|_0 + [D² u]_β + [u_t]_β + [D u]^t_{(1+β)/2}` over `Ω̄ × J` is
finite (Chen's seminorms `supNormOn`, `holderNorm`, `timeHolderSeminormOn`; the operator norm
on `D u`, `D² u` is equivalent to the sum over components). -/
def IsParabolicHolderTwoPlus {N : ℕ} (β : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (J : Set ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsC21UpToBoundary Ω J u ∧
    ∃ (ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
      (D2u : EuclideanSpace ℝ (Fin N) × ℝ →
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ),
      ContinuousOn Du (closure Ω ×ˢ J) ∧
      (∀ X ∈ Ω ×ˢ J, HasDerivAt (fun s => u (X.1, s)) (ut X) X.2 ∧
        fderiv ℝ (fun y => u (y, X.2)) X.1 = Du X ∧
        fderiv ℝ (fderiv ℝ (fun y => u (y, X.2))) X.1 = D2u X) ∧
      supNormOn (closure Ω ×ˢ J) u < ⊤ ∧ supNormOn (closure Ω ×ˢ J) Du < ⊤ ∧
      timeHolderSeminormOn ((1 + β) / 2) (closure Ω) J Du < ⊤ ∧
      holderNorm β (closure Ω ×ˢ J) D2u < ⊤ ∧ holderNorm β (closure Ω ×ˢ J) ut < ⊤

end ReactionDiffusionLib.LamLou

end
