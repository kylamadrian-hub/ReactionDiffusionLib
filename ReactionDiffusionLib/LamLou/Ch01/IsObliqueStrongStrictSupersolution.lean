/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp

/-!
# Strict strong supersolutions of `L w > μ w` in `Ω`, `B w ≥ 0` on `∂Ω` (Lam–Lou, §1.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.3.11
(p. 19): when no strict positive supersolution exists, the principal eigenvalue `μ_1` of (1.23)
satisfies `μ_1 ≤ 0`, since otherwise its eigenfunction `φ_1 > 0` would be one. In this remark
"supersolution" is read in either sense: in the generalized sense
(`IsObliqueGenStrictSupersolution`) or as a strong solution. This is the strong sense, in the
class of `IsObliqueStrongSolution` (p. 14: "we will choose to work with eigenfunctions in the
strong sense"); strictness in `Ω` only, as for
`IsObliqueGenStrictSupersolution` (Remark 1.1.2(1)).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueStrongStrictSupersolution`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.3,
  pp. 14–16; Remark 1.1.2(1), p. 5; Remark 1.3.11, p. 19.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., §7.5 (p. 153), Ch. 9 (p. 219).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal

/-- **Lam–Lou, Remark 1.3.11 (p. 19), strong sense.** `w` is a strict strong supersolution of
`L w > μ w` in `Ω`, `B w ≥ 0` on `∂Ω`, with `L w = −a_{ij} D_{ij} w − b_i D_i w − c w` and
`B w = p_i D_i w + p_0 w`:
* `w ∈ ∩_{1<q<∞} W^{2,q}(Ω)` with weak derivatives `Dw`, `D2w` (`HasW2pWeakDerivs`, the same
  witnesses for every `q`);
* `w` and `Dw` are the continuous representatives on `Ω̄`;
* `L w > μ w` almost everywhere in `Ω` (`L w = −strongOp a b c w Dw D2w`);
* `B w ≥ 0` at every point of `∂Ω`.
This is `IsObliqueStrongSolution` with the equation replaced by a strict inequality in `Ω` and the
boundary condition by `B w ≥ 0`. -/
def IsObliqueStrongStrictSupersolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn w (closure Ω) ∧
    ∃ (Dw : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2w : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q w Dw D2w) ∧
      (∀ i, ContinuousOn (Dw i) (closure Ω)) ∧
      (∀ᵐ x ∂(volume.restrict Ω), μ * w x < -strongOp a b c w Dw D2w x) ∧
      ∀ x ∈ frontier Ω, 0 ≤ ∑ i, p x i * Dw i x + p0 x * w x

end ReactionDiffusionLib.LamLou

end
