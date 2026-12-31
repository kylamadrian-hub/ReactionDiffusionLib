/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
import ReactionDiffusionLib.Proof.LamLou_1_3_5

/-!
# The touching lemma for strong supersolutions (Lam–Lou, Lemma 1.3.5, p. 15)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.3.5:
let `a^{ij}, b^i, c, p^i, p^0` be time-independent and `p > N`. If `w ∈ W^{2,p}(Ω)` is a
nonnegative strong solution of `L w ≥ 0` in `Ω`, `B w ≥ 0` on `∂Ω`, and `inf_Ω w = 0`, then
`w ≡ 0` in `Ω̄`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_5`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.3.5,
  p. 15.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 1.3.5** (p. 15). In the book: let `a^{ij}, b^i, c, p^i, p^0` be
time-independent and `p > N`. If `w ∈ W^{2,p}(Ω)` is a nonnegative strong solution of
`L w ≥ 0` in `Ω`, `B w ≥ 0` on `∂Ω`, and `inf_Ω w = 0`, then `w ≡ 0` in `Ω̄`.

Encoding.
* The standing setting of Chapter 1 (§1.1) is `IsObliqueEllipticSetting`.
* `w ∈ W^{2,p}(Ω)` with weak derivatives `Dw`, `D2w` (`HasW2pWeakDerivs`); `w` and `Dw` are the
  continuous representatives on `Ω̄` ("by Sobolev imbedding, `w` satisfies `B w ≥ 0` in the
  classical sense on `∂Ω`", p. 15). The book's exponent `p > N` is `q ∈ (N, ∞]` (the
  letter `p` is the boundary vector field).
* `L w ≥ 0` almost everywhere in `Ω`, with `L w = −strongOp a b c w Dw D2w`; `B w ≥ 0` at every
  point of `∂Ω`.
* `inf_Ω w = sInf (w '' Ω)`: no junk value, since `Ω ≠ ∅` and `w ≥ 0` on `Ω`. -/
theorem lamlou_lem_1_3_5 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {q : ℝ≥0∞} (hq : (N : ℝ≥0∞) < q) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {Dw : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2w : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : HasW2pWeakDerivs Ω q w Dw D2w) (hw_cont : ContinuousOn w (closure Ω))
    (hDw_cont : ∀ i, ContinuousOn (Dw i) (closure Ω)) (hw_nonneg : ∀ x ∈ Ω, 0 ≤ w x)
    (hLw : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp a b c w Dw D2w x)
    (hBw : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, p x i * Dw i x + p0 x * w x)
    (hinf : sInf (w '' Ω) = 0) :
    ∀ x ∈ closure Ω, w x = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_1_3_5
      hset hq hw hw_cont hDw_cont hw_nonneg hLw hBw hinf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
