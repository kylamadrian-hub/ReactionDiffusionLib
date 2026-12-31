/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_1_3_8

/-!
# The weighted eigenvalue problem (1.24) has a principal eigenvalue (Lam–Lou, Remark 1.3.8)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.3.8
(p. 16): the conclusion of Theorem 1.3.6 also holds for the weighted eigenvalue problem (1.24),
`L φ = μ β φ` in `Ω`, `B φ = 0` on `∂Ω`, with `β ∈ C(Ω̄)` strictly positive on `Ω̄` (see
Problem 1.4.3). Problem 1.4.3 (p. 29) asks to show, for `a^{ij}, b^i, c, p^i, p^0, β`
independent of time and `inf_Ω β > 0`, that (1.24) has a principal eigenvalue `μ_1` in the
sense that the conclusions of Theorem 1.3.6 hold.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_8`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.3.8
  and (1.24), p. 16; Problem 1.4.3, p. 29.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.3.8** (p. 16). In the book: "the same conclusion" (that of Theorem
1.3.6) holds for the weighted eigenvalue problem (1.24), `L φ = μ β φ` in `Ω`, `B φ = 0` on
`∂Ω`, where `β ∈ C(Ω̄)` is strictly positive on `Ω̄`.

Encoding.
* "The same conclusion" is that of Theorem 1.3.6 (`lamlou_thm_1_3_6`), under its hypotheses: the
  standing setting `IsObliqueEllipticSetting` and, as in `lamlou_thm_1_3_6`, `p` and `p_0`
  Lipschitz on `∂Ω`.
* `β ∈ C(Ω̄)`, `β > 0` on `Ω̄`.
* Since `β > 0`, `L φ = μ β φ` holds at a point exactly when `β⁻¹ L φ = μ φ` holds there, and
  `β⁻¹ L` is the operator of the same form with coefficients `β⁻¹ a`, `β⁻¹ b`, `β⁻¹ c`
  (`strongOp` is linear in `(a, b, c)` pointwise). So the principal eigenvalue of (1.24) is
  `IsObliquePrincipalEigenvalue` for the coefficients `(β⁻¹ a, β⁻¹ b, β⁻¹ c)`, items 1–4 included
  (complex eigenvalues, simplicity, positivity of `φ_1` on `Ω̄`, uniqueness of nonnegative
  eigenfunctions). -/
theorem lamlou_rem_1_3_8 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω))
    {β : EuclideanSpace ℝ (Fin N) → ℝ} (hβ_cont : ContinuousOn β (closure Ω))
    (hβ_pos : ∀ x ∈ closure Ω, 0 < β x) :
    ∃ μ1 : ℝ, IsObliquePrincipalEigenvalue Ω (fun x => (β x)⁻¹ • a x) (fun x => (β x)⁻¹ • b x)
      (fun x => (β x)⁻¹ * c x) p p0 μ1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_3_8 hset hp hp0 hβ_cont hβ_pos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
