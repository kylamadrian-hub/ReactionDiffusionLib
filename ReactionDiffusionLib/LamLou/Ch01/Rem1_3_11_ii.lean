/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenStrictSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongStrictSupersolution
import ReactionDiffusionLib.Proof.LamLou_1_3_11_ii

/-!
# The sign of `μ_1` and the maximum principle (Lam–Lou, Remark 1.3.11 (ii))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.3.11
(p. 19), second and third sentences. In the book: if no strict positive supersolution exists,
then the principal eigenvalue `μ_1` of (1.23) satisfies `μ_1 ≤ 0`, since otherwise its
eigenfunction `φ_1 > 0` would be one; and then the maximum principle fails, because
`L φ_1 ≤ 0` in `Ω` and `B φ_1 = 0` while `φ_1 > 0` in `Ω̄`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_11_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.3.11,
  p. 19.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.3.11, second and third sentences** (p. 19). In the book: if no strict
positive supersolution exists, then the principal eigenvalue `μ_1` of (1.23) satisfies
`μ_1 ≤ 0`, since otherwise its eigenfunction `φ_1 > 0` would be one; and then the maximum
principle fails, because `L φ_1 ≤ 0` in `Ω` and `B φ_1 = 0` while `φ_1 > 0` in `Ω̄`.

Encoding ("supersolution" read in either sense: in the generalized sense or as a strong
solution).
* Setting: `IsObliqueEllipticSetting` only; "`μ_1` is the principal eigenvalue of (1.23)":
  `IsObliquePrincipalEigenvalue … μ_1`.
* "Strict positive supersolution", either sense: (generalized) `w ∈ C(Ω̄)`, `w > 0` in `Ω̄`,
  `L w > 0` in `Ω`, `B w ≥ 0` on `∂Ω` (`IsObliqueGenStrictSupersolution`, `D = Ω`, `μ = 0`, as in
  `lamlou_rem_1_3_11_i`); or (strong) `w > 0` in `Ω`, `w` in the strong class, `L w > 0` a.e. in
  `Ω`, `B w ≥ 0` on `∂Ω` (`IsObliqueStrongStrictSupersolution`, `μ = 0`).
* Third sentence: if `μ_1 ≤ 0`, an eigenfunction `φ_1` for `μ_1` (a strong solution with
  `B φ_1 = 0` on `∂Ω`) is `> 0` in `Ω̄` and `L φ_1 = μ_1 φ_1 ≤ 0` in `Ω`: a strong subsolution
  violating the maximum principle. -/
theorem lamlou_rem_1_3_11_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1) :
    ((¬ ∃ w : EuclideanSpace ℝ (Fin N) → ℝ,
        (ContinuousOn w (closure Ω) ∧ (∀ x ∈ closure Ω, 0 < w x) ∧
          IsObliqueGenStrictSupersolution Ω Ω a b c p p0 0 w) ∨
        ((∀ x ∈ Ω, 0 < w x) ∧ IsObliqueStrongStrictSupersolution Ω a b c p p0 0 w)) →
      μ1 ≤ 0) ∧
    (μ1 ≤ 0 → ∃ φ1 : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω a b c p p0 φ1 (fun x => μ1 * φ1 x) ∧
        (∀ x ∈ closure Ω, 0 < φ1 x) ∧ ∀ x ∈ Ω, μ1 * φ1 x ≤ 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_3_11_ii hset hμ1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
