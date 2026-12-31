/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemEigenvalue

/-!
# The principal eigenvalue of (3.11) in the sense of Theorem 3.2.4 (Lam–Lou, §3.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
3.2.4 (p. 63): the book asserts that the elliptic eigenvalue problem (3.11) has a principal
eigenvalue `λ_1`, meaning that among all eigenvalues of (3.11) `λ_1` has the smallest real part
and that its eigenfunction `(φ_k)` may be taken componentwise nonnegative. Theorem 3.2.8 (p. 65) and
Corollary 3.2.11 (p. 68) speak of "the principal eigenvalue" of (3.13) and (3.17), special cases of
(3.11), assuming only `c_{kℓ} ≥ 0` for `k ≠ ℓ`, i.e. in this sense.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueSystemWeakPrincipalEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  3.2.4, p. 63; Theorem 3.2.8, p. 65; Corollary 3.2.11, p. 68.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Theorem 3.2.4 (p. 63), principal eigenvalue of (3.11).** Among all eigenvalues of
(3.11), `λ_1` has the smallest real part, and its eigenfunction `(φ_k)` may be taken
componentwise nonnegative: `λ_1 ∈ ℝ` has a real eigenfunction `φ ≢ 0` (strong sense per
component, operator `L_k` with no zero-order term, as in `IsObliqueSystemEigenvalue`) with
`φ_k ≥ 0` on `Ω̄` for every `k`, and `λ_1 ≤ Re μ` for every eigenvalue `μ ∈ ℂ` of (3.11). The
property determines `λ_1` uniquely (two such numbers are eigenvalues and bound each other). The
body is verbatim the conclusion of the theorem `lamlou_thm_3_2_4` after `∃ lam1 : ℝ,`. -/
def IsObliqueSystemWeakPrincipalEigenvalue {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (lam1 : ℝ) : Prop :=
  (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
    (∃ k, ∃ x ∈ Ω, φ k x ≠ 0) ∧ (∀ k, ∀ x ∈ closure Ω, 0 ≤ φ k x) ∧
    ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
      (fun x => ∑ l, C x k l * φ l x + lam1 * φ k x)) ∧
  ∀ μ : ℂ, IsObliqueSystemEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re

end ReactionDiffusionLib.LamLou

end
