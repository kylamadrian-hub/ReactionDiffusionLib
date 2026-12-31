/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemEigenvalue

/-!
# The principal eigenvalue of the cooperative elliptic system (3.11) (Lam–Lou, Theorem 3.2.5)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
3.2.5 (p. 64): the elliptic eigenvalue problem (3.11) has a principal eigenvalue `λ_1`, meaning:
1. `λ_1` is a real, simple eigenvalue of (3.11);
2. `λ_1 < inf_{λ≠λ_1} Re λ`, over the eigenvalues `λ` of (3.11);
3. an eigenfunction for `λ_1` can be chosen strictly positive in `Ω̄_T`;
4. an eigenvalue `λ` of (3.11) with a nonnegative eigenfunction equals `λ_1`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueSystemPrincipalEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  3.2.5, p. 64; Lemmas 3.2.9–3.2.10, pp. 65–66.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Theorem 3.2.5, items 1–4 (p. 64).** `λ_1 ∈ ℝ` is the principal eigenvalue of
the cooperative elliptic system (3.11) (strong sense per component, as in
`IsObliqueSystemEigenvalue`): there is an eigenfunction `φ_1 = (φ_{1,k})` for `λ_1` with
* (item 3) `φ_{1,k} > 0` in `Ω̄` for every `k` (the printed `Ω̄_T` is read as `Ω̄`: the problem
  is elliptic; cf. Theorem 1.3.6(3));
* (item 1, simple) every real eigenfunction for `λ_1` is a scalar multiple of `φ_1`, and
  `L_k ψ_k = ∑_ℓ c_{kℓ} ψ_ℓ + λ_1 ψ_k + φ_{1,k}`, `B_k ψ_k = 0` has no strong solution `ψ`
  (algebraic simplicity, as in `IsObliquePrincipalEigenvalue`);
* (item 2) `λ_1 < inf Re μ` over the eigenvalues `μ ∈ ℂ`, `μ ≠ λ_1`, read with `inf ∅ = +∞`:
  some `δ > 0` has `λ_1 + δ ≤ Re μ` for all of them (as in `IsObliquePrincipalEigenvalue`);
* (item 4) every real `μ` with a componentwise nonnegative nontrivial eigenfunction equals
  `λ_1`. -/
def IsObliqueSystemPrincipalEigenvalue {N K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (lam1 : ℝ) : Prop :=
  ∃ φ1 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
    (∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ1 k)
      (fun x => ∑ l, C x k l * φ1 l x + lam1 * φ1 k x)) ∧
    (∀ k, ∀ x ∈ closure Ω, 0 < φ1 k x) ∧
    (∀ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
        (fun x => ∑ l, C x k l * φ l x + lam1 * φ k x)) →
        ∃ r : ℝ, ∀ k, ∀ x ∈ closure Ω, φ k x = r * φ1 k x) ∧
    (¬ ∃ ψ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
      ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (ψ k)
        (fun x => ∑ l, C x k l * ψ l x + lam1 * ψ k x + φ1 k x)) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsObliqueSystemEigenvalue Ω a b C p p0 μ → μ ≠ (lam1 : ℂ) →
      lam1 + δ ≤ μ.re) ∧
    ∀ (μ : ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
        (fun x => ∑ l, C x k l * φ l x + μ * φ k x)) →
      (∀ k, ∀ x ∈ closure Ω, 0 ≤ φ k x) → (∃ k, ∃ x ∈ Ω, φ k x ≠ 0) → μ = lam1

end ReactionDiffusionLib.LamLou

end
