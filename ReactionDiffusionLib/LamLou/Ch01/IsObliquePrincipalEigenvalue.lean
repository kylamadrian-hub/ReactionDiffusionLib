/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEigenvalue

/-!
# The principal eigenvalue of (1.23) (Lam–Lou, Theorem 1.3.6)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
1.3.6 (p. 15): "the elliptic eigenvalue problem (1.23) `L φ = μ φ` in `Ω`, `B φ = 0` on `∂Ω`
has a principal eigenvalue `μ_1`, in the sense that
1. `μ_1 ∈ ℝ` is a simple eigenvalue of (1.23).
2. `μ_1 < inf Re μ`, where the infimum is taken over all eigenvalues `μ` of (1.23) which are
   distinct from `μ_1`.
3. The eigenfunction `φ_1(x)` corresponding to `μ_1` can be chosen such that `φ_1 > 0` in `Ω̄`.
4. If `μ` is an eigenvalue of (2.1) with a nonnegative eigenfunction, then `μ = μ_1`."

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliquePrincipalEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.3.6, p. 15.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Theorem 1.3.6, items 1–4 (p. 15).** `μ_1 ∈ ℝ` is the principal eigenvalue of
(1.23) `L φ = μ φ` in `Ω`, `B φ = 0` on `∂Ω` (eigenfunctions in the strong sense,
`IsObliqueStrongSolution`): there is an eigenfunction `φ_1` for `μ_1` with
* (item 3) `φ_1 > 0` in `Ω̄`;
* (item 1, simple) every real eigenfunction for `μ_1` is a multiple of `φ_1` (geometric
  simplicity), and `L ψ = μ_1 ψ + φ_1`, `B ψ = 0` has no strong solution `ψ` (algebraic
  simplicity, as for `r(T)` in `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_4`);
* (item 2) `μ_1 < inf Re μ` over the eigenvalues `μ ∈ ℂ`, `μ ≠ μ_1`, read with `inf ∅ = +∞`:
  some `δ > 0` has `μ_1 + δ ≤ Re μ` for all of them;
* (item 4) every real `μ` with a nonnegative nontrivial eigenfunction equals `μ_1`. (A complex
  eigenvalue with a nonnegative, hence real, eigenfunction is real.) The book's "(2.1)" in item 4
  is read as (1.23). -/
def IsObliquePrincipalEigenvalue {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (μ1 : ℝ) : Prop :=
  ∃ φ1 : EuclideanSpace ℝ (Fin N) → ℝ,
    IsObliqueStrongSolution Ω a b c p p0 φ1 (fun x => μ1 * φ1 x) ∧
    (∀ x ∈ closure Ω, 0 < φ1 x) ∧
    (∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω a b c p p0 φ (fun x => μ1 * φ x) →
        ∃ k : ℝ, ∀ x ∈ closure Ω, φ x = k * φ1 x) ∧
    (¬ ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω a b c p p0 ψ (fun x => μ1 * ψ x + φ1 x)) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsObliqueEigenvalue Ω a b c p p0 μ → μ ≠ (μ1 : ℂ) →
      μ1 + δ ≤ μ.re) ∧
    ∀ (μ : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ),
      IsObliqueStrongSolution Ω a b c p p0 φ (fun x => μ * φ x) →
      (∀ x ∈ closure Ω, 0 ≤ φ x) → (∃ x ∈ Ω, φ x ≠ 0) → μ = μ1

end ReactionDiffusionLib.LamLou

end
