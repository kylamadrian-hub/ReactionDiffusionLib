/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue

/-!
# The principal eigenvalue of the cooperative system (3.9) (Lam–Lou, Theorem 3.2.2)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
3.2.2 (p. 63): under its hypotheses, problem (3.9) has a principal eigenvalue `λ_1`,
meaning:
1. `λ_1 ∈ ℝ` is a simple eigenvalue of (3.9);
2. `λ_1 < inf_{λ≠λ_1} Re λ`;
3. an eigenfunction for `λ_1` can be chosen with every component strictly positive in `Ω̄_T`;
4. an eigenvalue `λ` of (3.9) having a componentwise nonnegative eigenfunction equals `λ_1`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsPeriodicParabolicSystemPrincipalEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  3.2.2 and Remark 3.2.3, p. 63.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Theorem 3.2.2, items 1–4 (p. 63).** `λ_1 ∈ ℝ` is the principal eigenvalue of
the cooperative system (3.9) (strong sense of §2.1 per component, as in
`IsPeriodicParabolicSystemEigenvalue`): there is an eigenfunction `φ_1 = (φ_{1,k})` for `λ_1`
with
* (item 3) `φ_{1,k} > 0` in `Ω̄_T` for every `k`;
* (item 1, simple) every real eigenfunction for `λ_1` is a scalar multiple of `φ_1`, and
  `(ψ_k)_t + L_k ψ_k = ∑_ℓ c_{kℓ} ψ_ℓ + λ_1 ψ_k + φ_{1,k}`, `B_k ψ_k = 0`,
  `ψ_k(x, 0) = ψ_k(x, T)` has no strong solution `ψ` (algebraic simplicity);
* (item 2, uniform gap) some `δ > 0` has `λ_1 + δ ≤ Re μ` for every eigenvalue `μ ∈ ℂ` of (3.9)
  outside `λ_1 + (2π i / T) ℤ` (the eigenvalues `λ_1 + 2π i n / T` have real part `λ_1`, with
  eigenfunctions `e^{2π i n t / T} φ_1`, as for `IsPeriodicParabolicPrincipalEigenvalue`);
* (item 4) every real `μ` with a componentwise nonnegative nontrivial eigenfunction equals
  `λ_1`. -/
def IsPeriodicParabolicSystemPrincipalEigenvalue {N K : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (lam1 : ℝ) : Prop :=
  ∃ φ1 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
    (∀ k, IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ1 k)
      (fun X => ∑ l, C X k l * φ1 l X + lam1 * φ1 k X)) ∧
    (∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, 0 < φ1 k X) ∧
    (∀ φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      (∀ k, IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
        (fun X => ∑ l, C X k l * φ l X + lam1 * φ k X)) →
        ∃ r : ℝ, ∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ k X = r * φ1 k X) ∧
    (¬ ∃ ψ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ∀ k, IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k) (ψ k)
        (fun X => ∑ l, C X k l * ψ l X + lam1 * ψ k X + φ1 k X)) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ →
      (∀ n : ℤ, μ ≠ ⟨lam1, 2 * Real.pi * n / T⟩) → lam1 + δ ≤ μ.re) ∧
    ∀ (μ : ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      (∀ k, IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
        (fun X => ∑ l, C X k l * φ l X + μ * φ k X)) →
      (∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, 0 ≤ φ k X) →
      (∃ k, ∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ k X ≠ 0) → μ = lam1

end ReactionDiffusionLib.LamLou

end
