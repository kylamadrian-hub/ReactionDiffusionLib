/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicEigenvalue

/-!
# The principal eigenvalue of (2.1) (Lam–Lou, Theorem 2.1.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
2.1.1 (pp. 33–34): the periodic-parabolic eigenvalue problem (2.1) has a principal eigenvalue
`λ_1`, meaning:
1. `λ_1` is a real, simple eigenvalue of (2.1);
2. `λ_1 < inf_{λ≠λ_1} Re λ`, the infimum over the eigenvalues `λ ≠ λ_1` of (2.1);
3. an eigenfunction for `λ_1` can be chosen strictly positive in `Ω̄_T`;
4. an eigenvalue `λ` of (2.1) with a nonnegative eigenfunction equals `λ_1`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsPeriodicParabolicPrincipalEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  2.1.1, pp. 33–34.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Theorem 2.1.1, items 1–4 (pp. 33–34).** `λ_1 ∈ ℝ` is the principal eigenvalue
of (2.1) `φ_t + L φ = λ φ` in `Ω_T`, `B φ = 0` on `SΩ_T`, `φ(x, 0) = φ(x, T)` (eigenfunctions
in the strong sense, `IsPeriodicParabolicStrongSolution`): there is an eigenfunction `φ_1` for
`λ_1` with
* (item 3) `φ_1 > 0` in `Ω̄_T`;
* (item 1, simple) every real eigenfunction for `λ_1` is a multiple of `φ_1` (geometric
  simplicity), and `ψ_t + L ψ = λ_1 ψ + φ_1`, `B ψ = 0`, `ψ(x, 0) = ψ(x, T)` has no strong
  solution `ψ` (algebraic simplicity, as in `IsObliquePrincipalEigenvalue`);
* (item 2, uniform gap) some `δ > 0` has `λ_1 + δ ≤ Re μ` for every eigenvalue `μ ∈ ℂ` of (2.1)
  outside `λ_1 + (2π i / T) ℤ`. The eigenvalues `λ_1 + 2π i n / T`, `n ∈ ℤ`, have real part
  `λ_1` (eigenfunctions `e^{2π i n t / T} φ_1`); they are the `μ` with `e^{−μT} = e^{−λ_1 T}`,
  i.e. the eigenvalues of (2.1) that correspond to the principal eigenvalue of `Φ_T` (p. 34);
* (item 4) every real `μ` with a nonnegative nontrivial eigenfunction equals `λ_1` (a complex
  eigenvalue with a nonnegative, hence real, eigenfunction is real). -/
def IsPeriodicParabolicPrincipalEigenvalue {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (T : ℝ) (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (lam1 : ℝ) : Prop :=
  ∃ φ1 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
    IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ1 (fun X => lam1 * φ1 X) ∧
    (∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, 0 < φ1 X) ∧
    (∀ φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ (fun X => lam1 * φ X) →
        ∃ k : ℝ, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ X = k * φ1 X) ∧
    (¬ ∃ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      IsPeriodicParabolicStrongSolution Ω T a b c p p0 ψ (fun X => lam1 * ψ X + φ1 X)) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsPeriodicParabolicEigenvalue Ω T a b c p p0 μ →
      (∀ n : ℤ, μ ≠ ⟨lam1, 2 * Real.pi * n / T⟩) → lam1 + δ ≤ μ.re) ∧
    ∀ (μ : ℝ) (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ (fun X => μ * φ X) →
      (∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, 0 ≤ φ X) → (∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ X ≠ 0) →
        μ = lam1

end ReactionDiffusionLib.LamLou

end
