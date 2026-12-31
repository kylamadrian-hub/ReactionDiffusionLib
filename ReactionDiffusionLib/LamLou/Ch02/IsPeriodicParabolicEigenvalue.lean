/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution

/-!
# Eigenvalues of the periodic-parabolic eigenvalue problem (2.1) (Lam–Lou, §2.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
2.1.1 (p. 33): the periodic-parabolic eigenvalue problem (2.1) `φ_t + L φ = λ φ` in `Ω_T`,
`B φ = 0` on `SΩ_T`, `φ(x, 0) = φ(x, T)` for `x ∈ Ω`, with eigenfunctions in the strong sense
(p. 33) and complex eigenvalues `λ` (item 2: "`inf_{λ ≠ λ_1} Re λ`, where the infimum is taken
over all eigenvalues `λ` of (2.1)").

## Main definitions

* `ReactionDiffusionLib.LamLou.IsPeriodicParabolicEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (2.1),
  Theorem 2.1.1, pp. 33–34.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, (2.1) (p. 33).** `μ ∈ ℂ` is an eigenvalue of `φ_t + L φ = μ φ` in `Ω_T`,
`B φ = 0` on `SΩ_T`, `φ(x, 0) = φ(x, T)`: there is a complex eigenfunction `φ = u + i v ≢ 0`
in the strong sense (`IsPeriodicParabolicStrongSolution`, applied to the real and imaginary
parts). Since `L` and `B` have real coefficients, `φ_t + L φ = μ φ` reads
`u_t + L u = (Re μ) u − (Im μ) v`, `v_t + L v = (Im μ) u + (Re μ) v` (the encoding of
`ReactionDiffusionLib.LamLou.IsObliqueEigenvalue`). `φ ≢ 0` is `φ(X) ≠ 0` at some
`X ∈ Ω_T` (equivalent for continuous `φ`). -/
def IsPeriodicParabolicEigenvalue {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (μ : ℂ) : Prop :=
  ∃ u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∃ X ∈ Ω ×ˢ Set.Ioc 0 T, u X ≠ 0 ∨ v X ≠ 0) ∧
    IsPeriodicParabolicStrongSolution Ω T a b c p p0 u (fun X => μ.re * u X - μ.im * v X) ∧
    IsPeriodicParabolicStrongSolution Ω T a b c p p0 v (fun X => μ.im * u X + μ.re * v X)

end ReactionDiffusionLib.LamLou

end
