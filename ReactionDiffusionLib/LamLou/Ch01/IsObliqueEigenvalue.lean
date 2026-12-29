/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution

/-!
# Eigenvalues of the elliptic eigenvalue problem (1.23) (Lam–Lou, §1.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
1.3.6 (p. 15): the elliptic eigenvalue problem (1.23) `L φ = μ φ` in `Ω`, `B φ = 0` on `∂Ω`,
with eigenfunctions in the strong sense (p. 14) and complex eigenvalues `μ` (item 2, and the
proof on p. 17: "Given any other eigenvalue `μ ∈ ℂ` of (1.23) [...] let `L u = μ u` for some
`u ≢ 0`").

## Main definitions

* `ReactionDiffusionLib.LamLou.IsObliqueEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.3,
  (1.23), pp. 14–17.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

/-- **Lam–Lou, (1.23) (p. 15).** `μ ∈ ℂ` is an eigenvalue of `L φ = μ φ` in `Ω`, `B φ = 0` on
`∂Ω`: there is a complex eigenfunction `φ = u + i v ≢ 0` in the strong sense
(`IsObliqueStrongSolution`, applied to the real and imaginary parts). Since `L` and `B` have real
coefficients, `L φ = μ φ` reads `L u = (Re μ) u − (Im μ) v`, `L v = (Im μ) u + (Re μ) v`
(the encoding of complex eigenvalues of `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_4`). -/
def IsObliqueEigenvalue {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) → ℝ)
    (p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) (μ : ℂ) : Prop :=
  ∃ u v : EuclideanSpace ℝ (Fin N) → ℝ, (∃ x ∈ Ω, u x ≠ 0 ∨ v x ≠ 0) ∧
    IsObliqueStrongSolution Ω a b c p p0 u (fun x => μ.re * u x - μ.im * v x) ∧
    IsObliqueStrongSolution Ω a b c p p0 v (fun x => μ.im * u x + μ.re * v x)

end ReactionDiffusionLib.LamLou

end
