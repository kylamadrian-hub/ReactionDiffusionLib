/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The Perron–Frobenius eigenvalue `Λ₁(C)` (Lam–Lou, Theorem 3.2.6)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.2.6
(p. 65): every `C = (cᵢⱼ) ∈ ℝᴺ × ℝᴺ` with `cᵢⱼ ≥ 0` for `i ≠ j` has a Perron–Frobenius
eigenvalue `Λ₁(C) ∈ ℝ`, i.e. `Λ₁(C) ≥ Re λ` for every other eigenvalue `λ` of `C`. The number
`Λ₁(C)` is used in Remark 3.2.7 (p. 65), Theorem 3.2.8 (p. 65) and Corollary 3.2.11 (p. 68).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsPerronFrobeniusEigenvalue`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  3.2.6, Remark 3.2.7, Theorem 3.2.8, p. 65; Corollary 3.2.11, p. 68.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open scoped Matrix

/-- **Lam–Lou, Theorem 3.2.6 (p. 65), the Perron–Frobenius eigenvalue.** In the book, `C` has a
Perron–Frobenius eigenvalue `Λ₁(C) ∈ ℝ`, i.e. `Λ₁(C) ≥ Re λ` for every other eigenvalue `λ` of
`C`. Here: `Λ` is a real eigenvalue of `C` (with a nonzero real eigenvector) and `Re μ ≤ Λ` for
every complex eigenvalue `μ` of `C` (`C v = μ v`, `v ∈ ℂⁿ \ {0}`, `C` mapped into `ℂ`). The body
is verbatim the first two conjuncts of the conclusion of `lamlou_thm_3_2_6`, which
gives existence for `n ≥ 1` and `cᵢⱼ ≥ 0` (`i ≠ j`); the property determines `Λ` uniquely. -/
def IsPerronFrobeniusEigenvalue {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (Λ : ℝ) : Prop :=
  (∃ v : Fin n → ℝ, v ≠ 0 ∧ C *ᵥ v = Λ • v) ∧
    ∀ μ : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) → μ.re ≤ Λ

end ReactionDiffusionLib.LamLou

end
