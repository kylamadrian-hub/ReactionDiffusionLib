/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import ReactionDiffusionLib.Proof.LamLou_3_2_6

/-!
# Perron–Frobenius for matrices with nonnegative off-diagonal entries (Lam–Lou, Thm 3.2.6)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem 3.2.6 (Perron–Frobenius), p. 65. In the book: a matrix `C = (cᵢⱼ) ∈ ℝᴺ × ℝᴺ` with
`cᵢⱼ ≥ 0` for all `i ≠ j` has a Perron–Frobenius eigenvalue `Λ₁(C) ∈ ℝ`, i.e. one with
`Λ₁(C) ≥ Re λ` for every other eigenvalue `λ` of `C`. If `C` is moreover irreducible
(`(αI + C)ᵐ` is componentwise positive for some `m ≥ 1` and `α > 0`), then
1. `Λ₁(C)` is a simple eigenvalue;
2. `Λ₁(C) > Re λ` for every other eigenvalue `λ` of `C`;
3. an eigenvector for `Λ₁(C)` can be taken componentwise positive;
4. every eigenvalue `λ` with a nonnegative eigenvector equals `Λ₁(C)`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_6`
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped Matrix

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.2.6** (Perron–Frobenius; p. 65). In the book: a matrix
`C = (cᵢⱼ) ∈ ℝᴺ × ℝᴺ` with `cᵢⱼ ≥ 0` for all `i ≠ j` has a Perron–Frobenius eigenvalue
`Λ₁(C) ∈ ℝ`, i.e. one with `Λ₁(C) ≥ Re λ` for every other eigenvalue `λ` of `C`. If `C` is
moreover irreducible (`(αI + C)ᵐ` is componentwise positive for some `m ≥ 1` and `α > 0`), then
1. `Λ₁(C)` is a simple eigenvalue;
2. `Λ₁(C) > Re λ` for every other eigenvalue `λ` of `C`;
3. an eigenvector for `Λ₁(C)` can be taken componentwise positive;
4. every eigenvalue `λ` with a nonnegative eigenvector equals `Λ₁(C)`.

Encoding.
* `C : Matrix (Fin N) (Fin N) ℝ` with `N ≥ 1` (for `N = 0` the matrix has no eigenvalue).
* `Λ₁(C)` is the real number `Λ` of the existential: a real eigenvalue (real eigenvector)
  with `Re λ ≤ Λ` for every complex eigenvalue `λ`; this property determines it uniquely, and
  the irreducible part speaks about the same `Λ`.
* Eigenvalues `λ ∈ ℂ` of `C`: `C v = λ v` for some nonzero `v ∈ ℂᴺ` (`C` mapped into `ℂ`).
* "Simple" is algebraic simplicity: `Λ` is a root of multiplicity one of the characteristic
  polynomial `det(X I − C)`.
* 4: the eigenvalue of a nonzero, nonnegative real eigenvector is real, so `λ` ranges over `ℝ`.
-/
theorem lamlou_thm_3_2_6 {N : ℕ} (hN : 1 ≤ N) (C : Matrix (Fin N) (Fin N) ℝ)
    (hC : ∀ i j, i ≠ j → 0 ≤ C i j) :
    ∃ Λ : ℝ, (∃ v : Fin N → ℝ, v ≠ 0 ∧ C *ᵥ v = Λ • v) ∧
      (∀ μ : ℂ, (∃ v : Fin N → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) → μ.re ≤ Λ) ∧
      ((∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
          ∀ i j, 0 < ((α • (1 : Matrix (Fin N) (Fin N) ℝ) + C) ^ m) i j) →
        Polynomial.rootMultiplicity Λ C.charpoly = 1 ∧
        (∀ μ : ℂ, (∃ v : Fin N → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) →
          μ ≠ (Λ : ℂ) → μ.re < Λ) ∧
        (∃ v : Fin N → ℝ, (∀ i, 0 < v i) ∧ C *ᵥ v = Λ • v) ∧
        (∀ lam : ℝ, ∀ v : Fin N → ℝ, v ≠ 0 → (∀ i, 0 ≤ v i) → C *ᵥ v = lam • v →
          lam = Λ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_2_6 hN C hC
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
