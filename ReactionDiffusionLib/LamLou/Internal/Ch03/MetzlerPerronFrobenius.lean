/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.LinearAlgebra.Matrix.MetzlerPerron
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron–Frobenius for matrices with nonnegative off-diagonal entries

For a real square matrix `C` with `cᵢⱼ ≥ 0` for `i ≠ j` (a Metzler matrix) on a nonempty index
type, the spectral bound `s(C) = max {Re λ : λ ∈ σ(C)}` is a real eigenvalue with a nonzero
nonnegative eigenvector (PaperLib, `Matrix.IsMetzler.exists_mulVec_eq_smul_spectralBound`).
If moreover `(αI + C)ᵐ` is entrywise positive for some `m ≥ 1` and `α`, then `C` is an
irreducible Metzler matrix in the sense of PaperLib, `s(C)` equals PaperLib's Frobenius
eigenvalue, and it is algebraically simple, strictly dominant, has a positive eigenvector and is
the only eigenvalue with a nonzero nonnegative eigenvector.

This file collects these facts in the form of Lam–Lou, Theorem 3.2.6: eigenvalues are written
with explicit eigenvectors of `C` mapped into `ℂ`.

## Main results

* `ReactionDiffusionLib.LamLou.isIrreducibleMetzler_of_pow_pos`
* `ReactionDiffusionLib.LamLou.metzler_perronFrobenius`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 3.2.6.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM 1994,
  Chapter 2 and Section 6.2.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Matrix
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex number is an eigenvalue of a real matrix `C` (with an eigenvector in `ℂⁿ`) exactly
when it lies in the complex spectrum of `C`. -/
theorem mem_spectrum_map_ofReal_iff {C : Matrix n n ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (C.map Complex.ofReal) ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul

/-- Irreducibility in the sense of Lam–Lou, Theorem 3.2.6 (`(αI + C)ᵐ` entrywise positive for
some `m ≥ 1`, `α > 0`) together with nonnegative off-diagonal entries gives PaperLib's
irreducible Metzler matrices. -/
theorem isIrreducibleMetzler_of_pow_pos {C : Matrix n n ℝ} (hC : ∀ i j, i ≠ j → 0 ≤ C i j)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hpos : ∀ i j, 0 < ((α • (1 : Matrix n n ℝ) + C) ^ m) i j) :
    C.IsIrreducibleMetzler :=
  ⟨hC, α, m, hm, hpos⟩

/-- For an irreducible Metzler matrix, the spectral bound is the Frobenius eigenvalue. -/
theorem spectralBound_eq_frobeniusEig [Nonempty n] {C : Matrix n n ℝ}
    (hC : C.IsIrreducibleMetzler) : spectralBound C = C.frobeniusEig := by
  obtain ⟨-, u, hu, hu0, hCu⟩ := hC.isMetzler.exists_mulVec_eq_smul_spectralBound
  exact hC.frobeniusEig_eq_of_mulVec_eq_smul hu hu0 hCu

/-- The Frobenius eigenvalue of an irreducible Metzler matrix is a simple root of the
characteristic polynomial. -/
theorem rootMultiplicity_frobeniusEig [Nonempty n] {C : Matrix n n ℝ}
    (hC : C.IsIrreducibleMetzler) : C.charpoly.rootMultiplicity C.frobeniusEig = 1 := by
  obtain ⟨v, _, hv, _, _, hCv, _, _⟩ := hC.exists_normalized_perron_eigenvectors
  have hBv : (C + C.metzlerShift • (1 : Matrix n n ℝ)) *ᵥ v =
      (C.frobeniusEig + C.metzlerShift) • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hCv, add_smul]
  rw [← rootMultiplicity_charpoly_add_smul_one C C.metzlerShift]
  exact hC.isPrimitive_add_metzlerShift.isIrreducible.rootMultiplicity_charpoly_eq_one hv hBv

/-- **Perron–Frobenius for Metzler matrices** (Lam–Lou, Theorem 3.2.6, on any nonempty finite
index type). -/
theorem metzler_perronFrobenius [Nonempty n] (C : Matrix n n ℝ)
    (hC : ∀ i j, i ≠ j → 0 ≤ C i j) :
    ∃ Λ : ℝ, (∃ v : n → ℝ, v ≠ 0 ∧ C *ᵥ v = Λ • v) ∧
      (∀ μ : ℂ, (∃ v : n → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) → μ.re ≤ Λ) ∧
      ((∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
          ∀ i j, 0 < ((α • (1 : Matrix n n ℝ) + C) ^ m) i j) →
        Polynomial.rootMultiplicity Λ C.charpoly = 1 ∧
        (∀ μ : ℂ, (∃ v : n → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) →
          μ ≠ (Λ : ℂ) → μ.re < Λ) ∧
        (∃ v : n → ℝ, (∀ i, 0 < v i) ∧ C *ᵥ v = Λ • v) ∧
        (∀ lam : ℝ, ∀ v : n → ℝ, v ≠ 0 → (∀ i, 0 ≤ v i) → C *ᵥ v = lam • v →
          lam = Λ)) := by
  have hM : C.IsMetzler := hC
  obtain ⟨-, u, -, hu0, hCu⟩ := hM.exists_mulVec_eq_smul_spectralBound
  refine ⟨spectralBound C, ⟨u, hu0, hCu⟩,
    fun μ hμ => re_le_spectralBound (mem_spectrum_map_ofReal_iff.2 hμ), ?_⟩
  rintro ⟨m, hm, α, -, hpos⟩
  have hI := isIrreducibleMetzler_of_pow_pos hC hm hpos
  rw [spectralBound_eq_frobeniusEig hI]
  obtain ⟨v, _, hv, _, _, hCv, _, _⟩ := hI.exists_normalized_perron_eigenvectors
  refine ⟨rootMultiplicity_frobeniusEig hI,
    fun μ hμ hne => hI.re_lt_frobeniusEig_of_mem_spectrum (mem_spectrum_map_ofReal_iff.2 hμ) hne,
    ⟨v, hv, hCv⟩, fun lam w hw0 hw hCw => hI.frobeniusEig_eq_of_mulVec_eq_smul hw hw0 hCw⟩

/-- The all-ones `2 × 2` matrix. -/
def onesFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1

/-- Non-vacuity of the irreducible part of `metzler_perronFrobenius`: for the all-ones `2 × 2`
matrix (irreducible with `m = 1`, `α = 1`), the Perron–Frobenius eigenvalue is `2`; it is a simple
root of the characteristic polynomial and strictly dominates the real part of every other complex
eigenvalue. -/
theorem metzler_perronFrobenius_onesFinTwo :
    Polynomial.rootMultiplicity (2 : ℝ) onesFinTwo.charpoly = 1 ∧
      ∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ onesFinTwo.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) →
        μ ≠ ((2 : ℝ) : ℂ) → μ.re < 2 := by
  have hC : ∀ i j, i ≠ j → 0 ≤ onesFinTwo i j := fun _ _ _ => by simp [onesFinTwo]
  obtain ⟨Λ, -, -, hirr⟩ := metzler_perronFrobenius onesFinTwo hC
  obtain ⟨h1, h2, -, h4⟩ := hirr ⟨1, le_rfl, 1, one_pos, fun i j => by
    rw [pow_one]
    by_cases hij : i = j <;> simp [hij, onesFinTwo]⟩
  have hΛ : (2 : ℝ) = Λ := by
    refine h4 2 (fun _ => 1) (fun h => by simpa using congrFun h 0) (fun _ => zero_le_one) ?_
    ext i
    simp [onesFinTwo, Matrix.mulVec, dotProduct]
  subst hΛ
  exact ⟨h1, h2⟩

end ReactionDiffusionLib.LamLou
