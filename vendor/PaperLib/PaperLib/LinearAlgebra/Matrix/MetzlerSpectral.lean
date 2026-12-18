module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Spectral Bound and Metzler Perron–Frobenius Theory

This module develops the spectral abscissa (spectral bound) `Matrix.spectralBound`, scalar-shift
spectral invariance, and the Metzler (essentially nonnegative) Perron–Frobenius theorem in both
the general and block-irreducible cases.

## Main declarations

* `Matrix.spectralBound`, `Matrix.spectralBound_def`, `Matrix.spectralBound_of_isEmpty`,
  `Matrix.re_le_spectralBound`, `Matrix.exists_mem_spectrum_re_eq_spectralBound`,
  `Matrix.spectralBound_add_smul_one`, `Matrix.spectralBound_transpose`,
  `Matrix.spectralBound_submatrix_equiv`, `Matrix.spectralBound_le_perronRoot`,
  `Matrix.spectralBound_eq_perronRoot_of_nonneg`,
  `Matrix.isDominantEigenvalue_perronRoot_of_nonneg`.
* `Matrix.IsSimpleEigenvalue`, `Matrix.isSimpleEigenvalue_def`, `Matrix.isSimpleEigenvalue_iff`,
  `Matrix.IsDominantEigenvalue`, `Matrix.isDominantEigenvalue_def`,
  `Matrix.isDominantEigenvalue_iff`, `Matrix.IsWeaklyDominantEigenvalue`,
  `Matrix.isWeaklyDominantEigenvalue_def`, `Matrix.isWeaklyDominantEigenvalue_iff`.
* `Matrix.spectrum_add_smul_one_eq`, `Matrix.charpoly_add_smul_one`,
  `Matrix.rootMultiplicity_charpoly_add_smul_one`.
* `Matrix.IsIrreducible.perronFrobenius_real`,
  `Matrix.IsMetzler.isDominantEigenvalue_spectralBound`,
  `Matrix.IsMetzler.exists_mulVec_eq_smul_spectralBound`,
  `Matrix.IsMetzler.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible`,
  `Matrix.IsMetzler.re_lt_spectralBound_of_isBlockIrreducible`,
  `Matrix.IsMetzler.rootMultiplicity_spectralBound_eq_one_of_isBlockIrreducible`,
  `Matrix.IsMetzler.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Spectral bound, simplicity, dominance, and scalar shifts -/

section SpectralBoundDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **spectral bound** (spectral abscissa) `s(A)` of a real square matrix `A`: the supremum
`sSup ((fun z : ℂ ↦ z.re) '' spectrum ℂ (A.map Complex.ofReal))` of the real parts of its
complex eigenvalues (which is `0` when `ι` is empty). -/
noncomputable def spectralBound (A : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ z.re) '' spectrum ℂ (A.map Complex.ofReal))

/-- Definitional expansion of `Matrix.spectralBound`. -/
theorem spectralBound_def (A : Matrix ι ι ℝ) :
    spectralBound A = sSup ((fun z : ℂ ↦ z.re) '' spectrum ℂ (A.map Complex.ofReal)) := rfl

/-- When the index set `ι` is empty, `Matrix.spectralBound A = 0`. -/
@[simp]
theorem spectralBound_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) : spectralBound A = 0 := by
  have hspec : spectrum ℂ (A.map Complex.ofReal) = ∅ := by
    ext z
    simp
  rw [spectralBound_def, hspec, Set.image_empty, Real.sSup_empty]

/-- An eigenvalue `μ : ℂ` is **simple** for `A : Matrix ι ι ℝ` if its algebraic multiplicity as a
root of the complex characteristic polynomial `(A.map Complex.ofReal).charpoly` is `1`. -/
def IsSimpleEigenvalue (A : Matrix ι ι ℝ) (μ : ℂ) : Prop :=
  (A.map Complex.ofReal).charpoly.rootMultiplicity μ = 1

/-- Definitional expansion of `Matrix.IsSimpleEigenvalue`. -/
theorem isSimpleEigenvalue_def (A : Matrix ι ι ℝ) (μ : ℂ) :
    IsSimpleEigenvalue A μ ↔ (A.map Complex.ofReal).charpoly.rootMultiplicity μ = 1 := Iff.rfl

/-- Characterization of `Matrix.IsSimpleEigenvalue`. -/
@[simp, grind =]
theorem isSimpleEigenvalue_iff {A : Matrix ι ι ℝ} {μ : ℂ} :
    IsSimpleEigenvalue A μ ↔ (A.map Complex.ofReal).charpoly.rootMultiplicity μ = 1 := Iff.rfl

/-- A real scalar `r : ℝ` is a **strictly dominant eigenvalue** of `A` if `↑r` lies in the complex
spectrum of `A` and every other complex eigenvalue `μ ≠ ↑r` satisfies `μ.re < r`. -/
def IsDominantEigenvalue (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
    ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r

/-- Definitional expansion of `Matrix.IsDominantEigenvalue`. -/
theorem isDominantEigenvalue_def (A : Matrix ι ι ℝ) (r : ℝ) :
    IsDominantEigenvalue A r ↔
      (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r := Iff.rfl

/-- Characterization of `Matrix.IsDominantEigenvalue`. -/
@[simp, grind =]
theorem isDominantEigenvalue_iff {A : Matrix ι ι ℝ} {r : ℝ} :
    IsDominantEigenvalue A r ↔
      (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (r : ℂ) → μ.re < r := Iff.rfl

/-- A real scalar `r : ℝ` is a **weakly dominant eigenvalue** of `A` if `↑r` lies in the complex
spectrum of `A` and every complex eigenvalue `μ` satisfies `μ.re ≤ r`. -/
def IsWeaklyDominantEigenvalue (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
    ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re ≤ r

/-- Definitional expansion of `Matrix.IsWeaklyDominantEigenvalue`. -/
theorem isWeaklyDominantEigenvalue_def (A : Matrix ι ι ℝ) (r : ℝ) :
    IsWeaklyDominantEigenvalue A r ↔
      (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re ≤ r := Iff.rfl

/-- Characterization of `Matrix.IsWeaklyDominantEigenvalue`. -/
@[simp, grind =]
theorem isWeaklyDominantEigenvalue_iff {A : Matrix ι ι ℝ} {r : ℝ} :
    IsWeaklyDominantEigenvalue A r ↔
      (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re ≤ r := Iff.rfl

/-- Every strictly dominant eigenvalue is weakly dominant. -/
theorem IsDominantEigenvalue.isWeaklyDominantEigenvalue {A : Matrix ι ι ℝ} {r : ℝ}
    (h : IsDominantEigenvalue A r) : IsWeaklyDominantEigenvalue A r := by
  refine ⟨h.1, fun μ hμ ↦ ?_⟩
  rcases eq_or_ne μ (r : ℂ) with rfl | hne
  · simp
  · exact (h.2 μ hμ hne).le

end SpectralBoundDefs

section SpectrumAndShifts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real square matrix `A`, `A.charpoly.map (algebraMap ℝ ℂ)` equals
`(A.map Complex.ofReal).charpoly`. -/
theorem charpoly_map_ofReal (A : Matrix ι ι ℝ) :
    (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom := by
  have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
  rw [hmap, Matrix.charpoly_map]

/-- Over `ℝ`, the algebraic multiplicity of `r : ℝ` as a root of `A.charpoly` equals the complex
root multiplicity of `(r : ℂ)` in `(A.map Complex.ofReal).charpoly`. -/
theorem rootMultiplicity_charpoly_ofReal (A : Matrix ι ι ℝ) (r : ℝ) :
    (A.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = A.charpoly.rootMultiplicity r := by
  rw [charpoly_map_ofReal]
  exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective r).symm

/-- For a nonempty finite index set `ι`, the complex spectrum of `A.map Complex.ofReal` is
nonempty. -/
private theorem spectrum_map_ofReal_nonempty [Nonempty ι] (A : Matrix ι ι ℝ) :
    (spectrum ℂ (A.map Complex.ofReal)).Nonempty := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (A.map Complex.ofReal).charpoly
    (by simp [Fintype.card_ne_zero])
  exact ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz⟩

/-- The complex spectrum of `A.map Complex.ofReal` is finite. -/
private theorem finite_spectrum_map_ofReal (A : Matrix ι ι ℝ) :
    (spectrum ℂ (A.map Complex.ofReal)).Finite := by
  have hsub : spectrum ℂ (A.map Complex.ofReal) ⊆
      ((A.map Complex.ofReal).charpoly.roots.toFinset : Set ℂ) := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  exact ((A.map Complex.ofReal).charpoly.roots.toFinset.finite_toSet).subset hsub

/-- Every complex eigenvalue `μ` of `A` satisfies `μ.re ≤ spectralBound A`. -/
theorem re_le_spectralBound {A : Matrix ι ι ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) : μ.re ≤ spectralBound A := by
  have hfin : ((fun z : ℂ ↦ z.re) '' spectrum ℂ (A.map Complex.ofReal)).Finite :=
    (finite_spectrum_map_ofReal A).image _
  exact le_csSup hfin.bddAbove ⟨μ, hμ, rfl⟩

/-- When `ι` is nonempty, `spectralBound A` is attained as the real part of some complex
eigenvalue of `A`. -/
theorem exists_mem_spectrum_re_eq_spectralBound [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re = spectralBound A := by
  have hne : ((fun z : ℂ ↦ z.re) '' spectrum ℂ (A.map Complex.ofReal)).Nonempty :=
    (spectrum_map_ofReal_nonempty A).image _
  have hfin : ((fun z : ℂ ↦ z.re) '' spectrum ℂ (A.map Complex.ofReal)).Finite :=
    (finite_spectrum_map_ofReal A).image _
  obtain ⟨μ, hμ, hre⟩ := hne.csSup_mem hfin
  exact ⟨μ, hμ, hre⟩

/-- If `r : ℝ` is weakly dominant for `A`, then `spectralBound A = r`. -/
theorem IsWeaklyDominantEigenvalue.spectralBound_eq {A : Matrix ι ι ℝ} {r : ℝ}
    (h : IsWeaklyDominantEigenvalue A r) : spectralBound A = r := by
  have hne : ((fun z : ℂ ↦ z.re) '' spectrum ℂ (A.map Complex.ofReal)).Nonempty :=
    ⟨r, ⟨(r : ℂ), h.1, Complex.ofReal_re r⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact h.2 μ hμ
  · simpa using re_le_spectralBound h.1

/-- `IsWeaklyDominantEigenvalue A r` holds iff `↑r` is in the complex spectrum and
`spectralBound A = r`. -/
theorem isWeaklyDominantEigenvalue_iff_spectralBound_eq {A : Matrix ι ι ℝ} {r : ℝ} :
    IsWeaklyDominantEigenvalue A r ↔
      (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧ spectralBound A = r := by
  refine ⟨fun h ↦ ⟨h.1, h.spectralBound_eq⟩, fun ⟨hmem, hsb⟩ ↦ ⟨hmem, fun μ hμ ↦ ?_⟩⟩
  rw [← hsb]
  exact re_le_spectralBound hμ

/-- Shifting a matrix by `c • 1` translates its complex spectrum by `(c : ℂ)`. -/
theorem spectrum_add_smul_one_eq (A : Matrix ι ι ℝ) (c : ℝ) :
    spectrum ℂ ((A + c • (1 : Matrix ι ι ℝ)).map Complex.ofReal) =
      (fun z : ℂ ↦ z + (c : ℂ)) '' spectrum ℂ (A.map Complex.ofReal) := by
  ext μ
  simp only [Set.mem_image, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨μ - (c : ℂ), ⟨v, hv0, ?_⟩, sub_add_cancel μ (c : ℂ)⟩
    have hmap : (A + c • (1 : Matrix ι ι ℝ)).map Complex.ofReal =
        A.map Complex.ofReal + (c : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    rw [sub_smul]
    exact eq_sub_of_add_eq hv
  · rintro ⟨z, ⟨v, hv0, hv⟩, rfl⟩
    refine ⟨v, hv0, ?_⟩
    have hmap : (A + c • (1 : Matrix ι ι ℝ)).map Complex.ofReal =
        A.map Complex.ofReal + (c : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, add_smul]

/-- Characteristic polynomial of `A + c • 1` over any commutative ring equals
`A.charpoly.comp (X - C c)`. -/
theorem charpoly_add_smul_one {R : Type*} [CommRing R] (A : Matrix ι ι R) (c : R) :
    (A + c • (1 : Matrix ι ι R)).charpoly = A.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  let q : Polynomial R := Polynomial.X - Polynomial.C c
  have hcomp : Polynomial.compRingHom q (Matrix.det (Matrix.charmatrix A)) =
      Matrix.det ((Matrix.charmatrix A).map (Polynomial.compRingHom q)) :=
    (Polynomial.compRingHom q).map_det (Matrix.charmatrix A)
  change (Matrix.charmatrix (A + c • (1 : Matrix ι ι R))).det =
    Polynomial.compRingHom q (Matrix.charmatrix A).det
  rw [hcomp]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.map_apply, Matrix.charmatrix_apply_eq, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, map_sub, Polynomial.coe_compRingHom_apply,
      Polynomial.X_comp, Polynomial.C_comp, map_add, q]
    ring
  · simp [hij]

/-- Shifting a matrix by `c • 1` translates the algebraic multiplicity of every root. -/
theorem rootMultiplicity_charpoly_add_smul_one {R : Type*} [CommRing R] (A : Matrix ι ι R)
    (c r : R) :
    (A + c • (1 : Matrix ι ι R)).charpoly.rootMultiplicity (r + c) =
      A.charpoly.rootMultiplicity r := by
  rw [charpoly_add_smul_one]
  have hlin : Polynomial.X - Polynomial.C c =
      Polynomial.C (1 : R) * Polynomial.X + Polynomial.C (-c) := by
    simp [sub_eq_add_neg]
  rw [hlin, Polynomial.rootMultiplicity_comp_C_mul_X_add_C A.charpoly 1 (-c) (r + c) isUnit_one]
  simp

/-- The spectral bound satisfies `spectralBound (A + c • 1) = spectralBound A + c` when `ι` is
nonempty. -/
theorem spectralBound_add_smul_one [Nonempty ι] (A : Matrix ι ι ℝ) (c : ℝ) :
    spectralBound (A + c • (1 : Matrix ι ι ℝ)) = spectralBound A + c := by
  obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_re_eq_spectralBound A
  have hmem_shift : μ + (c : ℂ) ∈ spectrum ℂ ((A + c • (1 : Matrix ι ι ℝ)).map Complex.ofReal) := by
    rw [spectrum_add_smul_one_eq]
    exact ⟨μ, hμ, rfl⟩
  have hle : spectralBound A + c ≤ spectralBound (A + c • (1 : Matrix ι ι ℝ)) := by
    have hre_shift := re_le_spectralBound hmem_shift
    simpa [Complex.add_re, Complex.ofReal_re, hre] using hre_shift
  have hge : spectralBound (A + c • (1 : Matrix ι ι ℝ)) ≤ spectralBound A + c := by
    obtain ⟨ν, hν, hνre⟩ := exists_mem_spectrum_re_eq_spectralBound (A + c • (1 : Matrix ι ι ℝ))
    rw [spectrum_add_smul_one_eq] at hν
    rcases hν with ⟨z, hz, rfl⟩
    rw [← hνre]
    simpa [Complex.add_re, Complex.ofReal_re] using add_le_add_right (re_le_spectralBound hz) c
  exact le_antisymm hge hle

/-- Transposition preserves the spectral bound. -/
theorem spectralBound_transpose (A : Matrix ι ι ℝ) : spectralBound Aᵀ = spectralBound A := by
  have hspec : spectrum ℂ (Aᵀ.map Complex.ofReal) = spectrum ℂ (A.map Complex.ofReal) := by
    ext z
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map_ofReal,
      Matrix.charpoly_transpose]
  simp [spectralBound_def, hspec]

/-- Simultaneous permutation reindexing preserves the spectral bound. -/
theorem spectralBound_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ)
    (e : κ ≃ ι) : spectralBound (A.submatrix e e) = spectralBound A := by
  have hspec : spectrum ℂ ((A.submatrix e e).map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) := by
    ext z
    have hre : (A.submatrix e e).map Complex.ofReal =
        (A.map Complex.ofReal).reindex e.symm e.symm := by
      ext i j; simp [Matrix.reindex_apply]
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hre, Matrix.charpoly_reindex]
  simp [spectralBound_def, hspec]

/-- For every real square matrix, `spectralBound A ≤ perronRoot A`. -/
theorem spectralBound_le_perronRoot [Nonempty ι] (A : Matrix ι ι ℝ) :
    spectralBound A ≤ perronRoot A := by
  obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_re_eq_spectralBound A
  have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le μ hμ le_rfl
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)] at hle
  exact hre.symm.trans_le (Complex.re_le_norm μ |>.trans hle)

/-- For an entrywise nonnegative real matrix on a nonempty index type,
`spectralBound A = perronRoot A` and `perronRoot A` is a weakly dominant eigenvalue. -/
theorem spectralBound_eq_perronRoot_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) :
    spectralBound A = perronRoot A ∧ IsWeaklyDominantEigenvalue A (perronRoot A) := by
  obtain ⟨r, hr, hρ, v, hv0, hvne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  have hreq : perronRoot A = r := by
    rw [perronRoot_def, hρ, ENNReal.toReal_ofReal hr]
  have hmem : (perronRoot A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [hreq, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Complex.ofReal ∘ v, fun h ↦ hvne (funext fun i ↦ by
      have hi := congrFun h i
      exact Complex.ofReal_injective (by simpa using hi)), ?_⟩
    ext i
    have hi := congrFun hAv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  have hsb : spectralBound A = perronRoot A :=
    le_antisymm (spectralBound_le_perronRoot A) (by simpa using re_le_spectralBound hmem)
  exact ⟨hsb, (isWeaklyDominantEigenvalue_iff_spectralBound_eq).mpr ⟨hmem, hsb⟩⟩

/-- For an entrywise nonnegative real matrix on a nonempty index type, `perronRoot A` is a
strictly dominant eigenvalue (`perronRoot A ∈ σ(A)` and `μ.re < perronRoot A` for every
`μ ∈ σ(A) \ {perronRoot A}`). -/
theorem isDominantEigenvalue_perronRoot_of_nonneg [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) : IsDominantEigenvalue A (perronRoot A) := by
  have hweak := (spectralBound_eq_perronRoot_of_nonneg hA).2
  refine ⟨hweak.1, fun μ hμ hne ↦ ?_⟩
  have hnorm_le : ‖μ‖ ≤ perronRoot A := by
    have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le μ hμ le_rfl
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)] at hle
    exact hle
  refine lt_of_le_of_ne (Complex.re_le_norm μ |>.trans hnorm_le) fun hre ↦ hne ?_
  have h1 : ‖μ‖ ^ 2 ≤ (perronRoot A) ^ 2 := pow_le_pow_left₀ (norm_nonneg μ) hnorm_le 2
  have hsq_eq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have him_sq : μ.im ^ 2 ≤ 0 := by linarith [h1, hsq_eq, congrArg (· ^ 2) hre]
  have him : μ.im = 0 := sq_eq_zero_iff.mp (le_antisymm him_sq (sq_nonneg μ.im))
  exact Complex.ext hre him

/-- **Irreducible Perron–Frobenius theorem (real matrices)**: every irreducible entrywise
nonnegative real matrix on a nonempty index set has `perronRoot A > 0` as a simple, strictly
dominant eigenvalue with a strictly positive right eigenvector `v > 0`. -/
theorem IsIrreducible.perronFrobenius_real [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < perronRoot A ∧ IsDominantEigenvalue A (perronRoot A) ∧
      IsSimpleEigenvalue A (perronRoot A : ℂ) ∧
      ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = perronRoot A • v := by
  obtain ⟨r, hr, v, hvpos, hAv⟩ := hA.exists_mulVec_eq_smul
  have hreq : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hvpos hAv
  have hnn : A.IsEntrywiseNonneg := fun i j ↦ hA.nonneg i j
  have hdom := isDominantEigenvalue_perronRoot_of_nonneg hnn
  have hsimp : IsSimpleEigenvalue A (perronRoot A : ℂ) := by
    rw [isSimpleEigenvalue_iff, rootMultiplicity_charpoly_ofReal, hreq]
    exact hA.rootMultiplicity_charpoly_eq_one hvpos hAv
  refine ⟨hreq ▸ hr, hdom, hsimp, v, hvpos, hreq ▸ hAv⟩

end SpectrumAndShifts

/-! ### 2. Metzler Perron–Frobenius theory -/

section MetzlerPerronFrobenius

private lemma smul_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (M : Matrix ι ι ℝ)
    (k : ℕ) : (a • M) ^ k = (a ^ k) • (M ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma exists_shift_entrywise_pos_diag {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsMetzler) :
    ∃ c : ℝ, 0 ≤ c ∧ (A + c • (1 : Matrix ι ι ℝ)).IsEntrywiseNonneg ∧
      ∀ i : ι, 0 < (A + c • (1 : Matrix ι ι ℝ)) i i := by
  let _ := Fintype.ofFinite ι
  let c : ℝ := (∑ i : ι, |A i i|) + 1
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c, hc0, fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hi : |A i i| ≤ ∑ k : ι, |A k k| :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (A k k)) (Finset.mem_univ i)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, c]
      linarith [neg_abs_le (A i i)]
    · simpa [hij] using hA i j hij
  · have hi : |A i i| ≤ ∑ k : ι, |A k k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (A k k)) (Finset.mem_univ i)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, c]
    linarith [neg_abs_le (A i i)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Metzler Perron–Frobenius theorem (general case)**: every Metzler real matrix on a nonempty
finite index set has `spectralBound A` as a weakly dominant real eigenvalue, with a nonzero
entrywise nonnegative right eigenvector. -/
theorem IsMetzler.exists_mulVec_eq_smul_spectralBound [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) :
    IsWeaklyDominantEigenvalue A (spectralBound A) ∧
      ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ A *ᵥ v = spectralBound A • v := by
  obtain ⟨c, _, hBnn, _⟩ := exists_shift_entrywise_pos_diag hA
  set B : Matrix ι ι ℝ := A + c • (1 : Matrix ι ι ℝ)
  have ⟨hsbB, hweakB⟩ := spectralBound_eq_perronRoot_of_nonneg hBnn
  obtain ⟨r, hr, hρ, v, hv0, hvne, hBv⟩ := exists_mulVec_eq_smul_of_nonneg hBnn
  have hreq : perronRoot B = r := by rw [perronRoot_def, hρ, ENNReal.toReal_ofReal hr]
  have hsbA_eq : spectralBound A + c = r := by
    rw [← spectralBound_add_smul_one A c, hsbB, hreq]
  have hAv : A *ᵥ v = spectralBound A • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hBv
    have hsub : A *ᵥ v = (r - c) • v := by
      ext i
      have hi := congrFun hBv i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    rwa [show r - c = spectralBound A by linarith] at hsub
  have hmemA : (spectralBound A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    have hmemB : (r : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
      rw [← hreq]; exact hweakB.1
    rw [spectrum_add_smul_one_eq] at hmemB
    rcases hmemB with ⟨z, hz, hzc⟩
    have hz_eq : z = (spectralBound A : ℂ) := by
      have : z = (r : ℂ) - (c : ℂ) := eq_sub_of_add_eq hzc
      rw [this, ← Complex.ofReal_sub, show r - c = spectralBound A by linarith]
    rwa [← hz_eq]
  exact ⟨(isWeaklyDominantEigenvalue_iff_spectralBound_eq).mpr ⟨hmemA, rfl⟩, v, hv0, hvne, hAv⟩

/-- A block-irreducible entrywise nonnegative matrix with strictly positive diagonal entries is
primitive (`Matrix.IsPrimitive`). -/
private theorem isPrimitive_of_isBlockIrreducible_of_diag_pos {B : Matrix ι ι ℝ}
    (hBnn : B.IsEntrywiseNonneg) (hdiag : ∀ i, 0 < B i i) (hirr : B.IsBlockIrreducible) :
    B.IsPrimitive := by
  have _ : Nonempty ι := hirr.nonempty
  let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ B i i)
  have hα : 0 < α := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiag i
  let B₀ : Matrix ι ι ℝ := B - α • (1 : Matrix ι ι ℝ)
  have hB₀nn : B₀.IsEntrywiseNonneg := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have hle : α ≤ B i i := Finset.inf'_le _ (Finset.mem_univ i)
      simp [B₀, hle]
    · simp [B₀, hij, hBnn.apply i j]
  have hB_eq : B = α • (1 + α⁻¹ • B₀) := by
    ext i j
    by_cases hij : i = j <;> simp [B₀, hij, mul_add, hα.ne']
  have hprim_step : (1 + α⁻¹ • B₀).IsPrimitive := by
    rcases subsingleton_or_nontrivial ι with _ | _
    · refine ⟨fun i j ↦ ?_, 1, zero_lt_one, fun i j ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij
          have := mul_nonneg (inv_nonneg.mpr hα.le) (hB₀nn.apply i i)
          simpa using add_nonneg zero_le_one this
        · simp [hij, mul_nonneg (inv_nonneg.mpr hα.le) (hB₀nn.apply i j)]
      · have hij : i = j := Subsingleton.elim i j
        subst hij
        have := mul_nonneg (inv_nonneg.mpr hα.le) (hB₀nn.apply i i)
        simpa using add_pos_of_pos_of_nonneg zero_lt_one this
    · have hB₀_block : B₀.IsBlockIrreducible := by
        have hadd : B₀ = B + Matrix.diagonal (fun _ ↦ -α) := by
          ext i j; by_cases hij : i = j <;> simp [B₀, hij, sub_eq_add_neg]
        rw [hadd]
        exact (Matrix.isBlockIrreducible_add_diagonal_iff B (fun _ ↦ -α)).mpr hirr
      have hB₀_irr : B₀.IsIrreducible :=
        (Matrix.isIrreducible_iff_isBlockIrreducible hB₀nn).mpr hB₀_block
      have hscaled_irr : (α⁻¹ • B₀).IsIrreducible := by
        rw [Matrix.isIrreducible_iff_exists_pow_pos (hB₀nn.smul (inv_nonneg.mpr hα.le)).apply]
        have h := (Matrix.isIrreducible_iff_exists_pow_pos hB₀nn.apply).mp hB₀_irr
        intro i j
        obtain ⟨k, hk, hpos⟩ := h i j
        refine ⟨k, hk, ?_⟩
        rw [smul_pow_eq, Matrix.smul_apply, smul_eq_mul]
        exact mul_pos (pow_pos (inv_pos.mpr hα) k) hpos
      exact hscaled_irr.isPrimitive_one_add
  obtain ⟨_, k, hk, hpos⟩ := hprim_step
  refine ⟨hBnn.apply, k, hk, fun i j ↦ ?_⟩
  rw [hB_eq, smul_pow_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (pow_pos hα k) (hpos i j)

/-- **Metzler Perron–Frobenius theorem (block-irreducible case)**: if `A` is block-irreducible and
Metzler, then `spectralBound A` is a simple, strictly dominant eigenvalue of `A`, with a strictly
positive right eigenvector `v > 0`; moreover, any nonzero nonnegative eigenvector of `A` is a
positive scalar multiple of `v` with eigenvalue `spectralBound A`. -/
theorem IsMetzler.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible
    {A : Matrix ι ι ℝ} (hA : A.IsMetzler) (hirr : A.IsBlockIrreducible) :
    IsDominantEigenvalue A (spectralBound A) ∧
      IsSimpleEigenvalue A (spectralBound A : ℂ) ∧
      ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = spectralBound A • v ∧
        ∀ (w : ι → ℝ) (μ : ℝ), (∀ i, 0 ≤ w i) → w ≠ 0 → A *ᵥ w = μ • w →
          μ = spectralBound A ∧ ∃ a : ℝ, 0 < a ∧ w = a • v := by
  have _ : Nonempty ι := hirr.nonempty
  obtain ⟨c, _, hBnn, hdiag⟩ := exists_shift_entrywise_pos_diag hA
  set B : Matrix ι ι ℝ := A + c • (1 : Matrix ι ι ℝ)
  have hBirr_block : B.IsBlockIrreducible := by
    have hdiag_eq : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ ↦ c) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    simpa [B, hdiag_eq] using (Matrix.isBlockIrreducible_add_diagonal_iff A (fun _ ↦ c)).mpr hirr
  have hBprim : B.IsPrimitive :=
    isPrimitive_of_isBlockIrreducible_of_diag_pos hBnn hdiag hBirr_block
  have hBirr : B.IsIrreducible := hBprim.isIrreducible
  obtain ⟨r, hr, v, hvpos, hBv⟩ := hBirr.exists_mulVec_eq_smul
  have hr_perron : perronRoot B = r := perronRoot_eq_of_isIrreducible_mulVec hBirr hr.le hvpos hBv
  have hsbB : spectralBound B = r := by
    rw [(spectralBound_eq_perronRoot_of_nonneg hBnn).1, hr_perron]
  have hsbA : spectralBound A = r - c := by
    have := spectralBound_add_smul_one A c
    change spectralBound B = spectralBound A + c at this
    linarith
  have hAv : A *ᵥ v = spectralBound A • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hBv
    ext i
    have hi := congrFun hBv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hsbA]
    linarith
  have hmemA : (spectralBound A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨Complex.ofReal ∘ v, fun h ↦ (hvpos (Classical.arbitrary ι)).ne' (by
      have := congrFun h (Classical.arbitrary ι)
      exact Complex.ofReal_injective (by simpa using this)), ?_⟩
    ext i
    have hi := congrFun hAv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  have hdom : IsDominantEigenvalue A (spectralBound A) := by
    refine ⟨hmemA, fun μ hμ hne ↦ ?_⟩
    have hμB : μ + (c : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
      rw [spectrum_add_smul_one_eq]; exact ⟨μ, hμ, rfl⟩
    have hμne : μ + (c : ℂ) ≠ (r : ℂ) := by
      intro heq
      apply hne
      have : μ = (r : ℂ) - (c : ℂ) := eq_sub_of_add_eq heq
      rwa [← Complex.ofReal_sub, ← hsbA] at this
    have hlt := hBprim.norm_lt_of_mem_spectrum hvpos hBv hμB hμne
    have hre_le : (μ + (c : ℂ)).re ≤ ‖μ + (c : ℂ)‖ := Complex.re_le_norm _
    have hre_lt : (μ + (c : ℂ)).re < r := hre_le.trans_lt hlt
    simp only [Complex.add_re, Complex.ofReal_re] at hre_lt
    linarith
  have hsimp : IsSimpleEigenvalue A (spectralBound A : ℂ) := by
    rw [isSimpleEigenvalue_iff, rootMultiplicity_charpoly_ofReal]
    have hmultB := hBirr.rootMultiplicity_charpoly_eq_one hvpos hBv
    have hshift := rootMultiplicity_charpoly_add_smul_one A c (spectralBound A)
    have hrc : spectralBound A + c = r := by linarith
    rw [hrc] at hshift
    exact hshift.symm.trans hmultB
  refine ⟨hdom, hsimp, v, hvpos, hAv, fun w μ hw0 hwne hAw ↦ ?_⟩
  have hBw : B *ᵥ w = (μ + c) • w := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAw, add_smul]
  have hμeq : μ + c = r :=
    hBirr.eq_of_mulVec_eq_smul_of_nonneg hvpos hBv (fun i ↦ hw0 i) hwne hBw
  obtain ⟨a, ha, rfl⟩ :=
    hBirr.exists_pos_eq_smul_of_mulVec_eq_smul hvpos hBv (fun i ↦ hw0 i) hwne hBw
  exact ⟨by linarith, a, ha, rfl⟩

/-- Any complex eigenvalue `μ ≠ ↑(spectralBound A)` of a block-irreducible Metzler matrix satisfies
`μ.re < spectralBound A`. -/
theorem IsMetzler.re_lt_spectralBound_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) (hirr : A.IsBlockIrreducible) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (spectralBound A : ℂ)) :
    μ.re < spectralBound A :=
  (hA.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr).1.2 μ hμ hne

/-- `spectralBound A` is a simple root of `A.charpoly` (and `(A.map Complex.ofReal).charpoly`)
for every block-irreducible Metzler matrix `A`. -/
theorem IsMetzler.rootMultiplicity_spectralBound_eq_one_of_isBlockIrreducible
    {A : Matrix ι ι ℝ} (hA : A.IsMetzler) (hirr : A.IsBlockIrreducible) :
    A.charpoly.rootMultiplicity (spectralBound A) = 1 := by
  have h := (hA.exists_pos_mulVec_eq_smul_spectralBound_of_isBlockIrreducible hirr).2.1
  rwa [isSimpleEigenvalue_iff, rootMultiplicity_charpoly_ofReal] at h

/-- The `spectralBound A`-eigenspace of a block-irreducible Metzler matrix is spanned by its
positive right eigenvector. -/
theorem IsMetzler.exists_pos_eq_smul_of_mulVec_eq_smul_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) (hirr : A.IsBlockIrreducible) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = spectralBound A • v) {w : ι → ℝ} (hAw : A *ᵥ w = spectralBound A • w) :
    ∃ a : ℝ, w = a • v := by
  have _ : Nonempty ι := hirr.nonempty
  obtain ⟨c, _, hBnn, hdiag⟩ := exists_shift_entrywise_pos_diag hA
  set B : Matrix ι ι ℝ := A + c • (1 : Matrix ι ι ℝ)
  have hBirr_block : B.IsBlockIrreducible := by
    have hdiag_eq : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ ↦ c) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    simpa [B, hdiag_eq] using (Matrix.isBlockIrreducible_add_diagonal_iff A (fun _ ↦ c)).mpr hirr
  have hBirr : B.IsIrreducible :=
    Matrix.isIrreducible_of_isBlockIrreducible_of_diag_pos hBnn hdiag hBirr_block
  have hBv : B *ᵥ v = (spectralBound A + c) • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, add_smul]
  have hBw : B *ᵥ w = (spectralBound A + c) • w := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAw, add_smul]
  exact hBirr.exists_eq_smul_of_mulVec_eq_smul hv hBv hBw

/-- For every Metzler real matrix on a nonempty finite index set, `spectralBound A` is a
strictly dominant eigenvalue (`spectralBound A ∈ σ(A)` and `μ.re < spectralBound A` for every
`μ ∈ σ(A) \ {spectralBound A}`). -/
theorem IsMetzler.isDominantEigenvalue_spectralBound [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsMetzler) : IsDominantEigenvalue A (spectralBound A) := by
  obtain ⟨c, _, hBnn, _⟩ := exists_shift_entrywise_pos_diag hA
  set B : Matrix ι ι ℝ := A + c • (1 : Matrix ι ι ℝ)
  have hdomB := isDominantEigenvalue_perronRoot_of_nonneg hBnn
  have hsbB : spectralBound B = perronRoot B := (spectralBound_eq_perronRoot_of_nonneg hBnn).1
  have hsb_eq : spectralBound A + c = perronRoot B := by
    rw [← spectralBound_add_smul_one A c, hsbB]
  have hmemA : (spectralBound A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
    hA.exists_mulVec_eq_smul_spectralBound.1.1
  refine ⟨hmemA, fun μ hμ hne ↦ ?_⟩
  have hμB : μ + (c : ℂ) ∈ spectrum ℂ (B.map Complex.ofReal) := by
    rw [spectrum_add_smul_one_eq]; exact ⟨μ, hμ, rfl⟩
  have hμne : μ + (c : ℂ) ≠ (perronRoot B : ℂ) := by
    intro heq
    apply hne
    have h1 : μ = (perronRoot B : ℂ) - (c : ℂ) := eq_sub_of_add_eq heq
    have h2 : spectralBound A = perronRoot B - c := by linarith
    rwa [← Complex.ofReal_sub, ← h2] at h1
  have hlt := hdomB.2 (μ + (c : ℂ)) hμB hμne
  simp only [Complex.add_re, Complex.ofReal_re] at hlt
  linarith

end MetzlerPerronFrobenius

end Matrix
