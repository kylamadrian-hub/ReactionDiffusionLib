module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Pucci Admissible Coefficient Sets and Extremal Operators

Pucci's maximal and minimal extremal operators on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι`: Hermitian symmetry of `TauCeti.PDE.coefficientSymmetricPart`, Loewner-order
and quadratic-form characterizations of the Pucci admissible matrix set `λ • 1 ≤ A ≤ Λ • 1`,
spectral definitions of `pucciMax` and `pucciMin`, attained variational trace duality over
`pucciAdmissibleSet`, isotropic trace reduction, positive and negative homogeneity, subadditivity
and superadditivity, difference bounds, Loewner monotonicity, and sign/trace comparisons on
semidefinite matrices.

## Main declarations

* `TauCeti.PDE.isHermitian_coefficientSymmetricPart`: Hermitian symmetry of
  `TauCeti.PDE.coefficientSymmetricPart M`.
* `TauCeti.PDE.pucciAdmissibleSet`, `TauCeti.PDE.pucciAdmissibleSet_def`,
  `TauCeti.PDE.mem_pucciAdmissibleSet_iff`, `TauCeti.PDE.smul_one_mem_pucciAdmissibleSet`,
  `TauCeti.PDE.pucciAdmissibleSet_nonempty`,
  `TauCeti.PDE.mem_pucciAdmissibleSet_iff_toQuadraticForm'`: admissible symmetric matrices
  `λ I ≤ A ≤ Λ I`, nonemptiness, and quadratic-form characterization.
* `TauCeti.PDE.pucciMax`, `TauCeti.PDE.pucciMin`: spectral definitions of Pucci's maximal and
  minimal extremal operators.
* `TauCeti.PDE.pucciMin_le_trace_mul`, `TauCeti.PDE.trace_mul_le_pucciMax`,
  `TauCeti.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMax`,
  `TauCeti.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMin`: attained variational trace
  representation over `pucciAdmissibleSet`.
* `TauCeti.PDE.pucciMin_eq_neg_pucciMax_neg`, `TauCeti.PDE.pucciMax_neg`,
  `TauCeti.PDE.pucciMin_neg`, `TauCeti.PDE.pucciMax_same_eq_mul_trace`,
  `TauCeti.PDE.pucciMin_same_eq_mul_trace`, `TauCeti.PDE.pucciMax_smul_of_nonneg`,
  `TauCeti.PDE.pucciMin_smul_of_nonneg`, `TauCeti.PDE.pucciMax_smul_of_nonpos`,
  `TauCeti.PDE.pucciMin_smul_of_nonpos`: duality, isotropic trace reduction, and homogeneity.
* `TauCeti.PDE.pucciMin_le_pucciMax`, `TauCeti.PDE.pucciMin_add_le`,
  `TauCeti.PDE.pucciMax_add_le`, `TauCeti.PDE.pucciMin_sub_le_pucciMax_sub_pucciMax`,
  `TauCeti.PDE.pucciMax_sub_pucciMax_le_pucciMax_sub`,
  `TauCeti.PDE.pucciMin_sub_le_pucciMin_sub_pucciMin`,
  `TauCeti.PDE.pucciMin_sub_pucciMin_le_pucciMax_sub`, `TauCeti.PDE.pucciMax_mono_of_le`,
  `TauCeti.PDE.pucciMin_mono_of_le`, `TauCeti.PDE.pucciMax_le_mul_trace_and_nonpos_of_nonpos`,
  `TauCeti.PDE.mul_trace_le_pucciMin_and_nonneg_of_nonneg`: sublinear calculus, difference bounds,
  Loewner monotonicity, and semidefinite trace comparisons.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Matrix Set Unitary
open scoped MatrixOrder

/-! ### Symmetric part, Pucci admissible matrices, and Pucci extremal operators -/

section SymmetricPart

variable {ι : Type*}

/-- The symmetric part `coefficientSymmetricPart M = (M + Mᵀ) / 2` of any real square matrix `M`
is Hermitian. -/
theorem isHermitian_coefficientSymmetricPart (M : Matrix ι ι ℝ) :
    (coefficientSymmetricPart M).IsHermitian :=
  isHermitian_iff_isSymm.2 (coefficientSymmetricPart_isSymm M)

private lemma coefficientSymmetricPart_zero :
    coefficientSymmetricPart (0 : Matrix ι ι ℝ) = 0 := by
  ext i j; simp [coefficientSymmetricPart_apply]

private lemma coefficientSymmetricPart_idempotent (M : Matrix ι ι ℝ) :
    coefficientSymmetricPart (coefficientSymmetricPart M) = coefficientSymmetricPart M :=
  coefficientSymmetricPart_eq_self_of_isSymm (coefficientSymmetricPart_isSymm M)

end SymmetricPart

section PucciAdmissibleSet

/-- The Pucci admissible coefficient set `𝒜_{λ, Λ}` on index type `ι`, consisting of all real
symmetric `ι × ι` matrices `A` satisfying `λ • 1 ≤ A ≤ Λ • 1` in the Loewner order. -/
def pucciAdmissibleSet (ι : Type*) [DecidableEq ι] (lam Lam : ℝ) :
    Set (Matrix ι ι ℝ) :=
  {A : Matrix ι ι ℝ |
    A.IsSymm ∧ lam • (1 : Matrix ι ι ℝ) ≤ A ∧ A ≤ Lam • (1 : Matrix ι ι ℝ)}

/-- Definitional unfolding of `TauCeti.PDE.pucciAdmissibleSet` as the set of real symmetric
`ι × ι` matrices `A` satisfying `lam • 1 ≤ A` and `A ≤ Lam • 1` in the Loewner order. -/
theorem pucciAdmissibleSet_def {ι : Type*} [DecidableEq ι] (lam Lam : ℝ) :
    pucciAdmissibleSet ι lam Lam =
      {A : Matrix ι ι ℝ |
        A.IsSymm ∧ lam • (1 : Matrix ι ι ℝ) ≤ A ∧
          A ≤ Lam • (1 : Matrix ι ι ℝ)} := by
  rw [pucciAdmissibleSet]

/-- Membership criterion for `TauCeti.PDE.pucciAdmissibleSet`: a matrix `A` belongs to
`pucciAdmissibleSet ι lam Lam` if and only if `A` is symmetric and satisfies `lam • 1 ≤ A` and
`A ≤ Lam • 1`. -/
@[simp, grind =]
theorem mem_pucciAdmissibleSet_iff {ι : Type*} [DecidableEq ι] {lam Lam : ℝ}
    {A : Matrix ι ι ℝ} :
    A ∈ pucciAdmissibleSet ι lam Lam ↔
      A.IsSymm ∧ lam • (1 : Matrix ι ι ℝ) ≤ A ∧
        A ≤ Lam • (1 : Matrix ι ι ℝ) := by
  rw [pucciAdmissibleSet_def]; rfl

/-- Whenever `λ ≤ c ≤ Λ`, the isotropic matrix `c • 1` belongs to
`pucciAdmissibleSet ι lam Lam`. -/
theorem smul_one_mem_pucciAdmissibleSet {ι : Type*} [DecidableEq ι] {lam Lam c : ℝ}
    (hlo : lam ≤ c) (hhi : c ≤ Lam) :
    c • (1 : Matrix ι ι ℝ) ∈ pucciAdmissibleSet ι lam Lam := by
  rw [mem_pucciAdmissibleSet_iff]
  refine ⟨isSymm_one.smul c, ?_, ?_⟩
  · rw [Matrix.le_iff, ← sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.2 hlo)
  · rw [Matrix.le_iff, ← sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.2 hhi)

/-- For `λ ≤ Λ`, the Pucci admissible set `pucciAdmissibleSet ι lam Lam` is nonempty,
witnessed by `λ • 1`. -/
theorem pucciAdmissibleSet_nonempty {ι : Type*} [DecidableEq ι] {lam Lam : ℝ} (hlam : lam ≤ Lam) :
    (pucciAdmissibleSet ι lam Lam).Nonempty :=
  ⟨lam • (1 : Matrix ι ι ℝ), smul_one_mem_pucciAdmissibleSet le_rfl hlam⟩

end PucciAdmissibleSet

section PucciDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic-form characterization of `TauCeti.PDE.pucciAdmissibleSet`: `A` belongs to
`pucciAdmissibleSet ι lam Lam` if and only if `A` is symmetric and its Euclidean quadratic form
satisfies `λ ‖ξ‖² ≤ A.toQuadraticForm' ξ ≤ Λ ‖ξ‖²` for every `ξ : EuclideanSpace ℝ ι`. -/
theorem mem_pucciAdmissibleSet_iff_toQuadraticForm' {lam Lam : ℝ} {A : Matrix ι ι ℝ} :
    A ∈ pucciAdmissibleSet ι lam Lam ↔
      A.IsSymm ∧ ∀ ξ : EuclideanSpace ℝ ι,
        lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧
          A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := by
  have hnorm_vec (v : ι → ℝ) : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)).symm
  rw [mem_pucciAdmissibleSet_iff]
  refine ⟨fun ⟨hA, hlo, hhi⟩ ↦ ⟨hA, fun ξ ↦ ⟨?_, ?_⟩⟩,
    fun ⟨hA, hq⟩ ↦ ⟨hA, ?_, ?_⟩⟩
  · have h := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg ξ.ofLp
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg, hnorm_vec ξ.ofLp, WithLp.toLp_ofLp] at h
    rwa [Matrix.toQuadraticForm'_apply]
  · have h := (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg ξ.ofLp
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg, hnorm_vec ξ.ofLp, WithLp.toLp_ofLp] at h
    rwa [Matrix.toQuadraticForm'_apply]
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.2 (hA.sub (isSymm_one.smul lam))) fun v ↦ ?_
    have h := (hq (WithLp.toLp 2 v)).1
    rw [Matrix.toQuadraticForm'_apply, ← hnorm_vec v] at h
    simpa [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] using h
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.2 ((isSymm_one.smul Lam).sub hA)) fun v ↦ ?_
    have h := (hq (WithLp.toLp 2 v)).2
    rw [Matrix.toQuadraticForm'_apply, ← hnorm_vec v] at h
    simpa [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] using h

/-- Pucci's maximal extremal operator `ℳ⁺_{λ, Λ}(M)`, defined spectrally from the real
eigenvalues of `coefficientSymmetricPart M` by `∑ k, (Λ * max (μ k) 0 + λ * min (μ k) 0)`. -/
def pucciMax (lam Lam : ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  let μ := (isHermitian_coefficientSymmetricPart M).eigenvalues
  ∑ k, (Lam * max (μ k) 0 + lam * min (μ k) 0)

/-- Definitional unfolding of `TauCeti.PDE.pucciMax` in terms of the positive and negative parts
of the eigenvalues of `coefficientSymmetricPart M`. -/
theorem pucciMax_def (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMax lam Lam M =
      ∑ k, (Lam * max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0 +
        lam * min ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0) := by
  rw [pucciMax]

/-- Pucci's minimal extremal operator `ℳ⁻_{λ, Λ}(M)`, defined spectrally from the real
eigenvalues of `coefficientSymmetricPart M` by `∑ k, (λ * max (μ k) 0 + Λ * min (μ k) 0)`. -/
def pucciMin (lam Lam : ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  let μ := (isHermitian_coefficientSymmetricPart M).eigenvalues
  ∑ k, (lam * max (μ k) 0 + Lam * min (μ k) 0)

/-- Definitional unfolding of `TauCeti.PDE.pucciMin` in terms of the positive and negative parts
of the eigenvalues of `coefficientSymmetricPart M`. -/
theorem pucciMin_def (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M =
      ∑ k, (lam * max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0 +
        Lam * min ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0) := by
  rw [pucciMin]

/-- The maximal Pucci operator vanishes at the zero matrix: `pucciMax lam Lam 0 = 0`. -/
@[simp, grind =]
theorem pucciMax_zero (lam Lam : ℝ) : pucciMax lam Lam (0 : Matrix ι ι ℝ) = 0 := by
  rw [pucciMax_def, (isHermitian_coefficientSymmetricPart 0).eigenvalues_eq_zero_iff.mpr
    coefficientSymmetricPart_zero]; simp

/-- The minimal Pucci operator vanishes at the zero matrix: `pucciMin lam Lam 0 = 0`. -/
@[simp, grind =]
theorem pucciMin_zero (lam Lam : ℝ) : pucciMin lam Lam (0 : Matrix ι ι ℝ) = 0 := by
  rw [pucciMin_def, (isHermitian_coefficientSymmetricPart 0).eigenvalues_eq_zero_iff.mpr
    coefficientSymmetricPart_zero]; simp

/-- Taking the symmetric part of the matrix argument leaves `TauCeti.PDE.pucciMax` unchanged. -/
@[simp, grind =]
theorem pucciMax_coefficientSymmetricPart (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMax lam Lam (coefficientSymmetricPart M) = pucciMax lam Lam M := by
  have heig : (isHermitian_coefficientSymmetricPart (coefficientSymmetricPart M)).eigenvalues =
      (isHermitian_coefficientSymmetricPart M).eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, coefficientSymmetricPart_idempotent]
  simp only [pucciMax_def, heig]

/-- Taking the symmetric part of the matrix argument leaves `TauCeti.PDE.pucciMin` unchanged. -/
@[simp, grind =]
theorem pucciMin_coefficientSymmetricPart (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam (coefficientSymmetricPart M) = pucciMin lam Lam M := by
  have heig : (isHermitian_coefficientSymmetricPart (coefficientSymmetricPart M)).eigenvalues =
      (isHermitian_coefficientSymmetricPart M).eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, coefficientSymmetricPart_idempotent]
  simp only [pucciMin_def, heig]

end PucciDefs

/-! ### Variational trace duality and sublinear calculus of Pucci extremal operators -/

section PucciDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (M : Matrix ι ι ℝ) :
    (A * M).trace =
      ∑ k, (isHermitian_coefficientSymmetricPart M).eigenvalues k *
        A.toQuadraticForm' ((isHermitian_coefficientSymmetricPart M).eigenvectorBasis k) := by
  set hM := isHermitian_coefficientSymmetricPart M
  set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  set b := hM.eigenvectorBasis
  have hAt : (A * Mᵀ).trace = (A * M).trace := by
    calc (A * Mᵀ).trace = (A * Mᵀ)ᵀ.trace := (trace_transpose _).symm
      _ = (M * Aᵀ).trace := by rw [transpose_mul, transpose_transpose]
      _ = (M * A).trace := by rw [hA.eq]
      _ = (A * M).trace := trace_mul_comm M A
  have htr : (A * M).trace = (A * coefficientSymmetricPart M).trace := by
    have hmul : A * coefficientSymmetricPart M = (1 / 2 : ℝ) • (A * M + A * Mᵀ) := by
      ext i j
      simp only [Matrix.mul_apply, coefficientSymmetricPart_apply, Matrix.smul_apply,
        Matrix.add_apply, transpose_apply, smul_eq_mul]
      calc ∑ k, A i k * ((M k j + M j k) / 2)
          = ∑ k, (1 / 2) * (A i k * M k j + A i k * M j k) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (1 / 2) * (∑ k, A i k * M k j + ∑ k, A i k * M j k) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hmul, trace_smul, trace_add, hAt, smul_eq_mul]; ring
  rw [htr]
  have hspec : coefficientSymmetricPart M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose] using hM.spectral_theorem
  conv_lhs => rw [hspec]
  have hcyc : (A * (U * diagonal hM.eigenvalues * Uᵀ)).trace =
      (Uᵀ * A * U * diagonal hM.eigenvalues).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [hcyc, trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diag_apply, mul_diagonal, Matrix.toQuadraticForm'_apply, mul_comm _ (hM.eigenvalues k)]
  congr 1
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul, b, U, IsHermitian.eigenvectorUnitary_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.apply i j]; ring

private lemma conj_diagonal_mem_pucciAdmissibleSet {lam Lam : ℝ} (U : unitaryGroup ι ℝ)
    (d : ι → ℝ) (hd : ∀ k, lam ≤ d k ∧ d k ≤ Lam) :
    ((U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ) ∈
      pucciAdmissibleSet ι lam Lam := by
  set A : Matrix ι ι ℝ := (U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ
  have hUU : (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hsymm : A.IsSymm := by rw [IsSymm]; simp [A, transpose_mul, Matrix.mul_assoc]
  have hsmul (c : ℝ) : c • (1 : Matrix ι ι ℝ) =
      (U : Matrix ι ι ℝ) * diagonal (fun _ ↦ c) * (U : Matrix ι ι ℝ)ᵀ := by
    calc c • (1 : Matrix ι ι ℝ)
        = (U : Matrix ι ι ℝ) * (c • (1 : Matrix ι ι ℝ)) * (U : Matrix ι ι ℝ)ᵀ := by
          rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, hUU]
      _ = (U : Matrix ι ι ℝ) * diagonal (fun _ ↦ c) * (U : Matrix ι ι ℝ)ᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [mem_pucciAdmissibleSet_iff]
  refine ⟨hsymm, ?_, ?_⟩
  · rw [Matrix.le_iff]
    have hdiff : A - lam • (1 : Matrix ι ι ℝ) =
        (U : Matrix ι ι ℝ) * diagonal (fun k ↦ d k - lam) * ((U : Matrix ι ι ℝ))ᴴ := by
      rw [hsmul lam, conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub,
        diagonal_sub]
    rw [hdiff]
    exact (PosSemidef.diagonal fun k ↦ sub_nonneg.2 (hd k).1).mul_mul_conjTranspose_same _
  · rw [Matrix.le_iff]
    have hdiff : Lam • (1 : Matrix ι ι ℝ) - A =
        (U : Matrix ι ι ℝ) * diagonal (fun k ↦ Lam - d k) * ((U : Matrix ι ι ℝ))ᴴ := by
      rw [hsmul Lam, conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub,
        diagonal_sub]
    rw [hdiff]
    exact (PosSemidef.diagonal fun k ↦ sub_nonneg.2 (hd k).2).mul_mul_conjTranspose_same _

private lemma toQuadraticForm'_conj_diagonal_eigenvectorBasis {M : Matrix ι ι ℝ}
    (d : ι → ℝ) (k : ι) :
    let hM := isHermitian_coefficientSymmetricPart M
    let U := hM.eigenvectorUnitary
    (((U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ).toQuadraticForm'
      (hM.eigenvectorBasis k)) = d k := by
  intro hM U
  have hUstar : (U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hcol_eq : (hM.eigenvectorBasis k).ofLp = Matrix.col (U : Matrix ι ι ℝ) k := by
    ext i; simp [U]
  have hcol :
      (U : Matrix ι ι ℝ)ᵀ *ᵥ Matrix.col (U : Matrix ι ι ℝ) k = Pi.single k 1 := by
    have h1 : Matrix.col (U : Matrix ι ι ℝ) k = (U : Matrix ι ι ℝ) *ᵥ Pi.single k 1 := by
      rw [mulVec_single_one]
    rw [h1, mulVec_mulVec, hUstar, one_mulVec]
  rw [Matrix.toQuadraticForm'_apply, hcol_eq, ← mulVec_mulVec, ← mulVec_mulVec, hcol,
    diagonal_mulVec_single, mul_one, ← dotProduct_transpose_mulVec, hcol]
  simp

/-- Lower variational bound: for every `A ∈ pucciAdmissibleSet ι lam Lam` and every matrix `M`,
`pucciMin lam Lam M ≤ (A * M).trace`. -/
theorem pucciMin_le_trace_mul {lam Lam : ℝ} {A : Matrix ι ι ℝ}
    (hA : A ∈ pucciAdmissibleSet ι lam Lam) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M ≤ (A * M).trace := by
  obtain ⟨hAsymm, hAq⟩ := mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA
  rw [trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' hAsymm M, pucciMin_def]
  set hM := isHermitian_coefficientSymmetricPart M
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnorm : ‖hM.eigenvectorBasis k‖ = 1 := hM.eigenvectorBasis.orthonormal.1 k
  have hqk := hAq (hM.eigenvectorBasis k)
  rw [hnorm, one_pow, mul_one, mul_one] at hqk
  rcases le_or_gt 0 (hM.eigenvalues k) with hpos | hneg
  · rw [max_eq_left hpos, min_eq_right hpos, mul_zero, add_zero]; nlinarith [hqk.1]
  · rw [max_eq_right hneg.le, min_eq_left hneg.le, mul_zero, zero_add]; nlinarith [hqk.2]

/-- Upper variational bound: for every `A ∈ pucciAdmissibleSet ι lam Lam` and every matrix `M`,
`(A * M).trace ≤ pucciMax lam Lam M`. -/
theorem trace_mul_le_pucciMax {lam Lam : ℝ} {A : Matrix ι ι ℝ}
    (hA : A ∈ pucciAdmissibleSet ι lam Lam) (M : Matrix ι ι ℝ) :
    (A * M).trace ≤ pucciMax lam Lam M := by
  obtain ⟨hAsymm, hAq⟩ := mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA
  rw [trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' hAsymm M, pucciMax_def]
  set hM := isHermitian_coefficientSymmetricPart M
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnorm : ‖hM.eigenvectorBasis k‖ = 1 := hM.eigenvectorBasis.orthonormal.1 k
  have hqk := hAq (hM.eigenvectorBasis k)
  rw [hnorm, one_pow, mul_one, mul_one] at hqk
  rcases le_or_gt 0 (hM.eigenvalues k) with hpos | hneg
  · rw [max_eq_left hpos, min_eq_right hpos, mul_zero, add_zero]; nlinarith [hqk.2]
  · rw [max_eq_right hneg.le, min_eq_left hneg.le, mul_zero, zero_add]; nlinarith [hqk.1]

/-- Attained maximum in the variational representation of `pucciMax`: when `λ ≤ Λ`, there exists
`A_+ ∈ pucciAdmissibleSet ι lam Lam` such that `(A_+ * M).trace = pucciMax lam Lam M`. -/
theorem exists_mem_pucciAdmissibleSet_trace_eq_pucciMax {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M : Matrix ι ι ℝ) :
    ∃ A ∈ pucciAdmissibleSet ι lam Lam, (A * M).trace = pucciMax lam Lam M := by
  set hM := isHermitian_coefficientSymmetricPart M
  set U := hM.eigenvectorUnitary
  set d : ι → ℝ := fun k ↦ if 0 ≤ hM.eigenvalues k then Lam else lam
  have hd : ∀ k, lam ≤ d k ∧ d k ≤ Lam := fun k ↦ by
    by_cases hk : 0 ≤ hM.eigenvalues k <;> simp [d, hk, hlam]
  have hmem := conj_diagonal_mem_pucciAdmissibleSet U d hd
  have hsymm : ((U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ).IsSymm :=
    (mem_pucciAdmissibleSet_iff.mp hmem).1
  refine ⟨(U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ, hmem, ?_⟩
  rw [trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' hsymm M, pucciMax_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [toQuadraticForm'_conj_diagonal_eigenvectorBasis d k]
  rcases le_or_gt 0 (hM.eigenvalues k) with hpos | hneg
  · simp [d, hpos, mul_comm]
  · simp [d, not_le.mpr hneg, max_eq_right hneg.le, min_eq_left hneg.le, mul_comm]

/-- Attained minimum in the variational representation of `pucciMin`: when `λ ≤ Λ`, there exists
`A_- ∈ pucciAdmissibleSet ι lam Lam` such that `(A_- * M).trace = pucciMin lam Lam M`. -/
theorem exists_mem_pucciAdmissibleSet_trace_eq_pucciMin {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M : Matrix ι ι ℝ) :
    ∃ A ∈ pucciAdmissibleSet ι lam Lam, (A * M).trace = pucciMin lam Lam M := by
  set hM := isHermitian_coefficientSymmetricPart M
  set U := hM.eigenvectorUnitary
  set d : ι → ℝ := fun k ↦ if 0 ≤ hM.eigenvalues k then lam else Lam
  have hd : ∀ k, lam ≤ d k ∧ d k ≤ Lam := fun k ↦ by
    by_cases hk : 0 ≤ hM.eigenvalues k <;> simp [d, hk, hlam]
  have hmem := conj_diagonal_mem_pucciAdmissibleSet U d hd
  have hsymm : ((U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ).IsSymm :=
    (mem_pucciAdmissibleSet_iff.mp hmem).1
  refine ⟨(U : Matrix ι ι ℝ) * diagonal d * (U : Matrix ι ι ℝ)ᵀ, hmem, ?_⟩
  rw [trace_mul_eq_sum_eigenvalues_mul_toQuadraticForm' hsymm M, pucciMin_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [toQuadraticForm'_conj_diagonal_eigenvectorBasis d k]
  rcases le_or_gt 0 (hM.eigenvalues k) with hpos | hneg
  · simp [d, hpos, mul_comm]
  · simp [d, not_le.mpr hneg, max_eq_right hneg.le, min_eq_left hneg.le, mul_comm]

/-- Duality between `pucciMin` and `pucciMax`: for `λ ≤ Λ` and every matrix `M`,
`pucciMin lam Lam M = -pucciMax lam Lam (-M)`. -/
theorem pucciMin_eq_neg_pucciMax_neg {lam Lam : ℝ} (hlam : lam ≤ Lam) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M = -pucciMax lam Lam (-M) := by
  apply le_antisymm
  · obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam (-M)
    have hle := pucciMin_le_trace_mul hA M
    have hneg : (A * (-M)).trace = -(A * M).trace := by rw [Matrix.mul_neg, trace_neg]
    linarith
  · obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlam M
    have hle := trace_mul_le_pucciMax hA (-M)
    have hneg : (A * (-M)).trace = -(A * M).trace := by rw [Matrix.mul_neg, trace_neg]
    linarith

/-- Symmetric duality identity `pucciMax lam Lam (-M) = -pucciMin lam Lam M` for `λ ≤ Λ`. -/
theorem pucciMax_neg {lam Lam : ℝ} (hlam : lam ≤ Lam) (M : Matrix ι ι ℝ) :
    pucciMax lam Lam (-M) = -pucciMin lam Lam M := by
  linarith [pucciMin_eq_neg_pucciMax_neg hlam M]

/-- Symmetric duality identity `pucciMin lam Lam (-M) = -pucciMax lam Lam M` for `λ ≤ Λ`. -/
theorem pucciMin_neg {lam Lam : ℝ} (hlam : lam ≤ Lam) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam (-M) = -pucciMax lam Lam M := by
  simpa using pucciMin_eq_neg_pucciMax_neg hlam (-M)

/-- Isotropic reduction of `pucciMax`: when `Λ = λ`, `pucciMax lam lam M = lam * M.trace`. -/
@[simp, grind =]
theorem pucciMax_same_eq_mul_trace (lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMax lam lam M = lam * M.trace := by
  have htr : (lam • (1 : Matrix ι ι ℝ) * M).trace = lam * M.trace := by
    rw [Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
  have hmem := smul_one_mem_pucciAdmissibleSet (ι := ι) (le_refl lam) (le_refl lam)
  apply le_antisymm
  · obtain ⟨A, hA, hAtr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax (le_refl lam) M
    rw [mem_pucciAdmissibleSet_iff] at hA
    have hAeq : A = lam • (1 : Matrix ι ι ℝ) := le_antisymm hA.2.2 hA.2.1
    rw [← hAtr, hAeq, htr]
  · rw [← htr]
    exact trace_mul_le_pucciMax hmem M

/-- Isotropic reduction of `pucciMin`: when `Λ = λ`, `pucciMin lam lam M = lam * M.trace`. -/
@[simp, grind =]
theorem pucciMin_same_eq_mul_trace (lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMin lam lam M = lam * M.trace := by
  rw [pucciMin_eq_neg_pucciMax_neg le_rfl, pucciMax_same_eq_mul_trace, trace_neg]; ring

/-- Positive homogeneity of `pucciMax`: for `λ ≤ Λ` and `0 ≤ c`,
`pucciMax lam Lam (c • M) = c * pucciMax lam Lam M`. -/
theorem pucciMax_smul_of_nonneg {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : 0 ≤ c)
    (M : Matrix ι ι ℝ) :
    pucciMax lam Lam (c • M) = c * pucciMax lam Lam M := by
  apply le_antisymm
  · obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam (c • M)
    rw [← htr, Matrix.mul_smul, trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (trace_mul_le_pucciMax hA M) hc
  · obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam M
    have hle := trace_mul_le_pucciMax hA (c • M)
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, htr] at hle
    exact hle

/-- Positive homogeneity of `pucciMin`: for `λ ≤ Λ` and `0 ≤ c`,
`pucciMin lam Lam (c • M) = c * pucciMin lam Lam M`. -/
theorem pucciMin_smul_of_nonneg {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : 0 ≤ c)
    (M : Matrix ι ι ℝ) :
    pucciMin lam Lam (c • M) = c * pucciMin lam Lam M := by
  rw [pucciMin_eq_neg_pucciMax_neg hlam, ← smul_neg, pucciMax_smul_of_nonneg hlam hc,
    pucciMin_eq_neg_pucciMax_neg hlam]
  ring

/-- Nonpositive scalar sign-flip for `pucciMax`: for `λ ≤ Λ` and `c ≤ 0`,
`pucciMax lam Lam (c • M) = c * pucciMin lam Lam M`. -/
theorem pucciMax_smul_of_nonpos {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : c ≤ 0)
    (M : Matrix ι ι ℝ) :
    pucciMax lam Lam (c • M) = c * pucciMin lam Lam M := by
  have heq : c • M = (-c) • (-M) := by rw [neg_smul, smul_neg, neg_neg]
  have h1 : pucciMax lam Lam (c • M) = pucciMax lam Lam ((-c) • (-M)) :=
    congrArg (pucciMax lam Lam) heq
  rw [h1, pucciMax_smul_of_nonneg hlam (neg_nonneg.mpr hc), pucciMax_neg hlam]
  ring

/-- Nonpositive scalar sign-flip for `pucciMin`: for `λ ≤ Λ` and `c ≤ 0`,
`pucciMin lam Lam (c • M) = c * pucciMax lam Lam M`. -/
theorem pucciMin_smul_of_nonpos {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : c ≤ 0)
    (M : Matrix ι ι ℝ) :
    pucciMin lam Lam (c • M) = c * pucciMax lam Lam M := by
  have heq : c • M = (-c) • (-M) := by rw [neg_smul, smul_neg, neg_neg]
  have h1 : pucciMin lam Lam (c • M) = pucciMin lam Lam ((-c) • (-M)) :=
    congrArg (pucciMin lam Lam) heq
  rw [h1, pucciMin_smul_of_nonneg hlam (neg_nonneg.mpr hc), pucciMin_neg hlam]
  ring

/-- Ordering between `pucciMin` and `pucciMax`: for `λ ≤ Λ` and every matrix `M`,
`pucciMin lam Lam M ≤ pucciMax lam Lam M`. -/
theorem pucciMin_le_pucciMax {lam Lam : ℝ} (hlam : lam ≤ Lam) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M ≤ pucciMax lam Lam M := by
  obtain ⟨A, hA⟩ := pucciAdmissibleSet_nonempty (ι := ι) hlam
  exact (pucciMin_le_trace_mul hA M).trans (trace_mul_le_pucciMax hA M)

/-- Superadditivity of `pucciMin`: for `λ ≤ Λ` and all matrices `M, N`,
`pucciMin lam Lam M + pucciMin lam Lam N ≤ pucciMin lam Lam (M + N)`. -/
theorem pucciMin_add_le {lam Lam : ℝ} (hlam : lam ≤ Lam) (M N : Matrix ι ι ℝ) :
    pucciMin lam Lam M + pucciMin lam Lam N ≤ pucciMin lam Lam (M + N) := by
  obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlam (M + N)
  rw [← htr, Matrix.mul_add, trace_add]
  exact add_le_add (pucciMin_le_trace_mul hA M) (pucciMin_le_trace_mul hA N)

/-- Subadditivity of `pucciMax`: for `λ ≤ Λ` and all matrices `M, N`,
`pucciMax lam Lam (M + N) ≤ pucciMax lam Lam M + pucciMax lam Lam N`. -/
theorem pucciMax_add_le {lam Lam : ℝ} (hlam : lam ≤ Lam) (M N : Matrix ι ι ℝ) :
    pucciMax lam Lam (M + N) ≤ pucciMax lam Lam M + pucciMax lam Lam N := by
  obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam (M + N)
  rw [← htr, Matrix.mul_add, trace_add]
  exact add_le_add (trace_mul_le_pucciMax hA M) (trace_mul_le_pucciMax hA N)

/-- Lower difference inequality for `pucciMax`: for `λ ≤ Λ`,
`pucciMin lam Lam (M - N) ≤ pucciMax lam Lam M - pucciMax lam Lam N`. -/
theorem pucciMin_sub_le_pucciMax_sub_pucciMax {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M N : Matrix ι ι ℝ) :
    pucciMin lam Lam (M - N) ≤ pucciMax lam Lam M - pucciMax lam Lam N := by
  have h := pucciMax_add_le hlam M (N - M)
  rw [add_sub_cancel] at h
  have hdual : pucciMax lam Lam (N - M) = -pucciMin lam Lam (M - N) := by
    rw [← neg_sub M N, pucciMax_neg hlam]
  linarith

/-- Upper difference inequality for `pucciMax`: for `λ ≤ Λ`,
`pucciMax lam Lam M - pucciMax lam Lam N ≤ pucciMax lam Lam (M - N)`. -/
theorem pucciMax_sub_pucciMax_le_pucciMax_sub {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M N : Matrix ι ι ℝ) :
    pucciMax lam Lam M - pucciMax lam Lam N ≤ pucciMax lam Lam (M - N) := by
  have h := pucciMax_add_le hlam N (M - N)
  rw [add_sub_cancel] at h; linarith

/-- Lower difference inequality for `pucciMin`: for `λ ≤ Λ`,
`pucciMin lam Lam (M - N) ≤ pucciMin lam Lam M - pucciMin lam Lam N`. -/
theorem pucciMin_sub_le_pucciMin_sub_pucciMin {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M N : Matrix ι ι ℝ) :
    pucciMin lam Lam (M - N) ≤ pucciMin lam Lam M - pucciMin lam Lam N := by
  have h := pucciMin_add_le hlam N (M - N)
  rw [add_sub_cancel] at h; linarith

/-- Upper difference inequality for `pucciMin`: for `λ ≤ Λ`,
`pucciMin lam Lam M - pucciMin lam Lam N ≤ pucciMax lam Lam (M - N)`. -/
theorem pucciMin_sub_pucciMin_le_pucciMax_sub {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (M N : Matrix ι ι ℝ) :
    pucciMin lam Lam M - pucciMin lam Lam N ≤ pucciMax lam Lam (M - N) := by
  have h := pucciMin_add_le hlam M (N - M)
  rw [add_sub_cancel] at h
  have hdual : pucciMin lam Lam (N - M) = -pucciMax lam Lam (M - N) := by
    rw [← neg_sub M N, pucciMin_neg hlam]
  linarith

private lemma trace_mul_sub_nonneg_of_mem_pucciAdmissibleSet {lam Lam : ℝ} (hlam0 : 0 ≤ lam)
    {A M N : Matrix ι ι ℝ} (hA : A ∈ pucciAdmissibleSet ι lam Lam)
    (hle : coefficientSymmetricPart M ≤ coefficientSymmetricPart N) :
    (A * coefficientSymmetricPart M).trace ≤ (A * coefficientSymmetricPart N).trace := by
  have hAlo : lam • (1 : Matrix ι ι ℝ) ≤ A := (mem_pucciAdmissibleSet_iff.mp hA).2.1
  have h0lam : (0 : Matrix ι ι ℝ) ≤ lam • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff, sub_zero]; exact PosSemidef.one.smul hlam0
  have hApsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (h0lam.trans hAlo)
  have hdiff_psd : (coefficientSymmetricPart N - coefficientSymmetricPart M).PosSemidef :=
    Matrix.le_iff.mp hle
  have htr : 0 ≤ (A * (coefficientSymmetricPart N - coefficientSymmetricPart M)).trace := by
    simpa using hApsd.trace_transpose_mul_mul_mul_nonneg hdiff_psd (1 : Matrix ι ι ℝ)
  rwa [Matrix.mul_sub, trace_sub, sub_nonneg] at htr

/-- Loewner monotonicity of `pucciMax`: if `0 ≤ λ ≤ Λ` and
`coefficientSymmetricPart M ≤ coefficientSymmetricPart N`, then
`pucciMax lam Lam M ≤ pucciMax lam Lam N`. -/
theorem pucciMax_mono_of_le {lam Lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Lam)
    {M N : Matrix ι ι ℝ} (hle : coefficientSymmetricPart M ≤ coefficientSymmetricPart N) :
    pucciMax lam Lam M ≤ pucciMax lam Lam N := by
  rw [← pucciMax_coefficientSymmetricPart lam Lam M,
    ← pucciMax_coefficientSymmetricPart lam Lam N]
  obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam
    (coefficientSymmetricPart M)
  exact (htr.symm.trans_le (trace_mul_sub_nonneg_of_mem_pucciAdmissibleSet hlam0 hA hle)).trans
    (trace_mul_le_pucciMax hA (coefficientSymmetricPart N))

/-- Loewner monotonicity of `pucciMin`: if `0 ≤ λ ≤ Λ` and
`coefficientSymmetricPart M ≤ coefficientSymmetricPart N`, then
`pucciMin lam Lam M ≤ pucciMin lam Lam N`. -/
theorem pucciMin_mono_of_le {lam Lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Lam)
    {M N : Matrix ι ι ℝ} (hle : coefficientSymmetricPart M ≤ coefficientSymmetricPart N) :
    pucciMin lam Lam M ≤ pucciMin lam Lam N := by
  rw [← pucciMin_coefficientSymmetricPart lam Lam M,
    ← pucciMin_coefficientSymmetricPart lam Lam N]
  obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlam
    (coefficientSymmetricPart N)
  exact (pucciMin_le_trace_mul hA (coefficientSymmetricPart M)).trans
    ((trace_mul_sub_nonneg_of_mem_pucciAdmissibleSet hlam0 hA hle).trans_eq htr)

/-- Nonpositivity and trace comparison for negative-semidefinite symmetric part: if `0 ≤ λ ≤ Λ`
and `coefficientSymmetricPart M ≤ 0`, then `pucciMax lam Lam M ≤ lam * M.trace` and
`lam * M.trace ≤ 0`. -/
theorem pucciMax_le_mul_trace_and_nonpos_of_nonpos {lam Lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ Lam) {M : Matrix ι ι ℝ} (hM : coefficientSymmetricPart M ≤ 0) :
    pucciMax lam Lam M ≤ lam * M.trace ∧ lam * M.trace ≤ 0 := by
  have hpsd : (-coefficientSymmetricPart M).PosSemidef := by simpa [Matrix.le_iff] using hM
  have htr_symm : (coefficientSymmetricPart M).trace = M.trace := by
    simp only [trace, diag_apply, coefficientSymmetricPart_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have htr_nonpos : M.trace ≤ 0 := by
    have h0 := hpsd.trace_nonneg; rw [trace_neg, htr_symm] at h0; linarith
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hlam0 htr_nonpos⟩
  obtain ⟨A, hA, hAtr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam
    (coefficientSymmetricPart M)
  have hAdiff : (A - lam • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.le_iff.mp (mem_pucciAdmissibleSet_iff.mp hA).2.1
  have hprod_nonneg :
      0 ≤ ((A - lam • (1 : Matrix ι ι ℝ)) * (-coefficientSymmetricPart M)).trace := by
    simpa using hAdiff.trace_transpose_mul_mul_mul_nonneg hpsd (1 : Matrix ι ι ℝ)
  rw [Matrix.mul_neg, Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_neg, trace_sub, trace_smul,
    smul_eq_mul, htr_symm] at hprod_nonneg
  rw [← pucciMax_coefficientSymmetricPart lam Lam M, ← hAtr]; linarith

/-- Dual lower bound on positive-semidefinite matrices: if `0 ≤ λ ≤ Λ` and `0 ≤ M`, then
`lam * M.trace ≤ pucciMin lam Lam M` and `0 ≤ lam * M.trace`. -/
theorem mul_trace_le_pucciMin_and_nonneg_of_nonneg {lam Lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ Lam) {M : Matrix ι ι ℝ} (hM : 0 ≤ M) :
    lam * M.trace ≤ pucciMin lam Lam M ∧ 0 ≤ lam * M.trace := by
  have hMsymm : M.IsSymm := isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp hM).1
  have hneg : coefficientSymmetricPart (-M) ≤ 0 := by
    have hsym_neg : (-M).IsSymm := hMsymm.neg
    rw [coefficientSymmetricPart_eq_self_of_isSymm hsym_neg, Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.nonneg_iff_posSemidef.mp hM
  obtain ⟨h1, h2⟩ := pucciMax_le_mul_trace_and_nonpos_of_nonpos hlam0 hlam hneg
  rw [pucciMax_neg hlam, trace_neg, mul_neg] at h1
  rw [trace_neg, mul_neg] at h2
  exact ⟨by linarith, by linarith⟩

end PucciDuality

end TauCeti.PDE
