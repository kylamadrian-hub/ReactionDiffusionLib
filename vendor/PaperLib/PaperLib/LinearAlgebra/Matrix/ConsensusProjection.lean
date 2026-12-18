module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Consensus Projections, Disagreement Bases, and Kronecker Spectral Lifts

Finite-dimensional consensus projections, orthonormal disagreement bases, reduced positive definite
spectral Rayleigh sandwiches, and Kronecker identity lifts on `PiLp 2` over any real inner
product space `E`.

## Main declarations

* `Matrix.consensusUnitVec`, `Matrix.consensusProjMatrix`, `Matrix.IsDisagreementBasis`,
  `Matrix.householderDisagreementBasis`, `Matrix.exists_isDisagreementBasis_fin`,
  `Matrix.exists_isDisagreementBasis`.
* `Matrix.largestEigenvalue`, `Matrix.secondSmallestEigenvalue`,
  `Matrix.secondSmallestEigenvalue_pos`, `Matrix.secondSmallestEigenvalue_le_largestEigenvalue`,
  `Matrix.posDef_reducedMatrix`, `Matrix.posDef_inv_reducedMatrix`,
  `Matrix.dotProduct_reducedMatrix_nonneg`, `Matrix.reducedMatrix_rayleigh_sandwich`,
  `Matrix.inv_reducedMatrix_rayleigh_sandwich`.
* `Matrix.kronIdMap`, `Matrix.kronIdCLM`, `Matrix.consensusCoord`, `Matrix.consensusEmbed`,
  `Matrix.disagreementCoord`, `Matrix.PosSemidef.inner_kronIdMap_nonneg`,
  `Matrix.norm_kronIdMap_le_of_mul_transpose`,
  `Matrix.norm_kronIdMap_le_largestEigenvalue_mul_norm`,
  `Matrix.IsDisagreementBasis.norm_sq_eq_consensusCoord_add_disagreementCoord`,
  `Matrix.kronIdMap_rayleigh_sandwich`, `Matrix.kronIdMap_inv_rayleigh_sandwich`,
  `Matrix.norm_neg_smul_prod_sq`.
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Consensus Unit Vector and Centering Projection -/

section ConsensusProjection

/-- Consensus unit vector `r ∈ ℝ^ι` with entries `(√(card ι))⁻¹` (`0` on empty `ι`). -/
@[expose] noncomputable def consensusUnitVec (ι : Type*) [Fintype ι] : ι → ℝ :=
  (Real.sqrt (Fintype.card ι))⁻¹ • fun _ ↦ (1 : ℝ)

/-- Centering (consensus projection) matrix `Π = 1 - (card ι)⁻¹ • 1 1ᵀ` on `ι`. -/
@[expose] noncomputable def consensusProjMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ := 1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))

variable {ι : Type*} [Fintype ι]

theorem consensusUnitVec_def :
    consensusUnitVec ι = (Real.sqrt (Fintype.card ι))⁻¹ • fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =] theorem consensusUnitVec_apply (i : ι) :
    consensusUnitVec ι i = (Real.sqrt (Fintype.card ι))⁻¹ := by simp [consensusUnitVec]

/-- On a nonempty finite domain, `Matrix.consensusUnitVec ι` has unit Euclidean norm. -/
theorem consensusUnitVec_dotProduct_self [Nonempty ι] :
    consensusUnitVec ι ⬝ᵥ consensusUnitVec ι = 1 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp only [dotProduct, consensusUnitVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']

theorem dotProduct_consensusUnitVec_eq_div (x : ι → ℝ) :
    consensusUnitVec ι ⬝ᵥ x = (∑ i, x i) / Real.sqrt (Fintype.card ι) := by
  simp only [dotProduct, consensusUnitVec_apply, ← Finset.mul_sum, div_eq_inv_mul]

theorem consensusUnitVec_dotProduct_const (c : ℝ) :
    consensusUnitVec ι ⬝ᵥ (fun _ ↦ c) = c * Real.sqrt (Fintype.card ι) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    set s : ℝ := Real.sqrt (Fintype.card ι)
    have hsq : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [dotProduct, consensusUnitVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card ι : ℝ) * (s⁻¹ * c) = (s * s) * (s⁻¹ * c) := by
            rw [Real.mul_self_sqrt hpos.le]
      _ = c * (s * s⁻¹) * s := by ring
      _ = c * s := by rw [mul_inv_cancel₀ hsq, mul_one]

theorem sum_consensusUnitVec : ∑ i : ι, consensusUnitVec ι i = Real.sqrt (Fintype.card ι) := by
  simpa [dotProduct] using consensusUnitVec_dotProduct_const (ι := ι) 1

variable [DecidableEq ι]

theorem consensusProjMatrix_def :
    consensusProjMatrix ι = 1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem consensusProjMatrix_apply (i j : ι) :
    consensusProjMatrix ι i j = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹ := by
  simp [consensusProjMatrix, Matrix.one_apply]

theorem consensusProjMatrix_eq_one_sub_vecMulVec :
    consensusProjMatrix ι = 1 - vecMulVec (consensusUnitVec ι) (consensusUnitVec ι) := by
  ext i j
  simp [Matrix.one_apply, vecMulVec_apply, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

@[simp] theorem transpose_consensusProjMatrix :
    (consensusProjMatrix ι)ᵀ = consensusProjMatrix ι := by ext i j; simp [eq_comm]

theorem isSymm_consensusProjMatrix : (consensusProjMatrix ι).IsSymm := transpose_consensusProjMatrix

theorem isHermitian_consensusProjMatrix : (consensusProjMatrix ι).IsHermitian :=
  isHermitian_iff_isSymm.mpr isSymm_consensusProjMatrix

/-- `Matrix.consensusProjMatrix ι` is idempotent. -/
@[simp] theorem consensusProjMatrix_mul_self :
    consensusProjMatrix ι * consensusProjMatrix ι = consensusProjMatrix ι := by
  cases isEmpty_or_nonempty ι with
  | inl _ => ext i; exact isEmptyElim i
  | inr _ =>
    rw [consensusProjMatrix_eq_one_sub_vecMulVec]
    simp only [sub_mul, mul_sub, one_mul, mul_one, vecMulVec_mul_vecMulVec,
      consensusUnitVec_dotProduct_self, one_smul]; abel

theorem consensusProjMatrix_mulVec_apply (x : ι → ℝ) (i : ι) :
    (consensusProjMatrix ι *ᵥ x) i = x i - (∑ j, x j) / Fintype.card ι := by
  simp only [mulVec, dotProduct, consensusProjMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    div_eq_inv_mul]

@[simp] theorem consensusProjMatrix_mulVec_const (c : ℝ) :
    consensusProjMatrix ι *ᵥ (fun _ ↦ c) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => ext i; exact isEmptyElim i
  | inr _ =>
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext i
    rw [consensusProjMatrix_mulVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hne, sub_self, Pi.zero_apply]

@[simp] theorem consensusProjMatrix_mulVec_consensusUnitVec :
    consensusProjMatrix ι *ᵥ consensusUnitVec ι = 0 := by simp [consensusUnitVec_def, Pi.smul_def]

@[simp] theorem const_dotProduct_consensusProjMatrix (c : ℝ) (x : ι → ℝ) :
    (fun _ ↦ c) ⬝ᵥ (consensusProjMatrix ι *ᵥ x) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_consensusProjMatrix,
    consensusProjMatrix_mulVec_const, zero_dotProduct]

theorem dotProduct_consensusProjMatrix_const (x : ι → ℝ) (c : ℝ) :
    x ⬝ᵥ (consensusProjMatrix ι *ᵥ fun _ ↦ c) = 0 := by
  rw [consensusProjMatrix_mulVec_const, dotProduct_zero]

theorem consensusProjMatrix_transpose_mulVec_const (c : ℝ) :
    (consensusProjMatrix ι)ᵀ *ᵥ (fun _ ↦ c) = 0 := by simp

/-- Quadratic form `x ⬝ᵥ (Π *ᵥ x)` equals the sum of squared mean deviations. -/
theorem dotProduct_consensusProjMatrix_mulVec (x : ι → ℝ) :
    x ⬝ᵥ (consensusProjMatrix ι *ᵥ x) = ∑ i, (x i - (∑ j, x j) / Fintype.card ι) ^ 2 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set μ : ℝ := (∑ j, x j) / Fintype.card ι
    have hsum : ∑ i, x i = Fintype.card ι * μ := by simp [μ, mul_div_cancel₀ _ hne]
    have hl : x ⬝ᵥ (consensusProjMatrix ι *ᵥ x) = (∑ i, x i ^ 2) - μ * ∑ i, x i := by
      simp [dotProduct, consensusProjMatrix_mulVec_apply, μ, mul_sub, Finset.sum_sub_distrib,
        ← Finset.mul_sum, mul_comm _ μ, sq]
    have hr : ∑ i, (x i - μ) ^ 2 =
        (∑ i, x i ^ 2) - 2 * μ * ∑ i, x i + Fintype.card ι * μ ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have h2 : ∑ i, 2 * x i * μ = 2 * μ * ∑ i, x i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h2]
    rw [hl, hr, hsum]; ring

theorem dotProduct_consensusProjMatrix_mulVec_eq_sub (x : ι → ℝ) :
    x ⬝ᵥ (consensusProjMatrix ι *ᵥ x) = x ⬝ᵥ x - (consensusUnitVec ι ⬝ᵥ x) ^ 2 := by
  rw [consensusProjMatrix_eq_one_sub_vecMulVec, sub_mulVec, one_mulVec, dotProduct_sub,
    vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul,
    dotProduct_comm x (consensusUnitVec ι), sq]

/-- `Matrix.consensusProjMatrix ι` is positive semidefinite. -/
theorem posSemidef_consensusProjMatrix : (consensusProjMatrix ι).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_consensusProjMatrix fun x ↦ by
    simpa [star_trivial, dotProduct_consensusProjMatrix_mulVec] using
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem consensusProjMatrix_mulVec_eq_zero_iff (x : ι → ℝ) :
    consensusProjMatrix ι *ᵥ x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  refine ⟨fun hx ↦ ⟨(∑ j, x j) / Fintype.card ι, funext fun i ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ consensusProjMatrix_mulVec_const c⟩
  have h := congrFun hx i
  rwa [consensusProjMatrix_mulVec_apply, Pi.zero_apply, sub_eq_zero] at h

theorem dotProduct_consensusProjMatrix_mulVec_eq_zero_iff (x : ι → ℝ) :
    x ⬝ᵥ (consensusProjMatrix ι *ᵥ x) = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  simpa [star_trivial] using
    (posSemidef_consensusProjMatrix.dotProduct_mulVec_zero_iff (x := x)).trans
      (consensusProjMatrix_mulVec_eq_zero_iff x)

/-- Trace of `Matrix.consensusProjMatrix ι` on a nonempty finite domain is `card ι - 1`. -/
@[simp] theorem trace_consensusProjMatrix [Nonempty ι] :
    (consensusProjMatrix ι).trace = (Fintype.card ι : ℝ) - 1 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [trace, diag_apply, consensusProjMatrix_apply, ↓reduceIte, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hne]

end ConsensusProjection

/-! ### 2. Orthonormal Disagreement Bases and Explicit Householder Realization -/

section DisagreementBasis

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- An `ι × κ` matrix `R` is an orthonormal disagreement basis when its columns sum to `0`,
are orthonormal (`Rᵀ * R = 1`), and resolve the centering projector (`R * Rᵀ = Π`). -/
@[expose] def IsDisagreementBasis (R : Matrix ι κ ℝ) : Prop :=
  (∀ j, ∑ i, R i j = 0) ∧ Rᵀ * R = 1 ∧ R * Rᵀ = consensusProjMatrix ι

theorem isDisagreementBasis_def (R : Matrix ι κ ℝ) :
    IsDisagreementBasis R ↔
      (∀ j, ∑ i, R i j = 0) ∧ Rᵀ * R = 1 ∧ R * Rᵀ = consensusProjMatrix ι := Iff.rfl

namespace IsDisagreementBasis

variable {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
include hR

theorem col_sum_eq_zero (j : κ) : ∑ i, R i j = 0 := hR.1 j
theorem transpose_mul_self : Rᵀ * R = 1 := hR.2.1
theorem mul_transpose : R * Rᵀ = consensusProjMatrix ι := hR.2.2

theorem transpose_mulVec_const (c : ℝ) : Rᵀ *ᵥ (fun _ ↦ c) = 0 := by
  ext j; simp [mulVec, dotProduct, ← Finset.sum_mul, hR.col_sum_eq_zero j]

theorem transpose_mulVec_consensusUnitVec : Rᵀ *ᵥ consensusUnitVec ι = 0 := by
  simpa [consensusUnitVec_def, Pi.smul_def] using
    hR.transpose_mulVec_const (Real.sqrt (Fintype.card ι))⁻¹

theorem dotProduct_consensusUnitVec_col (j : κ) : consensusUnitVec ι ⬝ᵥ (fun i ↦ R i j) = 0 := by
  simpa [mulVec, dotProduct, mul_comm] using congrFun hR.transpose_mulVec_consensusUnitVec j

theorem mulVec_injective : Function.Injective R.mulVec := fun _ _ huv ↦ by
  simpa [mulVec_mulVec, hR.transpose_mul_self] using congrArg (Rᵀ *ᵥ ·) huv

theorem transpose_mulVec_mulVec (w : κ → ℝ) : Rᵀ *ᵥ (R *ᵥ w) = w := by
  rw [mulVec_mulVec, hR.transpose_mul_self, one_mulVec]

theorem mulVec_transpose_mulVec (x : ι → ℝ) : R *ᵥ (Rᵀ *ᵥ x) = consensusProjMatrix ι *ᵥ x := by
  rw [mulVec_mulVec, hR.mul_transpose]

theorem dotProduct_mulVec_self (w : κ → ℝ) : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hR.transpose_mulVec_mulVec]

theorem norm_mulVec (w : κ → ℝ) : ‖WithLp.toLp 2 (R *ᵥ w)‖ = ‖WithLp.toLp 2 w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simpa [dotProduct, sq] using hR.dotProduct_mulVec_self w

theorem eq_consensus_add_mulVec (x : ι → ℝ) :
    x = (consensusUnitVec ι ⬝ᵥ x) • consensusUnitVec ι + R *ᵥ (Rᵀ *ᵥ x) := by
  rw [hR.mulVec_transpose_mulVec, consensusProjMatrix_eq_one_sub_vecMulVec, sub_mulVec, one_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, add_sub_cancel]

theorem dotProduct_self_eq_sq_add (x : ι → ℝ) :
    x ⬝ᵥ x = (consensusUnitVec ι ⬝ᵥ x) ^ 2 + (Rᵀ *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ x) := by
  have h := dotProduct_consensusProjMatrix_mulVec_eq_sub x
  rw [← hR.mul_transpose, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at h; linarith

/-- On a nonempty finite domain, `card κ = card ι - 1`. -/
theorem card_eq_sub_one [Nonempty ι] : Fintype.card κ = Fintype.card ι - 1 := by
  have htr : (Fintype.card κ : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    calc (Fintype.card κ : ℝ) = (Rᵀ * R).trace := by rw [hR.transpose_mul_self]; simp [trace]
      _ = (consensusProjMatrix ι).trace := by rw [trace_mul_comm, hR.mul_transpose]
      _ = (Fintype.card ι : ℝ) - 1 := trace_consensusProjMatrix
  exact Nat.cast_injective (R := ℝ) (by rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one, htr])

end IsDisagreementBasis

private lemma isEmpty_of_isDisagreementBasis_of_card_le_one {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) (hle : Fintype.card ι ≤ 1) : IsEmpty κ := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have hc : (Fintype.card κ : ℝ) = 0 := by
      calc (Fintype.card κ : ℝ) = (Rᵀ * R).trace := by rw [hR.transpose_mul_self]; simp [trace]
        _ = (R * Rᵀ).trace := trace_mul_comm Rᵀ R
        _ = 0 := trace_eq_zero_of_isEmpty _
    exact Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hc)
  | inr _ =>
    exact Fintype.card_eq_zero_iff.mp (by rw [hR.card_eq_sub_one, le_antisymm hle Fintype.card_pos])

/-- Explicit Householder disagreement basis of size `(n + 1) × n`. -/
@[expose] noncomputable def householderDisagreementBasis (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  let v : Fin (n + 1) → ℝ := Pi.single 0 1 + consensusUnitVec (Fin (n + 1))
  (-(1 - (1 + (Real.sqrt (n + 1 : ℝ))⁻¹)⁻¹ • vecMulVec v v)).submatrix id Fin.succ

theorem householderDisagreementBasis_def (n : ℕ) :
    householderDisagreementBasis n =
      let v : Fin (n + 1) → ℝ := Pi.single 0 1 + consensusUnitVec (Fin (n + 1))
      (-(1 - (1 + (Real.sqrt (n + 1 : ℝ))⁻¹)⁻¹ • vecMulVec v v)).submatrix id Fin.succ := rfl

/-- `Matrix.householderDisagreementBasis n` is an orthonormal disagreement basis for every `n`. -/
theorem isDisagreementBasis_householderDisagreementBasis (n : ℕ) :
    IsDisagreementBasis (householderDisagreementBasis n) := by
  set a : ℝ := (Real.sqrt (n + 1 : ℝ))⁻¹
  set r : Fin (n + 1) → ℝ := consensusUnitVec (Fin (n + 1))
  set v : Fin (n + 1) → ℝ := Pi.single 0 1 + r
  set c : ℝ := (1 + a)⁻¹
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := -(1 - c • vecMulVec v v)
  have ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hc_mul : c * (1 + a) = 1 := inv_mul_cancel₀ (by positivity)
  have her : Pi.single (0 : Fin (n + 1)) (1 : ℝ) ⬝ᵥ r = a := by simp [r, a]
  have hvv : v ⬝ᵥ v = 2 * (1 + a) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_single, Pi.single_eq_same,
      mul_one, dotProduct_comm r (Pi.single 0 1), her, consensusUnitVec_dotProduct_self]; ring
  have hve : v ⬝ᵥ Pi.single (0 : Fin (n + 1)) (1 : ℝ) = 1 + a := by
    rw [add_dotProduct, dotProduct_single, Pi.single_eq_same, mul_one,
      dotProduct_comm r (Pi.single 0 1), her, add_comm]
  have hU_symm : Uᵀ = U := by simp [U, transpose_vecMulVec]
  have hU_mul : U * U = 1 := by
    simp only [U, neg_mul_neg, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, hvv]
    have hcoeff : c * (c * (2 * (1 + a))) = c + c := by
      calc c * (c * (2 * (1 + a))) = 2 * c * (c * (1 + a)) := by ring
        _ = c + c := by rw [hc_mul]; ring
    rw [hcoeff, add_smul]; abel
  have hUtU : Uᵀ * U = 1 := by rwa [hU_symm]
  have hU_col0 : ∀ i, U i 0 = r i := fun i ↦ by
    have h0 : U *ᵥ Pi.single 0 1 = r := by
      rw [neg_mulVec, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hve, op_smul_eq_smul,
        smul_smul, hc_mul, one_smul]; simp only [v]; abel
    simpa [mulVec_single] using congrFun h0 i
  have hsub : householderDisagreementBasis n = U.submatrix id Fin.succ := rfl
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have h0j : (Uᵀ * U) 0 j.succ = 0 := by rw [hUtU, one_apply_ne (Fin.succ_ne_zero j).symm]
    have hsum : a * ∑ i, householderDisagreementBasis n i j = (Uᵀ * U) 0 j.succ := by
      rw [hsub, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [transpose_apply, hU_col0 i, submatrix_apply, id_eq]; simp [r, a]
    exact mul_left_cancel₀ ha_pos.ne' (by simpa [mul_zero] using hsum.trans h0j)
  · ext j k
    have hjk : (Uᵀ * U) j.succ k.succ = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
      rw [hUtU]; simp [Matrix.one_apply, Fin.succ_inj]
    simpa [hsub, Matrix.mul_apply] using hjk
  · ext i k
    have hik : (U * Uᵀ) i k = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i k := by
      rw [hU_symm, hU_mul]
    have hsplit : (U * Uᵀ) i k =
        r i * r k + (householderDisagreementBasis n * (householderDisagreementBasis n)ᵀ) i k := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [hsub, Matrix.mul_apply, hU_col0]
    rw [consensusProjMatrix_eq_one_sub_vecMulVec, Matrix.sub_apply, vecMulVec_apply]
    linarith [hik, hsplit]

/-- Existence of an orthonormal disagreement basis on `Fin N` for every `N ≥ 1`. -/
theorem exists_isDisagreementBasis_fin (N : ℕ) [NeZero N] :
    ∃ R : Matrix (Fin N) (Fin (N - 1)) ℝ, IsDisagreementBasis R := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact ⟨householderDisagreementBasis n, isDisagreementBasis_householderDisagreementBasis n⟩

omit [Fintype κ] [DecidableEq κ] in
/-- Existence of an orthonormal disagreement basis on any nonempty finite index type. -/
theorem exists_isDisagreementBasis [Nonempty ι] :
    ∃ R : Matrix ι (Fin (Fintype.card ι - 1)) ℝ, IsDisagreementBasis R := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨R₀, hR₀⟩ := exists_isDisagreementBasis_fin (Fintype.card ι)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨R₀.submatrix e id, fun j ↦ ?_, ?_, ?_⟩
  · simpa only [submatrix_apply, id_eq] using
      (e.sum_comp fun m ↦ R₀ m j).trans (hR₀.col_sum_eq_zero j)
  · ext j k
    have hjk := congrFun (congrFun hR₀.transpose_mul_self j) k
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq] at hjk ⊢
    exact (e.sum_comp fun m ↦ R₀ m j * R₀ m k).trans hjk
  · ext i₁ i₂
    have h12 := congrFun (congrFun hR₀.mul_transpose (e i₁)) (e i₂)
    simpa [Matrix.mul_apply, consensusProjMatrix_apply, Fintype.card_fin, e.apply_eq_iff_eq]
      using h12

end DisagreementBasis

/-! ### 3. Reduced Symmetric Matrices and Spectral Rayleigh Sandwiches -/

section SpectralRayleigh

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Largest eigenvalue `λ_max(S) = eigenvalues₀ 0` of a Hermitian real matrix. -/
@[expose] noncomputable def largestEigenvalue [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) : ℝ := hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩

theorem largestEigenvalue_def [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    largestEigenvalue hS = hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := rfl

/-- Second smallest eigenvalue `λ₂(S) = eigenvalues₀ (card ι - 2)` when `2 ≤ card ι`. -/
@[expose] noncomputable def secondSmallestEigenvalue {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) : ℝ := hS.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩

theorem secondSmallestEigenvalue_def {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) :
    secondSmallestEigenvalue hS hcard = hS.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ := rfl

theorem secondSmallestEigenvalue_le_largestEigenvalue [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (hcard : 2 ≤ Fintype.card ι) :
    secondSmallestEigenvalue hS hcard ≤ largestEigenvalue hS :=
  hS.eigenvalues₀_antitone (Fin.zero_le _)

private lemma eigenvectorBasis_dotProduct_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (k : α) :
    (hM.eigenvectorBasis k : α → ℝ) ⬝ᵥ ⇑(hM.eigenvectorBasis k) = 1 := by
  have h : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hM.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h; simpa [dotProduct, sq] using h

private lemma dotProduct_mulVec_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℝ) (d y : α → ℝ) :
    y ⬝ᵥ (((U : Matrix α α ℝ) * diagonal d * star (U : Matrix α α ℝ)) *ᵥ y) =
      ∑ k, d k * ((star (U : Matrix α α ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (U : Matrix α α ℝ)ᵀ = star (U : Matrix α α ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    hUs]
  simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

private lemma dotProduct_self_eq_sum_star_eigenvectorUnitary {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (y : α → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hM.eigenvectorUnitary : Matrix α α ℝ))ᵀ = hM.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) ⬝ᵥ
      (star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma dotProduct_mulVec_spectral {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (y : α → ℝ) :
    y ⬝ᵥ (M *ᵥ y) =
      ∑ k, hM.eigenvalues k * ((star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) k) ^ 2 := by
  have hspec : M = (hM.eigenvectorUnitary : Matrix α α ℝ) * diagonal hM.eigenvalues *
      star (hM.eigenvectorUnitary : Matrix α α ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem
  conv_lhs => rw [hspec]
  exact dotProduct_mulVec_unitary_diag hM.eigenvectorUnitary hM.eigenvalues y

private lemma exists_eigenvalues₀_eq_zero_of_mulVec_const [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hS1 : S *ᵥ (fun _ ↦ 1) = 0) :
    ∃ k : Fin (Fintype.card ι), hS.isHermitian.eigenvalues₀ k = 0 := by
  let hSh := hS.isHermitian
  let r := consensusUnitVec ι
  have hSr : S *ᵥ r = 0 := by
    simpa [r, consensusUnitVec_def, mulVec_smul] using
      congrArg ((Real.sqrt (Fintype.card ι))⁻¹ • ·) hS1
  have hq : ∑ i, hSh.eigenvalues i *
      ((star (hSh.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ r) i) ^ 2 = 0 := by
    rw [← dotProduct_mulVec_spectral hSh r, hSr, dotProduct_zero]
  by_contra hnz; push Not at hnz
  have hpos : ∀ i : ι, 0 < hSh.eigenvalues i := fun i ↦ by
    let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i
    exact lt_of_le_of_ne (hS.eigenvalues_nonneg i)
      (Ne.symm (by simpa [IsHermitian.eigenvalues] using hnz k))
  have hterm : ∀ i : ι, (star (hSh.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ r) i = 0 := fun i ↦ by
    have hge := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hS.eigenvalues_nonneg j) (sq_nonneg _)).mp hq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hge).resolve_left (hpos i).ne')
  have h01 : (0 : ℝ) = 1 := by
    simpa [hterm] using (dotProduct_self_eq_sum_star_eigenvectorUnitary hSh r).symm.trans
      consensusUnitVec_dotProduct_self
  norm_num at h01

private lemma eigenvalues₀_last_eq_zero_and_lt_pos [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hS1 : S *ᵥ (fun _ ↦ 1) = 0)
    (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j) :
    hS.isHermitian.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = 0 ∧
      ∀ k : Fin (Fintype.card ι), k.val < Fintype.card ι - 1 →
        0 < hS.isHermitian.eigenvalues₀ k := by
  let hSh := hS.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have heig (k : Fin (Fintype.card ι)) : hSh.eigenvalues (e k) = hSh.eigenvalues₀ k := by
    simp [e, IsHermitian.eigenvalues]
  let last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  obtain ⟨k₀, hk₀⟩ := exists_eigenvalues₀_eq_zero_of_mulVec_const hS hS1
  have hlast : hSh.eigenvalues₀ last = 0 := le_antisymm
    (hk₀ ▸ hSh.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k₀.isLt))
    (heig last ▸ hS.eigenvalues_nonneg (e last))
  refine ⟨hlast, fun k hk ↦ ?_⟩
  by_contra hle; push Not at hle
  have hk0 : hSh.eigenvalues₀ k = 0 := le_antisymm hle (heig k ▸ hS.eigenvalues_nonneg (e k))
  let v₁ : ι → ℝ := ⇑(hSh.eigenvectorBasis (e k))
  let v₂ : ι → ℝ := ⇑(hSh.eigenvectorBasis (e last))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hc₁ : ∀ i, v₁ i = v₁ i₀ := fun i ↦
    hker v₁ (by rw [hSh.mulVec_eigenvectorBasis, heig k, hk0, zero_smul]) i i₀
  have hc₂ : ∀ i, v₂ i = v₂ i₀ := fun i ↦
    hker v₂ (by rw [hSh.mulVec_eigenvectorBasis, heig last, hlast, zero_smul]) i i₀
  have h12 : v₁ ⬝ᵥ v₂ = 0 := by
    simpa [v₁, v₂, PiLp.inner_apply, dotProduct, mul_comm] using
      hSh.eigenvectorBasis.orthonormal.2 (e.injective.ne (Fin.ne_of_lt hk)).symm
  have hv1 : v₁ ⬝ᵥ v₁ = 1 := eigenvectorBasis_dotProduct_eq_one hSh (e k)
  have hv2 : v₂ ⬝ᵥ v₂ = 1 := eigenvectorBasis_dotProduct_eq_one hSh (e last)
  have hmul : (Fintype.card ι : ℝ) * v₁ i₀ * v₂ i₀ = 0 := by
    simpa [dotProduct, hc₁, hc₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      using h12
  have hsq1 : (Fintype.card ι : ℝ) * (v₁ i₀ * v₁ i₀) = 1 := by
    simpa [dotProduct, hc₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hv1
  have hsq2 : (Fintype.card ι : ℝ) * (v₂ i₀ * v₂ i₀) = 1 := by
    simpa [dotProduct, hc₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hv2
  rcases mul_eq_zero.mp hmul with h1 | h0
  · exact (mul_eq_zero.mp h1).elim (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (fun h0 ↦ by simp [h0] at hsq1)
  · simp [h0] at hsq2

/-- On a domain with `2 ≤ card ι`, any PSD matrix with constant kernel satisfies
`0 < secondSmallestEigenvalue`. -/
theorem secondSmallestEigenvalue_pos [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS1 : S *ᵥ (fun _ ↦ 1) = 0) (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j)
    (hcard : 2 ≤ Fintype.card ι) :
    0 < secondSmallestEigenvalue hS.isHermitian hcard :=
  (eigenvalues₀_last_eq_zero_and_lt_pos hS hS1 hker).2 ⟨Fintype.card ι - 2, by omega⟩
    (show Fintype.card ι - 2 < Fintype.card ι - 1 by omega)

private lemma rayleigh_sandwich_of_sum_eq_zero [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hS1 : S *ᵥ (fun _ ↦ 1) = 0)
    (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j) (hcard : 2 ≤ Fintype.card ι)
    {y : ι → ℝ} (hy : ∑ i, y i = 0) :
    secondSmallestEigenvalue hS.isHermitian hcard * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y) ∧
      y ⬝ᵥ (S *ᵥ y) ≤ largestEigenvalue hS.isHermitian * (y ⬝ᵥ y) := by
  let hSh := hS.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hlast := (eigenvalues₀_last_eq_zero_and_lt_pos hS hS1 hker).1
  rw [dotProduct_self_eq_sum_star_eigenvectorUnitary hSh y,
    dotProduct_mulVec_spectral hSh y, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun i _ ↦ ?_
  · by_cases hi : hSh.eigenvalues i = 0
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hconst := hker _ (by rw [hSh.mulVec_eigenvectorBasis, hi, zero_smul])
      have hc0 : (star (hSh.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) i = 0 := by
        simp only [mulVec, dotProduct]
        calc ∑ j, (star (hSh.eigenvectorUnitary : Matrix ι ι ℝ) i j) * y j
            = ∑ j, hSh.eigenvectorBasis i j * y j := by simp
          _ = hSh.eigenvectorBasis i i₀ * ∑ j, y j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hconst j i₀]
          _ = 0 := by rw [hy, mul_zero]
      simp [hi, hc0]
    · have hklt : (e.symm i).val < Fintype.card ι - 1 := by
        by_contra hge
        have heq : e.symm i = ⟨Fintype.card ι - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
          Fin.ext (le_antisymm (Nat.le_sub_one_of_lt (e.symm i).isLt) (le_of_not_gt hge))
        apply hi; change hSh.eigenvalues₀ (e.symm i) = 0; rwa [heq]
      have hle : secondSmallestEigenvalue hSh hcard ≤ hSh.eigenvalues i :=
        hSh.eigenvalues₀_antitone (Fin.le_def.mpr (show (e.symm i).val ≤ Fintype.card ι - 2 by
          omega))
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (hSh.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)

section ReducedMatrix

omit [DecidableEq ι] in
theorem isHermitian_reducedMatrix {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (R : Matrix ι κ ℝ) :
    (Rᵀ * S * R).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul R hS

omit [DecidableEq ι] in
private lemma dotProduct_reducedMatrix_eq [Fintype κ] (A : Matrix ι ι ℝ) (R : Matrix ι κ ℝ)
    (w : κ → ℝ) : w ⬝ᵥ ((Rᵀ * A * R) *ᵥ w) = (R *ᵥ w) ⬝ᵥ (A *ᵥ (R *ᵥ w)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose]

omit [DecidableEq ι] in
theorem dotProduct_reducedMatrix_nonneg [Fintype κ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (R : Matrix ι κ ℝ) (w : κ → ℝ) : 0 ≤ w ⬝ᵥ ((Rᵀ * S * R) *ᵥ w) := by
  rw [dotProduct_reducedMatrix_eq]
  simpa [star_trivial] using hS.dotProduct_mulVec_nonneg (R *ᵥ w)

variable [Fintype κ] [DecidableEq κ]

/-- Two-sided Rayleigh sandwich for `Rᵀ * S * R`. -/
theorem reducedMatrix_rayleigh_sandwich [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS1 : S *ᵥ (fun _ ↦ 1) = 0) (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j)
    (hcard : 2 ≤ Fintype.card ι) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) (w : κ → ℝ) :
    secondSmallestEigenvalue hS.isHermitian hcard * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((Rᵀ * S * R) *ᵥ w) ∧
      w ⬝ᵥ ((Rᵀ * S * R) *ᵥ w) ≤ largestEigenvalue hS.isHermitian * (w ⬝ᵥ w) := by
  have hsum : ∑ i, (R *ᵥ w) i = 0 := by
    calc ∑ i, (R *ᵥ w) i = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (R *ᵥ w) := by simp [dotProduct]
      _ = (Rᵀ *ᵥ fun _ ↦ 1) ⬝ᵥ w := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = 0 := by rw [hR.transpose_mulVec_const, zero_dotProduct]
  rw [dotProduct_reducedMatrix_eq, ← hR.dotProduct_mulVec_self w]
  exact rayleigh_sandwich_of_sum_eq_zero hS hS1 hker hcard hsum

/-- `Rᵀ * S * R` is positive definite for any disagreement basis `R` and PSD `S` with constant
kernel. -/
theorem posDef_reducedMatrix {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS1 : S *ᵥ (fun _ ↦ 1) = 0) (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j)
    {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) : (Rᵀ * S * R).PosDef := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_reducedMatrix hS.isHermitian R) fun w hw ↦ ?_
    have hww : 0 < w ⬝ᵥ w := lt_of_le_of_ne' (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (mt dotProduct_self_eq_zero.mp hw)
    simpa [star_trivial] using (mul_pos (secondSmallestEigenvalue_pos hS hS1 hker hcard)
      hww).trans_le (reducedMatrix_rayleigh_sandwich hS hS1 hker hcard hR w).1
  · have he : IsEmpty κ := isEmpty_of_isDisagreementBasis_of_card_le_one hR (by omega)
    exact ⟨Matrix.ext fun i _ ↦ isEmptyElim i,
      fun _ hx ↦ (hx (Finsupp.ext fun i ↦ isEmptyElim i)).elim⟩

/-- `(Rᵀ * S * R)⁻¹` is positive definite. -/
theorem posDef_inv_reducedMatrix {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS1 : S *ᵥ (fun _ ↦ 1) = 0) (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j)
    {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) : (Rᵀ * S * R)⁻¹.PosDef :=
  (posDef_reducedMatrix hS hS1 hker hR).inv

private lemma unitary_diag_inv_mul {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (U : Matrix.unitaryGroup α ℝ) (d : α → ℝ)
    (hM : M = (U : Matrix α α ℝ) * diagonal d * star (U : Matrix α α ℝ)) (hd : ∀ i, d i ≠ 0) :
    M⁻¹ = (U : Matrix α α ℝ) * diagonal (fun i ↦ (d i)⁻¹) * star (U : Matrix α α ℝ) := by
  refine Matrix.inv_eq_left_inv ?_
  have hdiag : diagonal (fun i ↦ (d i)⁻¹) * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]
    exact (congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (hd i))).trans diagonal_one
  have hsu : star (U : Matrix α α ℝ) * (U : Matrix α α ℝ) = 1 := Unitary.coe_star_mul_self U
  have hus : (U : Matrix α α ℝ) * star (U : Matrix α α ℝ) = 1 := Unitary.coe_mul_star_self U
  rw [hM]
  calc ((U : Matrix α α ℝ) * diagonal (fun i ↦ (d i)⁻¹) * star (U : Matrix α α ℝ)) *
        ((U : Matrix α α ℝ) * diagonal d * star (U : Matrix α α ℝ))
      = (U : Matrix α α ℝ) * diagonal (fun i ↦ (d i)⁻¹) *
          (star (U : Matrix α α ℝ) * (U : Matrix α α ℝ)) * diagonal d *
          star (U : Matrix α α ℝ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix α α ℝ) * (diagonal (fun i ↦ (d i)⁻¹) * diagonal d) *
          star (U : Matrix α α ℝ) := by simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, hus]

private lemma posDef_inv_rayleigh_sandwich {M : Matrix κ κ ℝ} (hM : M.PosDef) {a b : ℝ}
    (ha : 0 < a)
    (hsand : ∀ v : κ → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ b * (v ⬝ᵥ v))
    (w : κ → ℝ) :
    b⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M⁻¹ *ᵥ w) ∧ w ⬝ᵥ (M⁻¹ *ᵥ w) ≤ a⁻¹ * (w ⬝ᵥ w) := by
  let hMh := hM.isHermitian
  have hμ_bounds : ∀ k, a ≤ hMh.eigenvalues k ∧ hMh.eigenvalues k ≤ b := fun k ↦ by
    have hbn := eigenvectorBasis_dotProduct_eq_one hMh k
    have hdot : (hMh.eigenvectorBasis k : κ → ℝ) ⬝ᵥ (M *ᵥ ⇑(hMh.eigenvectorBasis k)) =
        hMh.eigenvalues k := by
      rw [hMh.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hbn, mul_one]
    simpa [hbn, hdot] using hsand ⇑(hMh.eigenvectorBasis k)
  have hspec : M = (hMh.eigenvectorUnitary : Matrix κ κ ℝ) * diagonal hMh.eigenvalues *
      star (hMh.eigenvectorUnitary : Matrix κ κ ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hMh.spectral_theorem
  have hMinv := unitary_diag_inv_mul hMh.eigenvectorUnitary hMh.eigenvalues hspec
    fun k ↦ (ha.trans_le (hμ_bounds k).1).ne'
  have hq : w ⬝ᵥ (M⁻¹ *ᵥ w) = ∑ k, (hMh.eigenvalues k)⁻¹ *
      ((star (hMh.eigenvectorUnitary : Matrix κ κ ℝ) *ᵥ w) k) ^ 2 := by
    conv_lhs => rw [hMinv]
    exact dotProduct_mulVec_unitary_diag hMh.eigenvectorUnitary _ w
  rw [dotProduct_self_eq_sum_star_eigenvectorUnitary hMh w, hq, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  · exact (inv_le_inv₀ (ha.trans_le ((hμ_bounds k).1.trans (hμ_bounds k).2))
      (ha.trans_le (hμ_bounds k).1)).mpr (hμ_bounds k).2
  · exact (inv_le_inv₀ (ha.trans_le (hμ_bounds k).1) ha).mpr (hμ_bounds k).1

/-- Two-sided Rayleigh sandwich for `(Rᵀ * S * R)⁻¹`. -/
theorem inv_reducedMatrix_rayleigh_sandwich [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS1 : S *ᵥ (fun _ ↦ 1) = 0) (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j)
    (hcard : 2 ≤ Fintype.card ι) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) (w : κ → ℝ) :
    (largestEigenvalue hS.isHermitian)⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((Rᵀ * S * R)⁻¹ *ᵥ w) ∧
      w ⬝ᵥ ((Rᵀ * S * R)⁻¹ *ᵥ w) ≤
        (secondSmallestEigenvalue hS.isHermitian hcard)⁻¹ * (w ⬝ᵥ w) :=
  posDef_inv_rayleigh_sandwich (posDef_reducedMatrix hS hS1 hker hR)
    (secondSmallestEigenvalue_pos hS hS1 hker hcard)
    (reducedMatrix_rayleigh_sandwich hS hS1 hker hcard hR) w

end ReducedMatrix

end SpectralRayleigh

/-! ### 4. Multi-Dimensional `PiLp 2` Kronecker Lifts and Coordinate Calculus -/

section KroneckerLift

variable {E ι ι' ι'' κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section KronMap

variable [Fintype ι]

/-- Kronecker lift `A ⊗ I_E : PiLp 2 (ι → E) →ₗ[ℝ] PiLp 2 (ι' → E)`. -/
@[expose] def kronIdMap (A : Matrix ι' ι ℝ) :
    (PiLp 2 fun _ : ι ↦ E) →ₗ[ℝ] (PiLp 2 fun _ : ι' ↦ E) where
  toFun x := WithLp.toLp 2 fun i' ↦ ∑ j, A i' j • x j
  map_add' _ _ := by ext i'; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext i'; simp [smul_smul, mul_comm c, Finset.smul_sum]

@[simp, grind =] theorem kronIdMap_apply (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι ↦ E)
    (i' : ι') : kronIdMap A x i' = ∑ j, A i' j • x j := rfl

@[simp] theorem kronIdMap_id [DecidableEq ι] :
    kronIdMap (E := E) (1 : Matrix ι ι ℝ) = LinearMap.id := by ext x i; simp [Matrix.one_apply]

@[simp] theorem kronIdMap_zero : kronIdMap (E := E) (0 : Matrix ι' ι ℝ) = 0 := by ext x i'; simp

theorem kronIdMap_add (A B : Matrix ι' ι ℝ) :
    kronIdMap (E := E) (A + B) = kronIdMap A + kronIdMap B := by
  ext x i'; simp [add_smul, Finset.sum_add_distrib]

theorem kronIdMap_sub (A B : Matrix ι' ι ℝ) :
    kronIdMap (E := E) (A - B) = kronIdMap A - kronIdMap B := by
  ext x i'; simp [sub_smul, Finset.sum_sub_distrib]

@[simp] theorem kronIdMap_neg (A : Matrix ι' ι ℝ) :
    kronIdMap (E := E) (-A) = -kronIdMap A := by ext x i'; simp [neg_smul]

@[simp] theorem kronIdMap_smul (c : ℝ) (A : Matrix ι' ι ℝ) :
    kronIdMap (E := E) (c • A) = c • kronIdMap A := by
  ext x i'; simp [smul_smul, Finset.smul_sum]

theorem kronIdMap_mul [Fintype ι'] (A : Matrix ι'' ι' ℝ) (B : Matrix ι' ι ℝ) :
    kronIdMap (E := E) (A * B) = (kronIdMap A).comp (kronIdMap B) := by
  ext x i''
  simp only [kronIdMap_apply, Matrix.mul_apply, LinearMap.comp_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]

theorem kronIdMap_transpose_mulVec [Fintype ι'] (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    kronIdMap Aᵀ (kronIdMap A x) = kronIdMap (Aᵀ * A) x := by
  rw [kronIdMap_mul, LinearMap.comp_apply]

/-- Continuous linear map version `Matrix.kronIdCLM` of `Matrix.kronIdMap`. -/
noncomputable def kronIdCLM [Fintype ι'] (A : Matrix ι' ι ℝ) :
    (PiLp 2 fun _ : ι ↦ E) →L[ℝ] (PiLp 2 fun _ : ι' ↦ E) :=
  (kronIdMap A).mkContinuous (Real.sqrt (∑ i', ∑ j, A i' j ^ 2)) fun x ↦ by
    have hsq : ‖kronIdMap A x‖ ^ 2 ≤ (∑ i', ∑ j, A i' j ^ 2) * ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
      refine Finset.sum_le_sum fun i' _ ↦ ?_
      have hle : ‖kronIdMap A x i'‖ ≤ ∑ j, |A i' j| * ‖x j‖ := by
        simpa [kronIdMap_apply, norm_smul] using norm_sum_le Finset.univ fun j ↦ A i' j • x j
      calc ‖kronIdMap A x i'‖ ^ 2 ≤ (∑ j, |A i' j| * ‖x j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ ≤ (∑ j, |A i' j| ^ 2) * (∑ j, ‖x j‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ j, A i' j ^ 2) * ‖x‖ ^ 2 := by simp [sq_abs, PiLp.norm_sq_eq_of_L2]
    have hnn : 0 ≤ ∑ i' : ι', ∑ j : ι, A i' j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hnn]; exact hsq)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

@[simp] theorem coe_kronIdCLM [Fintype ι'] (A : Matrix ι' ι ℝ) :
    (kronIdCLM (E := E) A : (PiLp 2 fun _ : ι ↦ E) →ₗ[ℝ] (PiLp 2 fun _ : ι' ↦ E)) =
      kronIdMap A := by rfl

theorem kronIdCLM_apply [Fintype ι'] (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    kronIdCLM A x = kronIdMap A x := by rfl

theorem inner_kronIdMap_left [Fintype ι'] (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι ↦ E)
    (y : PiLp 2 fun _ : ι' ↦ E) : ⟪kronIdMap A x, y⟫_ℝ = ⟪x, kronIdMap Aᵀ y⟫_ℝ := by
  simp only [PiLp.inner_apply, kronIdMap_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, transpose_apply]; rw [Finset.sum_comm]

theorem inner_kronIdMap_right [Fintype ι'] (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι' ↦ E)
    (y : PiLp 2 fun _ : ι ↦ E) : ⟪x, kronIdMap A y⟫_ℝ = ⟪kronIdMap Aᵀ x, y⟫_ℝ := by
  rw [real_inner_comm, inner_kronIdMap_left, real_inner_comm]

theorem inner_kronIdMap_symm_part (A : Matrix ι ι ℝ) (w : PiLp 2 fun _ : ι ↦ E) :
    ⟪w, kronIdMap ((2 : ℝ)⁻¹ • (A + Aᵀ)) w⟫_ℝ = ⟪w, kronIdMap A w⟫_ℝ := by
  have hT : ⟪w, kronIdMap Aᵀ w⟫_ℝ = ⟪w, kronIdMap A w⟫_ℝ := by
    rw [← inner_kronIdMap_left, real_inner_comm]
  simp only [kronIdMap_smul, kronIdMap_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, hT]; ring

theorem norm_kronIdMap_sq_eq_inner [Fintype ι'] (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap A x‖ ^ 2 = ⟪x, kronIdMap (Aᵀ * A) x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_kronIdMap_left, kronIdMap_transpose_mulVec]

/-- Every positive semidefinite real matrix lifts to a positive semidefinite quadratic form on
`PiLp 2 fun _ : ι ↦ E` for any real inner product space `E`. -/
theorem PosSemidef.inner_kronIdMap_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x : PiLp 2 fun _ : ι ↦ E) : 0 ≤ ⟪x, kronIdMap M x⟫_ℝ := by
  classical
  let hMh := hM.isHermitian
  let U : Matrix ι ι ℝ := hMh.eigenvectorUnitary
  have hspec : M = U * diagonal hMh.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using hMh.spectral_theorem
  rw [hspec, kronIdMap_mul, kronIdMap_mul, LinearMap.comp_apply, LinearMap.comp_apply,
    inner_kronIdMap_right, PiLp.inner_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hdiag : (kronIdMap (diagonal hMh.eigenvalues) (kronIdMap Uᵀ x)) k =
      hMh.eigenvalues k • (kronIdMap Uᵀ x) k := by simp [kronIdMap_apply, diagonal_apply]
  rw [hdiag, inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_nonneg (hM.eigenvalues_nonneg k) (sq_nonneg _)

/-- Operator-norm bound `‖kronIdMap A x‖ ≤ c * ‖x‖` when `(c ^ 2 • 1 - Aᵀ * A).PosSemidef`. -/
theorem norm_kronIdMap_le_of_mul_transpose [Fintype ι'] [DecidableEq ι] {A : Matrix ι' ι ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : (c ^ 2 • 1 - Aᵀ * A).PosSemidef) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap A x‖ ≤ c * ‖x‖ := by
  have hnonneg := hA.inner_kronIdMap_nonneg x
  rw [kronIdMap_sub, kronIdMap_smul, kronIdMap_id, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    ← norm_kronIdMap_sq_eq_inner] at hnonneg
  exact le_of_sq_le_sq (by rw [mul_pow]; linarith) (mul_nonneg hc (norm_nonneg _))

private lemma posSemidef_sq_sub_mul_self [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {b : ℝ} (hb : ∀ i, (hM.eigenvalues i) ^ 2 ≤ b ^ 2) : (b ^ 2 • 1 - Mᵀ * M).PosSemidef := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hus : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hMM : Mᵀ * M = U * diagonal (fun i ↦ (hM.eigenvalues i) ^ 2) * star U := by
    rw [hM.isSymm]; conv_lhs => rw [hspec]
    calc (U * diagonal hM.eigenvalues * star U) * (U * diagonal hM.eigenvalues * star U)
        = U * diagonal hM.eigenvalues * (star U * U) * diagonal hM.eigenvalues * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal hM.eigenvalues * diagonal hM.eigenvalues) * star U := by
          simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (hM.eigenvalues i) ^ 2) * star U := by
          rw [diagonal_mul_diagonal]; simp [sq]
  have hdiag : b ^ 2 • (1 : Matrix ι ι ℝ) = U * diagonal (fun _ ↦ b ^ 2) * star U := by
    calc b ^ 2 • (1 : Matrix ι ι ℝ) = U * (b ^ 2 • (1 : Matrix ι ι ℝ)) * star U := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hus]
      _ = U * diagonal (fun _ ↦ b ^ 2) * star U := by
          simp [← diagonal_one, ← diagonal_smul, Pi.smul_def]
  rw [hMM, hdiag, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  exact (IsUnit.posSemidef_star_right_conjugate_iff (U := U) Unitary.isUnit_coe).mpr
    (posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (hb i))

/-- Operator-norm bound `‖kronIdMap S x‖ ≤ λ_max(S) * ‖x‖` for symmetric PSD `S`. -/
theorem norm_kronIdMap_le_largestEigenvalue_mul_norm [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap S x‖ ≤ largestEigenvalue hS.isHermitian * ‖x‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmax : 0 ≤ largestEigenvalue hS.isHermitian :=
    (hS.eigenvalues_nonneg i₀).trans (hS.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))
  exact norm_kronIdMap_le_of_mul_transpose hmax
    (posSemidef_sq_sub_mul_self hS.isHermitian fun i ↦ pow_le_pow_left₀ (hS.eigenvalues_nonneg i)
      (hS.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)) 2) x

/-- `kronIdMap R` is an isometry for every orthonormal disagreement basis `R`. -/
theorem norm_kronIdMap_eq_of_isDisagreementBasis [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) (w : PiLp 2 fun _ : κ ↦ E) :
    ‖kronIdMap R w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_kronIdMap_sq_eq_inner,
    hR.transpose_mul_self, kronIdMap_id, LinearMap.id_apply, real_inner_self_eq_norm_sq]

end KronMap

section ConsensusCoordinates

variable [Fintype ι]

private lemma sum_consensusUnitVec_sq_le_one : ∑ i : ι, consensusUnitVec ι i ^ 2 ≤ 1 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ => simpa [dotProduct, sq] using (consensusUnitVec_dotProduct_self (ι := ι)).le

/-- Consensus coordinate map `rᵀ ⊗ I_E : PiLp 2 (ι → E) →L[ℝ] E`. -/
noncomputable def consensusCoord : (PiLp 2 fun _ : ι ↦ E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∑ i, consensusUnitVec ι i • y i
      map_add' := fun _ _ ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c _ ↦ by simp [smul_smul, mul_comm c, Finset.smul_sum] }
    1 fun y ↦ by
      have hle : ‖∑ i, consensusUnitVec ι i • y i‖ ≤ ∑ i, |consensusUnitVec ι i| * ‖y i‖ := by
        simpa [norm_smul] using norm_sum_le Finset.univ fun i ↦ consensusUnitVec ι i • y i
      have hsq : ‖∑ i, consensusUnitVec ι i • y i‖ ^ 2 ≤ ‖y‖ ^ 2 :=
        calc ‖∑ i, consensusUnitVec ι i • y i‖ ^ 2
            ≤ (∑ i, |consensusUnitVec ι i| * ‖y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ ≤ (∑ i, |consensusUnitVec ι i| ^ 2) * (∑ i, ‖y i‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ ≤ 1 * ‖y‖ ^ 2 := by
              simp only [sq_abs, PiLp.norm_sq_eq_of_L2]
              exact mul_le_mul_of_nonneg_right sum_consensusUnitVec_sq_le_one
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = ‖y‖ ^ 2 := one_mul _
      simpa using le_of_sq_le_sq hsq (norm_nonneg y)

@[simp, grind =] theorem consensusCoord_apply (y : PiLp 2 fun _ : ι ↦ E) :
    consensusCoord y = ∑ i, consensusUnitVec ι i • y i := by rfl

theorem norm_consensusCoord_le (y : PiLp 2 fun _ : ι ↦ E) : ‖consensusCoord y‖ ≤ ‖y‖ :=
  (consensusCoord (E := E) (ι := ι)).le_opNorm y |>.trans
    (mul_le_of_le_one_left (norm_nonneg y) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Consensus embedding `r ⊗ I_E : E →L[ℝ] PiLp 2 (ι → E)`. -/
noncomputable def consensusEmbed : E →L[ℝ] (PiLp 2 fun _ : ι ↦ E) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ consensusUnitVec ι i • z
      map_add' := fun _ _ ↦ by ext i; simp [smul_add]
      map_smul' := fun c _ ↦ by ext i; simp [smul_smul, mul_comm c] }
    1 fun z ↦ by
      have hsq : ‖WithLp.toLp 2 (fun i : ι ↦ consensusUnitVec ι i • z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
        simpa using mul_le_mul_of_nonneg_right (sum_consensusUnitVec_sq_le_one (ι := ι))
          (sq_nonneg ‖z‖)
      simpa using le_of_sq_le_sq hsq (norm_nonneg z)

@[simp, grind =] theorem consensusEmbed_apply (z : E) (i : ι) :
    (consensusEmbed (ι := ι) z) i = consensusUnitVec ι i • z := by rfl

theorem inner_consensusEmbed_left (z : E) (y : PiLp 2 fun _ : ι ↦ E) :
    ⟪consensusEmbed z, y⟫_ℝ = ⟪z, consensusCoord y⟫_ℝ := by
  simp [PiLp.inner_apply, inner_sum, real_inner_smul_left, real_inner_smul_right]

theorem inner_consensusEmbed_right (y : PiLp 2 fun _ : ι ↦ E) (z : E) :
    ⟪y, consensusEmbed z⟫_ℝ = ⟪consensusCoord y, z⟫_ℝ := by
  rw [real_inner_comm, inner_consensusEmbed_left, real_inner_comm]

theorem consensusCoord_consensusEmbed [Nonempty ι] (z : E) :
    consensusCoord (consensusEmbed (ι := ι) z) = z := by
  have hsum : ∑ i : ι, consensusUnitVec ι i * consensusUnitVec ι i = 1 :=
    consensusUnitVec_dotProduct_self (ι := ι)
  simp only [consensusCoord_apply, consensusEmbed_apply, smul_smul, ← Finset.sum_smul, hsum,
    one_smul]

theorem norm_consensusEmbed [Nonempty ι] (z : E) : ‖consensusEmbed (ι := ι) z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp only [consensusEmbed_apply, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.sum_mul]
  have hrr : ∑ i : ι, consensusUnitVec ι i ^ 2 = 1 := by
    simpa [dotProduct, sq] using consensusUnitVec_dotProduct_self (ι := ι)
  rw [hrr, one_mul]

/-- Disagreement coordinate map `Rᵀ ⊗ I_E`. -/
@[expose] noncomputable def disagreementCoord [Fintype κ] (R : Matrix ι κ ℝ) :
    (PiLp 2 fun _ : ι ↦ E) →L[ℝ] (PiLp 2 fun _ : κ ↦ E) := kronIdCLM Rᵀ

theorem disagreementCoord_def [Fintype κ] (R : Matrix ι κ ℝ) :
    disagreementCoord (E := E) R = kronIdCLM Rᵀ := rfl

@[simp, grind =] theorem disagreementCoord_apply [Fintype κ] (R : Matrix ι κ ℝ)
    (y : PiLp 2 fun _ : ι ↦ E) (j : κ) : disagreementCoord R y j = ∑ i, R i j • y i := by rfl

namespace IsDisagreementBasis

variable [Fintype κ] [DecidableEq ι] [DecidableEq κ] {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
include hR

theorem disagreementCoord_consensusEmbed (z : E) :
    disagreementCoord R (consensusEmbed z) = 0 := by
  ext j
  have hsum : ∑ i, R i j * consensusUnitVec ι i = 0 := by
    simpa [dotProduct, mul_comm] using hR.dotProduct_consensusUnitVec_col j
  simp only [disagreementCoord_apply, consensusEmbed_apply, smul_smul, ← Finset.sum_smul,
    PiLp.zero_apply]; rw [hsum, zero_smul]

theorem consensusCoord_kronIdMap (w : PiLp 2 fun _ : κ ↦ E) :
    consensusCoord (kronIdMap R w) = 0 := by
  rw [← @inner_self_eq_zero ℝ, ← inner_consensusEmbed_right, inner_kronIdMap_left]
  change ⟪w, disagreementCoord R (consensusEmbed (consensusCoord (kronIdMap R w)))⟫_ℝ = 0
  rw [hR.disagreementCoord_consensusEmbed, inner_zero_right]

@[simp] theorem disagreementCoord_kronIdMap (w : PiLp 2 fun _ : κ ↦ E) :
    disagreementCoord R (kronIdMap R w) = w := by
  change kronIdMap Rᵀ (kronIdMap R w) = w
  rw [kronIdMap_transpose_mulVec, hR.transpose_mul_self, kronIdMap_id, LinearMap.id_apply]

theorem kronIdMap_disagreementCoord (y : PiLp 2 fun _ : ι ↦ E) :
    kronIdMap R (disagreementCoord R y) = kronIdMap (consensusProjMatrix ι) y := by
  change kronIdMap R (kronIdMap Rᵀ y) = kronIdMap (consensusProjMatrix ι) y
  rw [← LinearMap.comp_apply, ← kronIdMap_mul, hR.mul_transpose]

/-- Orthogonal consensus-disagreement decomposition in `PiLp 2 fun _ : ι ↦ E`. -/
theorem eq_consensusEmbed_add (y : PiLp 2 fun _ : ι ↦ E) :
    y = consensusEmbed (consensusCoord y) + kronIdMap R (disagreementCoord R y) := by
  rw [hR.kronIdMap_disagreementCoord, consensusProjMatrix_eq_one_sub_vecMulVec, kronIdMap_sub,
    kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, consensusEmbed_apply, kronIdMap_apply,
    vecMulVec_apply, consensusCoord_apply]
  have hce : consensusUnitVec ι i • ∑ j, consensusUnitVec ι j • y j =
      ∑ j, (consensusUnitVec ι i * consensusUnitVec ι j) • y j := by
    simp [Finset.smul_sum, smul_smul]
  rw [hce]; abel

/-- Pythagorean identity `‖y‖ ^ 2 = ‖consensusCoord y‖ ^ 2 + ‖disagreementCoord R y‖ ^ 2`. -/
theorem norm_sq_eq_consensusCoord_add_disagreementCoord (y : PiLp 2 fun _ : ι ↦ E) :
    ‖y‖ ^ 2 = ‖consensusCoord y‖ ^ 2 + ‖disagreementCoord R y‖ ^ 2 := by
  have horth : ⟪consensusEmbed (consensusCoord y), kronIdMap R (disagreementCoord R y)⟫_ℝ = 0 := by
    rw [inner_consensusEmbed_left, hR.consensusCoord_kronIdMap, inner_zero_right]
  conv_lhs => rw [hR.eq_consensusEmbed_add y]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_kronIdMap_eq_of_isDisagreementBasis hR]
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [consensusCoord_apply]
  | inr _ => rw [norm_consensusEmbed]

theorem disagreementCoord_sub_replicate (y : PiLp 2 fun _ : ι ↦ E) (z : E) :
    disagreementCoord R (y - WithLp.toLp 2 fun _ : ι ↦ z) = disagreementCoord R y := by
  rw [map_sub]
  have h0 : disagreementCoord R (WithLp.toLp 2 fun _ : ι ↦ z) = 0 := by
    ext j; simp [← Finset.sum_smul, hR.col_sum_eq_zero j]
  rw [h0, sub_zero]

theorem disagreementCoord_sub_consensusEmbed (y : PiLp 2 fun _ : ι ↦ E) (z : E) :
    disagreementCoord R (y - consensusEmbed z) = disagreementCoord R y := by
  rw [map_sub, hR.disagreementCoord_consensusEmbed, sub_zero]

end IsDisagreementBasis

/-- Contraction bound `‖kronIdMap Rᵀ y‖ ≤ ‖y‖` for any orthonormal disagreement basis `R`. -/
theorem norm_kronIdMap_transpose_le [Fintype κ] [DecidableEq ι] [DecidableEq κ] {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) (y : PiLp 2 fun _ : ι ↦ E) : ‖kronIdMap Rᵀ y‖ ≤ ‖y‖ := by
  have hsq : ‖kronIdMap Rᵀ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hpyth := hR.norm_sq_eq_consensusCoord_add_disagreementCoord y
    have hdc : ‖disagreementCoord R y‖ ^ 2 = ‖kronIdMap Rᵀ y‖ ^ 2 := rfl
    linarith [sq_nonneg ‖consensusCoord y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg y)

end ConsensusCoordinates

section LiftedRayleigh

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
private lemma kronIdMap_sandwich_of_dotProduct_bounds {M : Matrix κ κ ℝ} (hM : M.IsHermitian)
    {a b : ℝ} (hsand : ∀ v : κ → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ b * (v ⬝ᵥ v))
    (w : PiLp 2 fun _ : κ ↦ E) :
    a * ‖w‖ ^ 2 ≤ ⟪w, kronIdMap M w⟫_ℝ ∧ ⟪w, kronIdMap M w⟫_ℝ ≤ b * ‖w‖ ^ 2 := by
  classical
  have hlo : (M - a • 1).PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg (hM.sub (isHermitian_one.smul (IsSelfAdjoint.all a)))
      fun v ↦ by
        simpa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, sub_nonneg] using (hsand v).1
  have hhi : (b • 1 - M).PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_one.smul (IsSelfAdjoint.all b)).sub hM)
      fun v ↦ by
        simpa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, sub_nonneg] using (hsand v).2
  have h1 := hlo.inner_kronIdMap_nonneg w
  have h2 := hhi.inner_kronIdMap_nonneg w
  simp only [kronIdMap_sub, kronIdMap_smul, kronIdMap_id, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, sub_nonneg] at h1 h2
  exact ⟨h1, h2⟩

/-- Lifted Rayleigh sandwich on `PiLp 2 fun _ : κ ↦ E` for `Rᵀ * S * R`. -/
theorem kronIdMap_rayleigh_sandwich [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS1 : S *ᵥ (fun _ ↦ 1) = 0) (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j)
    (hcard : 2 ≤ Fintype.card ι) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    (w : PiLp 2 fun _ : κ ↦ E) :
    secondSmallestEigenvalue hS.isHermitian hcard * ‖w‖ ^ 2 ≤
        ⟪w, kronIdMap (Rᵀ * S * R) w⟫_ℝ ∧
      ⟪w, kronIdMap (Rᵀ * S * R) w⟫_ℝ ≤ largestEigenvalue hS.isHermitian * ‖w‖ ^ 2 :=
  kronIdMap_sandwich_of_dotProduct_bounds (isHermitian_reducedMatrix hS.isHermitian R)
    (reducedMatrix_rayleigh_sandwich hS hS1 hker hcard hR) w

/-- Lifted inverse Rayleigh sandwich on `PiLp 2 fun _ : κ ↦ E` for `(Rᵀ * S * R)⁻¹`. -/
theorem kronIdMap_inv_rayleigh_sandwich [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS1 : S *ᵥ (fun _ ↦ 1) = 0) (hker : ∀ x, S *ᵥ x = 0 → ∀ i j, x i = x j)
    (hcard : 2 ≤ Fintype.card ι) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    (w : PiLp 2 fun _ : κ ↦ E) :
    (largestEigenvalue hS.isHermitian)⁻¹ * ‖w‖ ^ 2 ≤
        ⟪w, kronIdMap (Rᵀ * S * R)⁻¹ w⟫_ℝ ∧
      ⟪w, kronIdMap (Rᵀ * S * R)⁻¹ w⟫_ℝ ≤
        (secondSmallestEigenvalue hS.isHermitian hcard)⁻¹ * ‖w‖ ^ 2 :=
  kronIdMap_sandwich_of_dotProduct_bounds (posDef_inv_reducedMatrix hS hS1 hker hR).isHermitian
    (inv_reducedMatrix_rayleigh_sandwich hS hS1 hker hcard hR) w

/-- Operator-norm bound `‖kronIdMap (Rᵀ * S * R) w‖ ≤ λ_max(S) * ‖w‖`. -/
theorem norm_kronIdMap_reducedMatrix_le_largestEigenvalue_mul_norm [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    (w : PiLp 2 fun _ : κ ↦ E) :
    ‖kronIdMap (Rᵀ * S * R) w‖ ≤ largestEigenvalue hS.isHermitian * ‖w‖ := by
  rw [kronIdMap_mul, kronIdMap_mul, LinearMap.comp_apply, LinearMap.comp_apply]
  calc ‖kronIdMap Rᵀ (kronIdMap S (kronIdMap R w))‖
      ≤ ‖kronIdMap S (kronIdMap R w)‖ := norm_kronIdMap_transpose_le hR _
    _ ≤ largestEigenvalue hS.isHermitian * ‖kronIdMap R w‖ :=
        norm_kronIdMap_le_largestEigenvalue_mul_norm hS _
    _ = largestEigenvalue hS.isHermitian * ‖w‖ := by
        rw [norm_kronIdMap_eq_of_isDisagreementBasis hR]

end LiftedRayleigh

/-- Stacked `L²` norm identity `‖(-β • z, (α * β) • z)‖ ^ 2 = β ^ 2 * (1 + α ^ 2) * ‖z‖ ^ 2`
in `WithLp 2 (E × E)`. -/
theorem norm_neg_smul_prod_sq (α β : ℝ) (z : E) :
    ‖WithLp.toLp 2 (-β • z, (α * β) • z)‖ ^ 2 = β ^ 2 * (1 + α ^ 2) * ‖z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  dsimp; simp [norm_neg, norm_smul, mul_pow, sq_abs]; ring

end KroneckerLift

/-! ### 5. Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- `Matrix.consensusProjMatrix ι` is nonzero whenever `ι` is nontrivial. -/
theorem consensusProjMatrix_ne_zero (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    consensusProjMatrix ι ≠ 0 := by
  intro h0
  have htr : (consensusProjMatrix ι).trace = 0 := by rw [h0, trace_zero]
  rw [trace_consensusProjMatrix] at htr
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  linarith

theorem isDisagreementBasis_householderDisagreementBasis_two :
    IsDisagreementBasis (householderDisagreementBasis 2) :=
  isDisagreementBasis_householderDisagreementBasis 2

theorem secondSmallestEigenvalue_consensusProjMatrix_fin_three_pos :
    0 < secondSmallestEigenvalue (isHermitian_consensusProjMatrix (ι := Fin 3)) (by simp) :=
  secondSmallestEigenvalue_pos posSemidef_consensusProjMatrix (consensusProjMatrix_mulVec_const 1)
    (fun x hx i j ↦ by obtain ⟨c, rfl⟩ := (consensusProjMatrix_mulVec_eq_zero_iff x).mp hx; rfl)
    (by simp)

theorem not_isDisagreementBasis_stdEmb_fin_three :
    ¬ IsDisagreementBasis
      (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if i.val = j.val then (1 : ℝ) else 0) := by
  intro h; have h0 := h.col_sum_eq_zero 0; simp at h0

theorem not_isDisagreementBasis_nonOrth_fin_three :
    ¬ IsDisagreementBasis
      (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
        if i.val = j.val then (1 : ℝ) else if i.val = 2 then -1 else 0) := by
  intro h
  have h01 := congrFun (congrFun h.transpose_mul_self 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, Function.swap] at h01

theorem not_isDisagreementBasis_singleCol_fin_three :
    ¬ IsDisagreementBasis ((householderDisagreementBasis 2).submatrix id fun _ : Fin 1 ↦ 0) := by
  intro h; have hcard := h.card_eq_sub_one; simp at hcard

end Witnesses

end Matrix
