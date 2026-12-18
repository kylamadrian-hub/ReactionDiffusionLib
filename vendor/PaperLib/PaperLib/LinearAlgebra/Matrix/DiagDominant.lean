module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Diagonally Dominant Matrices, Varah Bounds, Taussky Irreducibility, and Schur Stability

This module develops row and column diagonal dominance for finite square matrices over normed
groups, normed fields, and `RCLike` scalar fields (`ℝ` and `ℂ`):

1. **Off-diagonal sums, margins, and dominance predicates**: `Matrix.offDiagRowSum`,
   `Matrix.offDiagColSum`, `Matrix.rowDomMargin`, `Matrix.IsRowDiagDominant`,
   `Matrix.IsStrictlyRowDiagDominant`, `Matrix.IsColDiagDominant`, and
   `Matrix.IsStrictlyColDiagDominant`, together with transpose duality, principal reindexing, block
   row sums, diagonal characterizations, and nonsingular diagonal scaling.
2. **Levy–Desplanques invertibility and Varah's `ℓ_∞` bounds**: determinant nonvanishing, unit
   status, and `Matrix.mulVec` bijectivity under strict row or column diagonal dominance, together
   with Varah's lower bound `δ * ‖x‖ ≤ ‖A *ᵥ x‖` and inverse bound `‖A⁻¹ *ᵥ y‖ ≤ δ⁻¹ * ‖y‖`.
3. **Taussky's irreducible diagonal dominance theorem**: via the directed off-diagonal support
   relation `Matrix.OffDiagAdj`, weak row diagonal dominance with directed reachability to strictly
   dominant rows implies `Matrix.mulVec` injectivity, `A.det ≠ 0`, and `IsUnit A`.
4. **Hermitian diagonal-dominance definiteness**: quantitative Rayleigh lower bound over
   `[RCLike 𝕜]`, implying `Matrix.PosSemidef` under weak row diagonal dominance with nonnegative
   diagonal real parts and `Matrix.PosDef` under strict dominance or Taussky reachability.
5. **Carlson–Markham Schur-complement stability and witnesses**: strict row diagonal dominance of
   `Matrix.fromBlocks A B C D` implies `A.IsStrictlyRowDiagDominant`, `IsUnit A`, strict row-`ℓ₁`
   contraction `∑ j, ‖(A⁻¹ * B) k j‖ < 1`, and strict row diagonal dominance of `D - C * A⁻¹ * B`
   and `A - B * D⁻¹ * C`, complemented by concrete `2 × 2` and `3 × 3` real witnesses.

## Main declarations

- `Matrix.offDiagRowSum`, `Matrix.offDiagColSum`, `Matrix.rowDomMargin`, `Matrix.IsRowDiagDominant`,
  `Matrix.IsStrictlyRowDiagDominant`, `Matrix.IsColDiagDominant`,
  `Matrix.IsStrictlyColDiagDominant`.
- `Matrix.IsStrictlyRowDiagDominant.det_ne_zero`, `Matrix.IsStrictlyRowDiagDominant.isUnit`,
  `Matrix.IsStrictlyRowDiagDominant.mulVec_bijective`,
  `Matrix.mul_norm_le_norm_mulVec_of_le_rowDomMargin`, `Matrix.isUnit_of_pos_le_rowDomMargin`,
  `Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin`.
- `Matrix.OffDiagAdj`, `Matrix.mulVec_injective_of_isRowDiagDominant_of_reachable`,
  `Matrix.det_ne_zero_of_isRowDiagDominant_of_reachable`,
  `Matrix.isUnit_of_isRowDiagDominant_of_reachable`,
  `Matrix.isUnit_of_isRowDiagDominant_of_stronglyConnected`.
- `Matrix.IsHermitian.sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct`,
  `Matrix.IsHermitian.posSemidef_of_isRowDiagDominant`,
  `Matrix.IsHermitian.posDef_of_isStrictlyRowDiagDominant`,
  `Matrix.IsHermitian.posDef_of_isRowDiagDominant_of_reachable`.
- `Matrix.IsStrictlyRowDiagDominant.of_fromBlocks₁₁`,
  `Matrix.IsStrictlyRowDiagDominant.sum_norm_inv_mul_lt_one_of_fromBlocks`,
  `Matrix.IsStrictlyRowDiagDominant.schurComplement₁₁`,
  `Matrix.IsStrictlyRowDiagDominant.schurComplement₂₂`.
-/

@[expose] public section

namespace Matrix

/-! ### Off-diagonal sums, dominance margins, and diagonal-dominance predicates -/

section Norm

variable {n R : Type*} [Fintype n] [DecidableEq n] [Norm R]

/-- The off-diagonal `ℓ₁` norm sum `∑ j ∈ Finset.univ.erase i, ‖A i j‖` of row `i` of `A`. -/
noncomputable def offDiagRowSum (A : Matrix n n R) (i : n) : ℝ := ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- Definitional expansion of `Matrix.offDiagRowSum`. -/
theorem offDiagRowSum_def (A : Matrix n n R) (i : n) :
    A.offDiagRowSum i = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := rfl

/-- The off-diagonal `ℓ₁` norm sum `∑ i ∈ Finset.univ.erase j, ‖A i j‖` of column `j` of `A`. -/
noncomputable def offDiagColSum (A : Matrix n n R) (j : n) : ℝ := ∑ i ∈ Finset.univ.erase j, ‖A i j‖

/-- Definitional expansion of `Matrix.offDiagColSum`. -/
theorem offDiagColSum_def (A : Matrix n n R) (j : n) :
    A.offDiagColSum j = ∑ i ∈ Finset.univ.erase j, ‖A i j‖ := rfl

/-- The `j`-th off-diagonal column sum of `A` equals the `j`-th off-diagonal row sum of `Aᵀ`. -/
theorem offDiagColSum_eq_offDiagRowSum_transpose (A : Matrix n n R) (j : n) :
    A.offDiagColSum j = Aᵀ.offDiagRowSum j := rfl

/-- The `i`-th off-diagonal row sum of `Aᵀ` equals the `i`-th off-diagonal column sum of `A`. -/
@[simp, grind =] theorem offDiagRowSum_transpose (A : Matrix n n R) (i : n) :
    Aᵀ.offDiagRowSum i = A.offDiagColSum i := rfl
/-- The `j`-th off-diagonal column sum of `Aᵀ` equals the `j`-th off-diagonal row sum of `A`. -/
@[simp, grind =] theorem offDiagColSum_transpose (A : Matrix n n R) (j : n) :
    Aᵀ.offDiagColSum j = A.offDiagRowSum j := rfl

/-- The `i`-th row diagonal-dominance margin `‖A i i‖ - A.offDiagRowSum i` of `A : Matrix n n R`. -/
noncomputable def rowDomMargin (A : Matrix n n R) (i : n) : ℝ := ‖A i i‖ - A.offDiagRowSum i

/-- Definitional expansion of `Matrix.rowDomMargin`. -/
theorem rowDomMargin_def (A : Matrix n n R) (i : n) :
    A.rowDomMargin i = ‖A i i‖ - A.offDiagRowSum i := rfl

/-- `A` is (weakly) row diagonally dominant if `A.offDiagRowSum i ≤ ‖A i i‖` for every `i`. -/
def IsRowDiagDominant (A : Matrix n n R) : Prop := ∀ i, A.offDiagRowSum i ≤ ‖A i i‖

/-- Definitional expansion of `Matrix.IsRowDiagDominant`. -/
theorem isRowDiagDominant_def (A : Matrix n n R) :
    A.IsRowDiagDominant ↔ ∀ i, A.offDiagRowSum i ≤ ‖A i i‖ := Iff.rfl
/-- `A.IsRowDiagDominant` holds if and only if `A.offDiagRowSum i ≤ ‖A i i‖` for every `i`. -/
@[grind =] theorem isRowDiagDominant_iff {A : Matrix n n R} :
    A.IsRowDiagDominant ↔ ∀ i, A.offDiagRowSum i ≤ ‖A i i‖ := Iff.rfl

/-- Weak row diagonal dominance is equivalent to nonnegativity of every row dominance margin. -/
theorem isRowDiagDominant_iff_rowDomMargin_nonneg {A : Matrix n n R} :
    A.IsRowDiagDominant ↔ ∀ i, 0 ≤ A.rowDomMargin i := by
  simp [isRowDiagDominant_iff, rowDomMargin_def, sub_nonneg]

/-- `A` is strictly row diagonally dominant if `A.offDiagRowSum i < ‖A i i‖` for every `i`. -/
def IsStrictlyRowDiagDominant (A : Matrix n n R) : Prop := ∀ i, A.offDiagRowSum i < ‖A i i‖

/-- Definitional expansion of `Matrix.IsStrictlyRowDiagDominant`. -/
theorem isStrictlyRowDiagDominant_def (A : Matrix n n R) :
    A.IsStrictlyRowDiagDominant ↔ ∀ i, A.offDiagRowSum i < ‖A i i‖ := Iff.rfl
/-- `A.IsStrictlyRowDiagDominant` holds if and only if `A.offDiagRowSum i < ‖A i i‖` for all `i`. -/
@[grind =] theorem isStrictlyRowDiagDominant_iff {A : Matrix n n R} :
    A.IsStrictlyRowDiagDominant ↔ ∀ i, A.offDiagRowSum i < ‖A i i‖ := Iff.rfl

/-- Strict row diagonal dominance is equivalent to strict positivity of every row margin. -/
theorem isStrictlyRowDiagDominant_iff_rowDomMargin_pos {A : Matrix n n R} :
    A.IsStrictlyRowDiagDominant ↔ ∀ i, 0 < A.rowDomMargin i := by
  simp [isStrictlyRowDiagDominant_iff, rowDomMargin_def, sub_pos]

/-- Every strictly row diagonally dominant matrix is weakly row diagonally dominant. -/
theorem IsStrictlyRowDiagDominant.isRowDiagDominant {A : Matrix n n R}
    (hA : A.IsStrictlyRowDiagDominant) : A.IsRowDiagDominant := fun i ↦ (hA i).le

/-- `A` is (weakly) column diagonally dominant if `A.offDiagColSum j ≤ ‖A j j‖` for every `j`. -/
def IsColDiagDominant (A : Matrix n n R) : Prop := ∀ j, A.offDiagColSum j ≤ ‖A j j‖

/-- Definitional expansion of `Matrix.IsColDiagDominant`. -/
theorem isColDiagDominant_def (A : Matrix n n R) :
    A.IsColDiagDominant ↔ ∀ j, A.offDiagColSum j ≤ ‖A j j‖ := Iff.rfl
/-- `A.IsColDiagDominant` holds if and only if `A.offDiagColSum j ≤ ‖A j j‖` for every `j`. -/
@[grind =] theorem isColDiagDominant_iff {A : Matrix n n R} :
    A.IsColDiagDominant ↔ ∀ j, A.offDiagColSum j ≤ ‖A j j‖ := Iff.rfl

/-- Column diagonal dominance of `A` is equivalent to row diagonal dominance of `Aᵀ`. -/
theorem isColDiagDominant_iff_transpose {A : Matrix n n R} :
    A.IsColDiagDominant ↔ Aᵀ.IsRowDiagDominant := Iff.rfl

/-- `A` is strictly column diagonally dominant if `A.offDiagColSum j < ‖A j j‖` for every `j`. -/
def IsStrictlyColDiagDominant (A : Matrix n n R) : Prop := ∀ j, A.offDiagColSum j < ‖A j j‖

/-- Definitional expansion of `Matrix.IsStrictlyColDiagDominant`. -/
theorem isStrictlyColDiagDominant_def (A : Matrix n n R) :
    A.IsStrictlyColDiagDominant ↔ ∀ j, A.offDiagColSum j < ‖A j j‖ := Iff.rfl
/-- `A.IsStrictlyColDiagDominant` holds iff `A.offDiagColSum j < ‖A j j‖` for every `j`. -/
@[grind =] theorem isStrictlyColDiagDominant_iff {A : Matrix n n R} :
    A.IsStrictlyColDiagDominant ↔ ∀ j, A.offDiagColSum j < ‖A j j‖ := Iff.rfl

/-- Strict column diagonal dominance of `A` is equivalent to strict row dominance of `Aᵀ`. -/
theorem isStrictlyColDiagDominant_iff_transpose {A : Matrix n n R} :
    A.IsStrictlyColDiagDominant ↔ Aᵀ.IsStrictlyRowDiagDominant := Iff.rfl

/-- Every strictly column diagonally dominant matrix is weakly column diagonally dominant. -/
theorem IsStrictlyColDiagDominant.isColDiagDominant {A : Matrix n n R}
    (hA : A.IsStrictlyColDiagDominant) : A.IsColDiagDominant := fun j ↦ (hA j).le

end Norm

section SubmatrixAndBlocks

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Norm R]

/-- Principal reindexing along `e : m ≃ n` transports row off-diagonal sums via `e`. -/
@[simp, grind =] theorem offDiagRowSum_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) (i : m) :
    (A.submatrix e e).offDiagRowSum i = A.offDiagRowSum (e i) := by
  rw [offDiagRowSum_def, offDiagRowSum_def]
  refine Finset.sum_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ fun _ _ ↦ rfl
  · exact fun j hj ↦ Finset.mem_erase.mpr
      ⟨e.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
  · intro k hk
    refine ⟨e.symm k, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 ?_,
      Finset.mem_univ _⟩, e.apply_symm_apply k⟩
    simpa [h] using (e.apply_symm_apply k).symm

/-- Principal reindexing along `e : m ≃ n` transports column off-diagonal sums via `e`. -/
@[simp, grind =] theorem offDiagColSum_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) (j : m) :
    (A.submatrix e e).offDiagColSum j = A.offDiagColSum (e j) := by
  simpa only [offDiagColSum_eq_offDiagRowSum_transpose, transpose_submatrix] using
    offDiagRowSum_submatrix_equiv Aᵀ e j

/-- Principal reindexing along `e : m ≃ n` transports row diagonal-dominance margins via `e`. -/
@[simp, grind =] theorem rowDomMargin_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) (i : m) :
    (A.submatrix e e).rowDomMargin i = A.rowDomMargin (e i) := by simp [rowDomMargin_def]

/-- Principal reindexing along `e : m ≃ n` preserves weak row diagonal dominance. -/
theorem isRowDiagDominant_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).IsRowDiagDominant ↔ A.IsRowDiagDominant := by
  simp only [isRowDiagDominant_iff, offDiagRowSum_submatrix_equiv, submatrix_apply]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- Principal reindexing along `e : m ≃ n` preserves strict row diagonal dominance. -/
theorem isStrictlyRowDiagDominant_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).IsStrictlyRowDiagDominant ↔ A.IsStrictlyRowDiagDominant := by
  simp only [isStrictlyRowDiagDominant_iff, offDiagRowSum_submatrix_equiv, submatrix_apply]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- Principal reindexing along `e : m ≃ n` preserves weak column diagonal dominance. -/
theorem isColDiagDominant_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).IsColDiagDominant ↔ A.IsColDiagDominant := by
  rw [isColDiagDominant_iff_transpose, isColDiagDominant_iff_transpose, transpose_submatrix,
    isRowDiagDominant_submatrix_equiv]

/-- Principal reindexing along `e : m ≃ n` preserves strict column diagonal dominance. -/
theorem isStrictlyColDiagDominant_submatrix_equiv (A : Matrix n n R) (e : m ≃ n) :
    (A.submatrix e e).IsStrictlyColDiagDominant ↔ A.IsStrictlyColDiagDominant := by
  rw [isStrictlyColDiagDominant_iff_transpose, isStrictlyColDiagDominant_iff_transpose,
    transpose_submatrix, isStrictlyRowDiagDominant_submatrix_equiv]

/-- Off-diagonal row sum of `Matrix.fromBlocks A B C D` at a top-block index `Sum.inl i`. -/
@[simp, grind =] theorem offDiagRowSum_fromBlocks_inl (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (i : m) :
    (fromBlocks A B C D).offDiagRowSum (Sum.inl i) = A.offDiagRowSum i + ∑ j : n, ‖B i j‖ := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun x ↦ ‖fromBlocks A B C D (Sum.inl i) x‖) (Finset.mem_univ (Sum.inl i))
  have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ ‖A i j‖) (Finset.mem_univ i)
  rw [Fintype.sum_sum_type] at h1
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, ← offDiagRowSum_def] at h1 h2
  linarith

/-- Off-diagonal row sum of `Matrix.fromBlocks A B C D` at a bottom-block index `Sum.inr i`. -/
@[simp, grind =] theorem offDiagRowSum_fromBlocks_inr (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (i : n) :
    (fromBlocks A B C D).offDiagRowSum (Sum.inr i) = (∑ k : m, ‖C i k‖) + D.offDiagRowSum i := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun x ↦ ‖fromBlocks A B C D (Sum.inr i) x‖) (Finset.mem_univ (Sum.inr i))
  have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ ‖D i j‖) (Finset.mem_univ i)
  rw [Fintype.sum_sum_type] at h1
  simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, ← offDiagRowSum_def] at h1 h2
  linarith

end SubmatrixAndBlocks

section SeminormedAddCommGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [SeminormedAddCommGroup R]

/-- Every off-diagonal row sum over a seminormed additive group is nonnegative. -/
theorem offDiagRowSum_nonneg (A : Matrix n n R) (i : n) : 0 ≤ A.offDiagRowSum i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every off-diagonal column sum over a seminormed additive group is nonnegative. -/
theorem offDiagColSum_nonneg (A : Matrix n n R) (j : n) : 0 ≤ A.offDiagColSum j :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every off-diagonal row sum of the zero matrix is `0`. -/
@[simp, grind =] theorem offDiagRowSum_zero (i : n) : (0 : Matrix n n R).offDiagRowSum i = 0 := by
  simp [offDiagRowSum_def]
/-- Every off-diagonal column sum of the zero matrix is `0`. -/
@[simp, grind =] theorem offDiagColSum_zero (j : n) : (0 : Matrix n n R).offDiagColSum j = 0 := by
  simp [offDiagColSum_def]

/-- Every off-diagonal row sum of a diagonal matrix is `0`. -/
@[simp, grind =] theorem offDiagRowSum_diagonal (d : n → R) (i : n) :
    (diagonal d).offDiagRowSum i = 0 :=
  Finset.sum_eq_zero fun _ hj ↦ by
    rw [diagonal_apply_ne _ (Finset.mem_erase.mp hj).1.symm, norm_zero]

/-- Every off-diagonal column sum of a diagonal matrix is `0`. -/
@[simp, grind =] theorem offDiagColSum_diagonal (d : n → R) (j : n) :
    (diagonal d).offDiagColSum j = 0 := by
  rw [offDiagColSum_eq_offDiagRowSum_transpose, diagonal_transpose, offDiagRowSum_diagonal]

/-- The `i`-th row dominance margin of `diagonal d` equals `‖d i‖`. -/
@[simp, grind =] theorem rowDomMargin_diagonal (d : n → R) (i : n) :
    (diagonal d).rowDomMargin i = ‖d i‖ := by simp [rowDomMargin_def]

/-- Every diagonal entry of a strictly row diagonally dominant matrix has positive seminorm. -/
theorem IsStrictlyRowDiagDominant.norm_diag_pos {A : Matrix n n R}
    (hA : A.IsStrictlyRowDiagDominant) (i : n) : 0 < ‖A i i‖ :=
  (A.offDiagRowSum_nonneg i).trans_lt (hA i)

/-- Every diagonal entry of a strictly row diagonally dominant matrix is nonzero. -/
theorem IsStrictlyRowDiagDominant.diag_ne_zero {A : Matrix n n R}
    (hA : A.IsStrictlyRowDiagDominant) (i : n) : A i i ≠ 0 := by
  intro h0; have hpos := hA.norm_diag_pos i; rw [h0, norm_zero] at hpos; exact lt_irrefl 0 hpos

/-- Every diagonal entry of a strictly column diagonally dominant matrix is nonzero. -/
theorem IsStrictlyColDiagDominant.diag_ne_zero {A : Matrix n n R}
    (hA : A.IsStrictlyColDiagDominant) (j : n) : A j j ≠ 0 :=
  (isStrictlyColDiagDominant_iff_transpose.mp hA).diag_ne_zero j

/-- Every diagonal matrix over a seminormed additive group is weakly row diagonally dominant. -/
theorem isRowDiagDominant_diagonal (d : n → R) : (diagonal d).IsRowDiagDominant :=
  fun _ ↦ by simp [norm_nonneg]

/-- Over `[NormedAddCommGroup G]`, `(diagonal d).IsStrictlyRowDiagDominant ↔ ∀ i, d i ≠ 0`. -/
theorem isStrictlyRowDiagDominant_diagonal_iff {G : Type*} [NormedAddCommGroup G] (d : n → G) :
    (diagonal d).IsStrictlyRowDiagDominant ↔ ∀ i, d i ≠ 0 := by
  simp [isStrictlyRowDiagDominant_iff, norm_pos_iff]

end SeminormedAddCommGroup

section DiagonalScaling

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- Left multiplication by `diagonal d` scales the `i`-th off-diagonal row sum by `‖d i‖`. -/
@[simp, grind =] theorem offDiagRowSum_diagonal_mul (d : n → K) (A : Matrix n n K) (i : n) :
    (diagonal d * A).offDiagRowSum i = ‖d i‖ * A.offDiagRowSum i := by
  rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Left multiplication by `diagonal d` scales the `i`-th row dominance margin by `‖d i‖`. -/
@[simp, grind =] theorem rowDomMargin_diagonal_mul (d : n → K) (A : Matrix n n K) (i : n) :
    (diagonal d * A).rowDomMargin i = ‖d i‖ * A.rowDomMargin i := by
  simp [rowDomMargin_def, mul_sub]

/-- Left multiplication by any diagonal matrix preserves weak row diagonal dominance. -/
theorem IsRowDiagDominant.diagonal_mul {A : Matrix n n K} (hA : A.IsRowDiagDominant) (d : n → K) :
    (diagonal d * A).IsRowDiagDominant := fun i ↦ by
  have hd_ii : ‖(diagonal d * A) i i‖ = ‖d i‖ * ‖A i i‖ := by simp
  rw [offDiagRowSum_diagonal_mul, hd_ii]
  exact mul_le_mul_of_nonneg_left (hA i) (norm_nonneg (d i))

/-- Left multiplication by a diagonal matrix with nonzero diagonal entries preserves and reflects
weak row diagonal dominance. -/
theorem isRowDiagDominant_diagonal_mul_iff {d : n → K} (hd : ∀ i, d i ≠ 0) {A : Matrix n n K} :
    (diagonal d * A).IsRowDiagDominant ↔ A.IsRowDiagDominant := by
  refine ⟨fun h i ↦ ?_, fun h ↦ h.diagonal_mul d⟩
  have hi := h i; have hd_ii : ‖(diagonal d * A) i i‖ = ‖d i‖ * ‖A i i‖ := by simp
  rw [offDiagRowSum_diagonal_mul, hd_ii] at hi
  exact le_of_mul_le_mul_left hi (norm_pos_iff.mpr (hd i))

/-- Left multiplication by a nonsingular diagonal matrix preserves strict row dominance. -/
theorem IsStrictlyRowDiagDominant.diagonal_mul {A : Matrix n n K}
    (hA : A.IsStrictlyRowDiagDominant) {d : n → K} (hd : ∀ i, d i ≠ 0) :
    (diagonal d * A).IsStrictlyRowDiagDominant := fun i ↦ by
  have hd_ii : ‖(diagonal d * A) i i‖ = ‖d i‖ * ‖A i i‖ := by simp
  rw [offDiagRowSum_diagonal_mul, hd_ii]
  exact mul_lt_mul_of_pos_left (hA i) (norm_pos_iff.mpr (hd i))

/-- Left multiplication by a diagonal matrix with nonzero diagonal entries preserves and reflects
strict row diagonal dominance. -/
theorem isStrictlyRowDiagDominant_diagonal_mul_iff {d : n → K} (hd : ∀ i, d i ≠ 0)
    {A : Matrix n n K} :
    (diagonal d * A).IsStrictlyRowDiagDominant ↔ A.IsStrictlyRowDiagDominant := by
  refine ⟨fun h i ↦ ?_, fun h ↦ h.diagonal_mul hd⟩
  have hi := h i; have hd_ii : ‖(diagonal d * A) i i‖ = ‖d i‖ * ‖A i i‖ := by simp
  rw [offDiagRowSum_diagonal_mul, hd_ii] at hi
  exact lt_of_mul_lt_mul_left hi (norm_nonneg (d i))

end DiagonalScaling

/-! ### Levy–Desplanques invertibility and Varah's `ℓ_∞` bounds -/

section LevyDesplanquesAndVarah

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Levy–Desplanques theorem (row determinant form)**: every strictly row diagonally dominant
square matrix over a normed field has nonzero determinant. -/
theorem IsStrictlyRowDiagDominant.det_ne_zero {A : Matrix n n K}
    (hA : A.IsStrictlyRowDiagDominant) : A.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag hA

/-- **Levy–Desplanques theorem (row unit form)**: every strictly row diagonally dominant square
matrix over a normed field is a unit in `Matrix n n K`. -/
theorem IsStrictlyRowDiagDominant.isUnit {A : Matrix n n K} (hA : A.IsStrictlyRowDiagDominant) :
    IsUnit A := A.isUnit_iff_isUnit_det.mpr hA.det_ne_zero.isUnit

/-- Strictly row diagonally dominant matrices over a normed field act injectively on vectors. -/
theorem IsStrictlyRowDiagDominant.mulVec_injective {A : Matrix n n K}
    (hA : A.IsStrictlyRowDiagDominant) : Function.Injective A.mulVec :=
  mulVec_injective_iff_isUnit.mpr hA.isUnit

/-- Strictly row diagonally dominant matrices over a normed field act surjectively on vectors. -/
theorem IsStrictlyRowDiagDominant.mulVec_surjective {A : Matrix n n K}
    (hA : A.IsStrictlyRowDiagDominant) : Function.Surjective A.mulVec :=
  mulVec_surjective_iff_isUnit.mpr hA.isUnit

/-- **Levy–Desplanques theorem (bijectivity form)**: every strictly row diagonally dominant square
matrix over a normed field induces a bijection `A.mulVec : (n → K) → (n → K)`. -/
theorem IsStrictlyRowDiagDominant.mulVec_bijective {A : Matrix n n K}
    (hA : A.IsStrictlyRowDiagDominant) : Function.Bijective A.mulVec :=
  ⟨hA.mulVec_injective, hA.mulVec_surjective⟩

/-- **Levy–Desplanques theorem (column determinant form)**: every strictly column diagonally
dominant square matrix over a normed field has nonzero determinant. -/
theorem IsStrictlyColDiagDominant.det_ne_zero {A : Matrix n n K}
    (hA : A.IsStrictlyColDiagDominant) : A.det ≠ 0 := det_ne_zero_of_sum_col_lt_diag hA

/-- **Levy–Desplanques theorem (column unit form)**: every strictly column diagonally dominant
square matrix over a normed field is a unit in `Matrix n n K`. -/
theorem IsStrictlyColDiagDominant.isUnit {A : Matrix n n K} (hA : A.IsStrictlyColDiagDominant) :
    IsUnit A := A.isUnit_iff_isUnit_det.mpr hA.det_ne_zero.isUnit

/-- Every strictly column diagonally dominant square matrix over a normed field induces a bijection
`A.mulVec : (n → K) → (n → K)`. -/
theorem IsStrictlyColDiagDominant.mulVec_bijective {A : Matrix n n K}
    (hA : A.IsStrictlyColDiagDominant) : Function.Bijective A.mulVec :=
  ⟨mulVec_injective_iff_isUnit.mpr hA.isUnit, mulVec_surjective_iff_isUnit.mpr hA.isUnit⟩

/-- **Varah's `ℓ_∞` lower bound**: if every row diagonal-dominance margin of `A : Matrix n n K` is
at least `δ`, then `δ * ‖x‖ ≤ ‖A *ᵥ x‖` for every `x : n → K` with respect to the `Pi` sup norm. -/
theorem mul_norm_le_norm_mulVec_of_le_rowDomMargin {A : Matrix n n K} {δ : ℝ}
    (hA : ∀ i, δ ≤ A.rowDomMargin i) (x : n → K) : δ * ‖x‖ ≤ ‖A *ᵥ x‖ := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · rw [Subsingleton.elim x 0, Subsingleton.elim (A *ᵥ 0) 0, norm_zero, mul_zero]
  · obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm x; dsimp only at hi
    have hexpand : A i i * x i = (A *ᵥ x) i - ∑ j ∈ Finset.univ.erase i, A i j * x j :=
      eq_sub_of_add_eq (Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i))
    have hdiag : ‖A i i‖ * ‖x‖ ≤ ‖A *ᵥ x‖ + A.offDiagRowSum i * ‖x‖ := by
      calc
        ‖A i i‖ * ‖x‖ = ‖(A *ᵥ x) i - ∑ j ∈ Finset.univ.erase i, A i j * x j‖ := by
          rw [← hi, ← norm_mul, hexpand]
        _ ≤ ‖(A *ᵥ x) i‖ + ‖∑ j ∈ Finset.univ.erase i, A i j * x j‖ := norm_sub_le _ _
        _ ≤ ‖A *ᵥ x‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j * x j‖ :=
          add_le_add (norm_le_pi_norm (A *ᵥ x) i) (norm_sum_le _ _)
        _ ≤ ‖A *ᵥ x‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x‖ := by
          simp_rw [norm_mul]; gcongr with j; exact norm_le_pi_norm x j
        _ = ‖A *ᵥ x‖ + A.offDiagRowSum i * ‖x‖ := by rw [offDiagRowSum_def, Finset.sum_mul]
    have hmargin : A.rowDomMargin i * ‖x‖ ≤ ‖A *ᵥ x‖ := by rw [rowDomMargin_def, sub_mul]; linarith
    exact (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg x)).trans hmargin

/-- A uniform positive lower bound `0 < δ ≤ A.rowDomMargin i` implies strict row dominance. -/
theorem isStrictlyRowDiagDominant_of_pos_le_rowDomMargin {A : Matrix n n K} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, δ ≤ A.rowDomMargin i) : A.IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ hδ.trans_le (hA i)

/-- If `0 < δ` and every row dominance margin of `A` is at least `δ`, then `A` is a unit. -/
theorem isUnit_of_pos_le_rowDomMargin {A : Matrix n n K} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, δ ≤ A.rowDomMargin i) : IsUnit A :=
  (isStrictlyRowDiagDominant_of_pos_le_rowDomMargin hδ hA).isUnit

/-- **Varah's inverse `ℓ_∞` bound**: if `0 < δ` and every row diagonal-dominance margin of
`A : Matrix n n K` is at least `δ`, then `‖A⁻¹ *ᵥ y‖ ≤ δ⁻¹ * ‖y‖` for every `y : n → K`. -/
theorem norm_inv_mulVec_le_of_pos_le_rowDomMargin {A : Matrix n n K} {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, δ ≤ A.rowDomMargin i) (y : n → K) : ‖A⁻¹ *ᵥ y‖ ≤ δ⁻¹ * ‖y‖ := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp (isUnit_of_pos_le_rowDomMargin hδ hA)
  have hlow := mul_norm_le_norm_mulVec_of_le_rowDomMargin hA (A⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec] at hlow
  exact (le_inv_mul_iff₀ hδ).mpr (by simpa [mul_comm] using hlow)

end LevyDesplanquesAndVarah

/-! ### Taussky's irreducible diagonal dominance theorem -/

section OffDiagAdj

variable {n R : Type*} [Zero R]

/-- Directed off-diagonal support adjacency of `A`: `A.OffDiagAdj i j` means `i ≠ j ∧ A i j ≠ 0`. -/
def OffDiagAdj (A : Matrix n n R) (i j : n) : Prop := i ≠ j ∧ A i j ≠ 0

/-- Definitional expansion of `Matrix.OffDiagAdj`. -/
theorem offDiagAdj_def (A : Matrix n n R) (i j : n) :
    A.OffDiagAdj i j ↔ i ≠ j ∧ A i j ≠ 0 := Iff.rfl
/-- Characterization of `Matrix.OffDiagAdj A i j` as `i ≠ j ∧ A i j ≠ 0`. -/
@[simp, grind =] theorem offDiagAdj_iff {A : Matrix n n R} {i j : n} :
    A.OffDiagAdj i j ↔ i ≠ j ∧ A i j ≠ 0 := Iff.rfl

/-- Off-diagonal adjacency `A.OffDiagAdj i j` implies `i ≠ j`. -/
theorem OffDiagAdj.ne {A : Matrix n n R} {i j : n} (h : A.OffDiagAdj i j) : i ≠ j := h.1

/-- Off-diagonal adjacency `A.OffDiagAdj i j` implies `A i j ≠ 0`. -/
theorem OffDiagAdj.apply_ne_zero {A : Matrix n n R} {i j : n} (h : A.OffDiagAdj i j) :
    A i j ≠ 0 := h.2

/-- The off-diagonal adjacency relation `Matrix.OffDiagAdj` is irreflexive. -/
theorem not_offDiagAdj_self (A : Matrix n n R) (i : n) : ¬ A.OffDiagAdj i i := fun h ↦ h.1 rfl

end OffDiagAdj

section Taussky

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

private lemma norm_diag_mul_le_sum_of_mulVec_eq_zero {A : Matrix n n K} {v : n → K}
    (hv0 : A *ᵥ v = 0) {i : n} (hi : ‖v i‖ = ‖v‖) :
    ‖A i i‖ * ‖v‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ := by
  have hrow : A i i * v i = -∑ j ∈ Finset.univ.erase i, A i j * v j := by
    apply eq_neg_of_add_eq_zero_left
    have h0 : ∑ j : n, A i j * v j = 0 := congr_fun hv0 i
    rwa [← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * v j) (Finset.mem_univ i)] at h0
  calc
    ‖A i i‖ * ‖v‖ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by
      rw [← hi, ← norm_mul, hrow, norm_neg]
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ := by simp_rw [norm_mul]

/-- **Taussky's irreducible diagonal dominance theorem (injectivity form)**: if `A : Matrix n n K`
is weakly row diagonally dominant and every row index reaches a strictly dominant row along a
directed walk in `A.OffDiagAdj`, then `A.mulVec` is injective. -/
theorem mulVec_injective_of_isRowDiagDominant_of_reachable {A : Matrix n n K}
    (hdom : A.IsRowDiagDominant)
    (hreach : ∀ i : n, ∃ k : n, Relation.ReflTransGen A.OffDiagAdj i k ∧
      A.offDiagRowSum k < ‖A k k‖) : Function.Injective A.mulVec := by
  intro u w huw; by_contra hne
  let v : n → K := u - w
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hv0 : A *ᵥ v = 0 := by simp [v, mulVec_sub, huw]
  obtain ⟨i₁, -⟩ := Function.ne_iff.mp hv_ne; have : Nonempty n := ⟨i₁⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨⟨i₀, hi₀⟩, -⟩ := IsGreatest.pi_norm v; dsimp only at hi₀
  have hstep : ∀ {i j : n}, ‖v i‖ = ‖v‖ → A.OffDiagAdj i j → ‖v j‖ = ‖v‖ := fun {i j} hi hadj ↦ by
    apply le_antisymm (norm_le_pi_norm v j); by_contra! hlt
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_univ j⟩
    have hsum_lt : ∑ l ∈ Finset.univ.erase i, ‖A i l‖ * ‖v l‖ < A.offDiagRowSum i * ‖v‖ := by
      rw [offDiagRowSum_def, Finset.sum_mul]
      exact Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm v l)
        (norm_nonneg _)) ⟨j, hj_mem, mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hadj.2)⟩
    exact ((norm_diag_mul_le_sum_of_mulVec_eq_zero hv0 hi).trans_lt hsum_lt).not_ge
      (mul_le_mul_of_nonneg_right (hdom i) hv_pos.le)
  have hwalk : ∀ {i k : n}, Relation.ReflTransGen A.OffDiagAdj i k → ‖v i‖ = ‖v‖ → ‖v k‖ = ‖v‖ := by
    intro i k hp; induction hp with
    | refl => exact id
    | tail _ hadj ih => exact fun hi ↦ hstep (ih hi) hadj
  obtain ⟨k, hpath, hstrict⟩ := hreach i₀
  have hle_k : ‖A k k‖ * ‖v‖ ≤ A.offDiagRowSum k * ‖v‖ := by
    refine (norm_diag_mul_le_sum_of_mulVec_eq_zero hv0 (hwalk hpath hi₀)).trans ?_
    rw [offDiagRowSum_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (norm_le_pi_norm v l) (norm_nonneg _)
  exact (le_of_mul_le_mul_right hle_k hv_pos).not_gt hstrict

/-- **Taussky's irreducible diagonal dominance theorem (unit form)**: if `A : Matrix n n K` is
weakly row diagonally dominant and every row reaches a strictly dominant row via `A.OffDiagAdj`,
then `A` is a unit in `Matrix n n K`. -/
theorem isUnit_of_isRowDiagDominant_of_reachable {A : Matrix n n K} (hdom : A.IsRowDiagDominant)
    (hreach : ∀ i : n, ∃ k : n, Relation.ReflTransGen A.OffDiagAdj i k ∧
      A.offDiagRowSum k < ‖A k k‖) : IsUnit A :=
  mulVec_injective_iff_isUnit.mp (mulVec_injective_of_isRowDiagDominant_of_reachable hdom hreach)

/-- **Taussky's irreducible diagonal dominance theorem (determinant form)**: if `A : Matrix n n K`
is weakly row diagonally dominant and every row reaches a strictly dominant row via `A.OffDiagAdj`,
then `A.det ≠ 0`. -/
theorem det_ne_zero_of_isRowDiagDominant_of_reachable {A : Matrix n n K}
    (hdom : A.IsRowDiagDominant)
    (hreach : ∀ i : n, ∃ k : n, Relation.ReflTransGen A.OffDiagAdj i k ∧
      A.offDiagRowSum k < ‖A k k‖) : A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp
    (A.isUnit_iff_isUnit_det.mp (isUnit_of_isRowDiagDominant_of_reachable hdom hreach))

/-- **Taussky's strongly connected / irreducible corollary (unit form)**: if `A : Matrix n n K` is
weakly row diagonally dominant, `A.OffDiagAdj` is strongly connected, and either `n` is empty or at
least one row is strictly dominant, then `A` is a unit in `Matrix n n K`. -/
theorem isUnit_of_isRowDiagDominant_of_stronglyConnected {A : Matrix n n K}
    (hdom : A.IsRowDiagDominant) (hconn : ∀ i j : n, Relation.ReflTransGen A.OffDiagAdj i j)
    (hstrict : IsEmpty n ∨ ∃ k : n, A.offDiagRowSum k < ‖A k k‖) : IsUnit A :=
  isUnit_of_isRowDiagDominant_of_reachable hdom fun i ↦
    hstrict.elim (fun hE ↦ hE.elim i) fun ⟨k, hk⟩ ↦ ⟨k, hconn i k, hk⟩

/-- **Taussky's strongly connected / irreducible corollary (determinant form)**: if `A` is weakly
row diagonally dominant, `A.OffDiagAdj` is strongly connected, and either `n` is empty or at least
one row is strictly dominant, then `A.det ≠ 0`. -/
theorem det_ne_zero_of_isRowDiagDominant_of_stronglyConnected {A : Matrix n n K}
    (hdom : A.IsRowDiagDominant) (hconn : ∀ i j : n, Relation.ReflTransGen A.OffDiagAdj i j)
    (hstrict : IsEmpty n ∨ ∃ k : n, A.offDiagRowSum k < ‖A k k‖) : A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp
    (isUnit_of_isRowDiagDominant_of_stronglyConnected hdom hconn hstrict))

end Taussky

/-! ### Hermitian diagonal-dominance definiteness -/

section HermitianHelpers

variable {n 𝕜 : Type*} [RCLike 𝕜]

private lemma isHermitian_norm_apply_comm {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i j : n) :
    ‖A i j‖ = ‖A j i‖ := by rw [← hA.apply i j, norm_star]

private lemma isHermitian_norm_diag_eq_re {A : Matrix n n 𝕜} (hA : A.IsHermitian) {i : n}
    (hi : 0 ≤ RCLike.re (A i i)) : ‖A i i‖ = RCLike.re (A i i) := by
  conv_lhs => rw [← RCLike.conj_eq_iff_re.mp (hA.apply i i)]
  exact RCLike.norm_of_nonneg hi

end HermitianHelpers

section HermitianDefiniteness

open scoped ComplexOrder

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For a Hermitian matrix over `[RCLike 𝕜]`, off-diagonal column and row sums coincide. -/
theorem IsHermitian.offDiagColSum_eq_offDiagRowSum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : n) : A.offDiagColSum i = A.offDiagRowSum i := by
  simp_rw [offDiagColSum_def, offDiagRowSum_def, isHermitian_norm_apply_comm hA _ i]

/-- For a Hermitian matrix over `[RCLike 𝕜]`, column and row diagonal dominance coincide. -/
theorem IsHermitian.isColDiagDominant_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.IsColDiagDominant ↔ A.IsRowDiagDominant := by
  simp [Matrix.isColDiagDominant_iff, Matrix.isRowDiagDominant_iff,
    hA.offDiagColSum_eq_offDiagRowSum]

/-- For a Hermitian matrix over `[RCLike 𝕜]`, strict column and row diagonal dominance coincide. -/
theorem IsHermitian.isStrictlyColDiagDominant_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.IsStrictlyColDiagDominant ↔ A.IsStrictlyRowDiagDominant := by
  simp [Matrix.isStrictlyColDiagDominant_iff, Matrix.isStrictlyRowDiagDominant_iff,
    hA.offDiagColSum_eq_offDiagRowSum]

/-- **Quantitative Rayleigh lower bound for Hermitian matrices**: for every Hermitian matrix
`A : Matrix n n 𝕜` over `[RCLike 𝕜]` and vector `x : n → 𝕜`,
`∑ i, (RCLike.re (A i i) - A.offDiagRowSum i) * ‖x i‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ A *ᵥ x)`. -/
theorem IsHermitian.sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (x : n → 𝕜) :
    ∑ i : n, (RCLike.re (A i i) - A.offDiagRowSum i) * ‖x i‖ ^ 2 ≤
      RCLike.re (star x ⬝ᵥ A *ᵥ x) := by
  have hexpand : star x ⬝ᵥ A *ᵥ x = (∑ i : n, star (x i) * A i i * x i) +
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, star (x i) * A i j * x j := by
    rw [← Finset.sum_add_distrib]
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase Finset.univ
      (fun j ↦ star (x i) * (A i j * x j)) (Finset.mem_univ i)).symm
  have hdiag : ∀ i : n, RCLike.re (star (x i) * A i i * x i) = RCLike.re (A i i) * ‖x i‖ ^ 2 := by
    intro i; let r : ℝ := RCLike.re (A i i)
    have hreal : A i i = (r : 𝕜) := (RCLike.conj_eq_iff_re.mp (hA.apply i i)).symm
    have hmul : star (x i) * A i i * x i = (r : 𝕜) * ((‖x i‖ ^ 2 : ℝ) : 𝕜) := by
      calc
        star (x i) * A i i * x i = A i i * (star (x i) * x i) := by ring
        _ = (r : 𝕜) * ((‖x i‖ ^ 2 : ℝ) : 𝕜) := by
          rw [hreal, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    rw [hmul, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hswap : (∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ^ 2) =
      ∑ j : n, A.offDiagRowSum j * ‖x j‖ ^ 2 := by
    have hite : ∀ i : n, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ^ 2) =
        ∑ j : n, if j = i then 0 else ‖A i j‖ * ‖x j‖ ^ 2 := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ if j = i then (0 : ℝ) else ‖A i j‖ * ‖x j‖ ^ 2) (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    simp_rw [hite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hA.offDiagColSum_eq_offDiagRowSum j, offDiagColSum_def, Finset.sum_mul,
      ← Finset.add_sum_erase Finset.univ
        (fun i ↦ if j = i then (0 : ℝ) else ‖A i j‖ * ‖x j‖ ^ 2) (Finset.mem_univ j)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.ne_of_mem_erase hi).symm]
  have hoff2 : 2 * -(RCLike.re (∑ i : n, ∑ j ∈ Finset.univ.erase i, star (x i) * A i j * x j)) ≤
      2 * ∑ i : n, A.offDiagRowSum i * ‖x i‖ ^ 2 := by
    calc
      2 * -(RCLike.re (∑ i : n, ∑ j ∈ Finset.univ.erase i, star (x i) * A i j * x j)) =
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, 2 * -RCLike.re (star (x i) * A i j * x j) := by
        rw [map_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      _ ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i, 2 * ‖star (x i) * A i j * x j‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          linarith [(neg_le_abs _).trans (RCLike.abs_re_le_norm (star (x i) * A i j * x j))]
      _ ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i, (‖A i j‖ * ‖x i‖ ^ 2 + ‖A i j‖ * ‖x j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, norm_mul, norm_star]
          nlinarith [sq_nonneg (‖x i‖ - ‖x j‖), norm_nonneg (A i j)]
      _ = (∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x i‖ ^ 2) +
            ∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ i : n, A.offDiagRowSum i * ‖x i‖ ^ 2 := by
        rw [hswap, show (∑ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x i‖ ^ 2) =
          ∑ i : n, A.offDiagRowSum i * ‖x i‖ ^ 2 from
          Finset.sum_congr rfl fun i _ ↦ by rw [offDiagRowSum_def, Finset.sum_mul]]
        ring
  rw [hexpand, map_add, map_sum]; simp_rw [hdiag, sub_mul, Finset.sum_sub_distrib]; linarith

/-- **Hermitian diagonal-dominance positive semidefiniteness**: if `A : Matrix n n 𝕜` over
`[RCLike 𝕜]` is Hermitian, has nonnegative diagonal real parts, and is weakly row diagonally
dominant, then `A` is positive semidefinite. -/
theorem IsHermitian.posSemidef_of_isRowDiagDominant {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hdiag : ∀ i, 0 ≤ RCLike.re (A i i)) (hdom : A.IsRowDiagDominant) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ RCLike.nonneg_iff.mpr
    ⟨?_, RCLike.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm x x)⟩
  refine (Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)).trans
    (hA.sum_re_sub_offDiagRowSum_mul_sq_le_re_dotProduct x)
  rw [← isHermitian_norm_diag_eq_re hA (hdiag i), sub_nonneg]; exact hdom i

/-- **Hermitian strict diagonal-dominance positive definiteness**: if `A : Matrix n n 𝕜` over
`[RCLike 𝕜]` is Hermitian, has nonnegative diagonal real parts, and is strictly row diagonally
dominant, then `A` is positive definite. -/
theorem IsHermitian.posDef_of_isStrictlyRowDiagDominant {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hdiag : ∀ i, 0 ≤ RCLike.re (A i i)) (hdom : A.IsStrictlyRowDiagDominant) : A.PosDef :=
  (hA.posSemidef_of_isRowDiagDominant hdiag hdom.isRowDiagDominant).posDef_iff_isUnit.mpr
    hdom.isUnit

/-- **Hermitian Taussky positive definiteness**: if `A : Matrix n n 𝕜` over `[RCLike 𝕜]` is
Hermitian, has nonnegative diagonal real parts, is weakly row diagonally dominant, and every row
reaches a strictly dominant row via `A.OffDiagAdj`, then `A` is positive definite. -/
theorem IsHermitian.posDef_of_isRowDiagDominant_of_reachable {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hdiag : ∀ i, 0 ≤ RCLike.re (A i i)) (hdom : A.IsRowDiagDominant)
    (hreach : ∀ i : n, ∃ k : n, Relation.ReflTransGen A.OffDiagAdj i k ∧
      A.offDiagRowSum k < ‖A k k‖) : A.PosDef :=
  (hA.posSemidef_of_isRowDiagDominant hdiag hdom).posDef_iff_isUnit.mpr
    (isUnit_of_isRowDiagDominant_of_reachable hdom hreach)

/-- **Hermitian strongly connected positive definiteness**: if `A : Matrix n n 𝕜` over `[RCLike 𝕜]`
is Hermitian, has nonnegative diagonal real parts, is weakly row diagonally dominant with strongly
connected `A.OffDiagAdj`, and either `n` is empty or at least one row is strictly dominant, then `A`
is positive definite. -/
theorem IsHermitian.posDef_of_isRowDiagDominant_of_stronglyConnected {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hdiag : ∀ i, 0 ≤ RCLike.re (A i i)) (hdom : A.IsRowDiagDominant)
    (hconn : ∀ i j : n, Relation.ReflTransGen A.OffDiagAdj i j)
    (hstrict : IsEmpty n ∨ ∃ k : n, A.offDiagRowSum k < ‖A k k‖) : A.PosDef :=
  (hA.posSemidef_of_isRowDiagDominant hdiag hdom).posDef_iff_isUnit.mpr
    (isUnit_of_isRowDiagDominant_of_stronglyConnected hdom hconn hstrict)

end HermitianDefiniteness

/-! ### Carlson–Markham Schur-complement stability theorem -/

section CarlsonMarkham

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [NormedField K]

/-- Strict row diagonal dominance of `Matrix.fromBlocks A B C D` passes to `A`. -/
theorem IsStrictlyRowDiagDominant.of_fromBlocks₁₁ {A : Matrix m m K} {B : Matrix m n K}
    {C : Matrix n m K} {D : Matrix n n K}
    (h : (fromBlocks A B C D).IsStrictlyRowDiagDominant) : A.IsStrictlyRowDiagDominant := fun i ↦ by
  have hi := h (Sum.inl i); rw [offDiagRowSum_fromBlocks_inl, fromBlocks_apply₁₁] at hi
  exact lt_of_le_of_lt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hi

/-- Strict row diagonal dominance of `Matrix.fromBlocks A B C D` passes to `D`. -/
theorem IsStrictlyRowDiagDominant.of_fromBlocks₂₂ {A : Matrix m m K} {B : Matrix m n K}
    {C : Matrix n m K} {D : Matrix n n K}
    (h : (fromBlocks A B C D).IsStrictlyRowDiagDominant) : D.IsStrictlyRowDiagDominant := fun i ↦ by
  have hi := h (Sum.inr i); rw [offDiagRowSum_fromBlocks_inr, fromBlocks_apply₂₂] at hi
  exact lt_of_le_of_lt (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hi

/-- If `Matrix.fromBlocks A B C D` is strictly row diagonally dominant, then `IsUnit A`. -/
theorem IsStrictlyRowDiagDominant.isUnit_of_fromBlocks₁₁ {A : Matrix m m K} {B : Matrix m n K}
    {C : Matrix n m K} {D : Matrix n n K}
    (h : (fromBlocks A B C D).IsStrictlyRowDiagDominant) : IsUnit A := h.of_fromBlocks₁₁.isUnit

/-- **Carlson–Markham row-1-norm contraction**: if `Matrix.fromBlocks A B C D` is strictly row
diagonally dominant over `[NormedField K]`, then every row of `A⁻¹ * B` has `ℓ₁` norm `< 1`. -/
theorem IsStrictlyRowDiagDominant.sum_norm_inv_mul_lt_one_of_fromBlocks {A : Matrix m m K}
    {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    (h : (fromBlocks A B C D).IsStrictlyRowDiagDominant) (k : m) :
    ∑ j : n, ‖(A⁻¹ * B) k j‖ < 1 := by
  have : Nonempty m := ⟨k⟩
  let X : Matrix m n K := A⁻¹ * B
  let r : m → ℝ := fun i ↦ ∑ j : n, ‖X i j‖
  obtain ⟨k₀, -, hk₀_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  have hr_le : ∀ l : m, r l ≤ r k₀ := fun l ↦ hk₀_sup ▸ Finset.le_sup' r (Finset.mem_univ l)
  refine (hr_le k).trans_lt ?_; by_contra! hr1
  have hAX : A * X = B := mul_nonsing_inv_cancel_left A B h.of_fromBlocks₁₁.det_ne_zero.isUnit
  have hentry : ∀ j : n, ‖A k₀ k₀‖ * ‖X k₀ j‖ ≤
      ‖B k₀ j‖ + ∑ l ∈ Finset.univ.erase k₀, ‖A k₀ l‖ * ‖X l j‖ := fun j ↦ by
    have hBj : ∑ l : m, A k₀ l * X l j = B k₀ j := by rw [← Matrix.mul_apply, hAX]
    have hsplit : A k₀ k₀ * X k₀ j = B k₀ j - ∑ l ∈ Finset.univ.erase k₀, A k₀ l * X l j := by
      apply eq_sub_of_add_eq
      rwa [← Finset.add_sum_erase Finset.univ (fun l ↦ A k₀ l * X l j) (Finset.mem_univ k₀)] at hBj
    calc
      ‖A k₀ k₀‖ * ‖X k₀ j‖ = ‖B k₀ j - ∑ l ∈ Finset.univ.erase k₀, A k₀ l * X l j‖ := by
        rw [← norm_mul, hsplit]
      _ ≤ ‖B k₀ j‖ + ‖∑ l ∈ Finset.univ.erase k₀, A k₀ l * X l j‖ := norm_sub_le _ _
      _ ≤ ‖B k₀ j‖ + ∑ l ∈ Finset.univ.erase k₀, ‖A k₀ l * X l j‖ :=
        add_le_add le_rfl (norm_sum_le _ _)
      _ = ‖B k₀ j‖ + ∑ l ∈ Finset.univ.erase k₀, ‖A k₀ l‖ * ‖X l j‖ := by simp_rw [norm_mul]
  have hsum : ‖A k₀ k₀‖ * r k₀ ≤ (∑ j : n, ‖B k₀ j‖) + A.offDiagRowSum k₀ * r k₀ := by
    calc
      ‖A k₀ k₀‖ * r k₀ ≤ ∑ j : n, (‖B k₀ j‖ + ∑ l ∈ Finset.univ.erase k₀, ‖A k₀ l‖ * ‖X l j‖) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hentry j
      _ = (∑ j : n, ‖B k₀ j‖) + ∑ l ∈ Finset.univ.erase k₀, ‖A k₀ l‖ * r l := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]; simp_rw [← Finset.mul_sum, r]
      _ ≤ (∑ j : n, ‖B k₀ j‖) + A.offDiagRowSum k₀ * r k₀ := by
        rw [offDiagRowSum_def, Finset.sum_mul]; gcongr with l; exact hr_le l
  have hB_scale : ∑ j : n, ‖B k₀ j‖ ≤ (∑ j : n, ‖B k₀ j‖) * r k₀ :=
    le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hr1
  have hdom_k₀ : A.offDiagRowSum k₀ + ∑ j : n, ‖B k₀ j‖ < ‖A k₀ k₀‖ := by
    simpa [offDiagRowSum_fromBlocks_inl, fromBlocks_apply₁₁] using h (Sum.inl k₀)
  linarith [mul_lt_mul_of_pos_right hdom_k₀ (zero_lt_one.trans_le hr1)]

/-- Non-strict form of `IsStrictlyRowDiagDominant.sum_norm_inv_mul_lt_one_of_fromBlocks`. -/
theorem IsStrictlyRowDiagDominant.sum_norm_inv_mul_le_one_of_fromBlocks {A : Matrix m m K}
    {B : Matrix m n K} {C : Matrix n m K} {D : Matrix n n K}
    (h : (fromBlocks A B C D).IsStrictlyRowDiagDominant) (k : m) :
    ∑ j : n, ‖(A⁻¹ * B) k j‖ ≤ 1 := (h.sum_norm_inv_mul_lt_one_of_fromBlocks k).le

/-- **Carlson–Markham Schur-complement stability theorem**: if `Matrix.fromBlocks A B C D` is
strictly row diagonally dominant over `[NormedField K]`, then `D - C * A⁻¹ * B` is strictly row
diagonally dominant. -/
theorem IsStrictlyRowDiagDominant.schurComplement₁₁ {A : Matrix m m K} {B : Matrix m n K}
    {C : Matrix n m K} {D : Matrix n n K}
    (h : (fromBlocks A B C D).IsStrictlyRowDiagDominant) :
    (D - C * A⁻¹ * B).IsStrictlyRowDiagDominant := by
  rw [Matrix.mul_assoc]
  let X : Matrix m n K := A⁻¹ * B
  intro i
  have hoff_entry : ∀ j : n, ‖(D - C * X) i j‖ ≤ ‖D i j‖ + ∑ k : m, ‖C i k‖ * ‖X k j‖ := fun j ↦
    calc
      ‖(D - C * X) i j‖ = ‖D i j - ∑ k : m, C i k * X k j‖ := by
        rw [Matrix.sub_apply, Matrix.mul_apply]
      _ ≤ ‖D i j‖ + ‖∑ k : m, C i k * X k j‖ := norm_sub_le _ _
      _ ≤ ‖D i j‖ + ∑ k : m, ‖C i k * X k j‖ := add_le_add le_rfl (norm_sum_le _ _)
      _ = ‖D i j‖ + ∑ k : m, ‖C i k‖ * ‖X k j‖ := by simp_rw [norm_mul]
  have hdiag_entry : ‖D i i‖ ≤ ‖(D - C * X) i i‖ + ∑ k : m, ‖C i k‖ * ‖X k i‖ := by
    have heq : D i i = (D - C * X) i i + ∑ k : m, C i k * X k i := by
      rw [Matrix.sub_apply, Matrix.mul_apply, sub_add_cancel]
    calc
      ‖D i i‖ ≤ ‖(D - C * X) i i‖ + ‖∑ k : m, C i k * X k i‖ := by rw [heq]; exact norm_add_le _ _
      _ ≤ ‖(D - C * X) i i‖ + ∑ k : m, ‖C i k * X k i‖ := add_le_add le_rfl (norm_sum_le _ _)
      _ = ‖(D - C * X) i i‖ + ∑ k : m, ‖C i k‖ * ‖X k i‖ := by simp_rw [norm_mul]
  have hoff_sum : (D - C * X).offDiagRowSum i + ∑ k : m, ‖C i k‖ * ‖X k i‖ ≤
      D.offDiagRowSum i + ∑ k : m, ‖C i k‖ := by
    calc
      (D - C * X).offDiagRowSum i + ∑ k : m, ‖C i k‖ * ‖X k i‖ ≤
          (D.offDiagRowSum i + ∑ j ∈ Finset.univ.erase i, ∑ k : m, ‖C i k‖ * ‖X k j‖) +
            ∑ k : m, ‖C i k‖ * ‖X k i‖ := by
        gcongr; rw [offDiagRowSum_def, offDiagRowSum_def, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hoff_entry j
      _ = D.offDiagRowSum i + ∑ j : n, ∑ k : m, ‖C i k‖ * ‖X k j‖ := by
        rw [add_assoc, add_comm (∑ j ∈ _, _) (∑ k : m, _), Finset.add_sum_erase Finset.univ
          (fun j ↦ ∑ k : m, ‖C i k‖ * ‖X k j‖) (Finset.mem_univ i)]
      _ = D.offDiagRowSum i + ∑ k : m, ‖C i k‖ * (∑ j : n, ‖X k j‖) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ ≤ D.offDiagRowSum i + ∑ k : m, ‖C i k‖ := by
        gcongr with k
        exact mul_le_of_le_one_right (norm_nonneg _) (h.sum_norm_inv_mul_le_one_of_fromBlocks k)
  have hdom_inr : (∑ k : m, ‖C i k‖) + D.offDiagRowSum i < ‖D i i‖ := by
    simpa [offDiagRowSum_fromBlocks_inr, fromBlocks_apply₂₂] using h (Sum.inr i)
  linarith

/-- Strict row diagonal dominance of `fromBlocks A B C D` implies `IsUnit (D - C * A⁻¹ * B)`. -/
theorem IsStrictlyRowDiagDominant.isUnit_schurComplement₁₁ {A : Matrix m m K} {B : Matrix m n K}
    {C : Matrix n m K} {D : Matrix n n K}
    (h : (fromBlocks A B C D).IsStrictlyRowDiagDominant) : IsUnit (D - C * A⁻¹ * B) :=
  h.schurComplement₁₁.isUnit

/-- Complementary Carlson–Markham Schur-complement stability: if `Matrix.fromBlocks A B C D` is
strictly row diagonally dominant over `[NormedField K]`, then `A - B * D⁻¹ * C` is strictly row
diagonally dominant. -/
theorem IsStrictlyRowDiagDominant.schurComplement₂₂ {A : Matrix m m K} {B : Matrix m n K}
    {C : Matrix n m K} {D : Matrix n n K}
    (h : (fromBlocks A B C D).IsStrictlyRowDiagDominant) :
    (A - B * D⁻¹ * C).IsStrictlyRowDiagDominant := by
  have hswap : (fromBlocks D C B A).IsStrictlyRowDiagDominant := by
    simpa [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap] using
      (isStrictlyRowDiagDominant_submatrix_equiv (fromBlocks A B C D) (Equiv.sumComm n m)).mpr h
  exact hswap.schurComplement₁₁

end CarlsonMarkham

/-! ### Concrete `[Nontrivial]` witnesses and counterexamples -/

section Witnesses

/-- Concrete `2 × 2` real witness: `Matrix.of ![![3, -1], ![-1, 3]]` is both strictly row
diagonally dominant and positive definite. -/
theorem isStrictlyRowDiagDominant_and_posDef_twoByTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), -1], ![-1, 3]]
    A.IsStrictlyRowDiagDominant ∧ A.PosDef := by
  dsimp only
  have hdom : (Matrix.of ![![(3 : ℝ), -1], ![-1, 3]]).IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [offDiagRowSum_def, Fin.sum_univ_two]
  have hH : (Matrix.of ![![(3 : ℝ), -1], ![-1, 3]]).IsHermitian :=
    IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hdiag : ∀ i : Fin 2, 0 ≤ RCLike.re (Matrix.of ![![(3 : ℝ), -1], ![-1, 3]] i i) := fun i ↦ by
    fin_cases i <;> norm_num
  exact ⟨hdom, hH.posDef_of_isStrictlyRowDiagDominant hdiag hdom⟩

/-- Concrete `2 × 2` real boundary witness: `Matrix.of ![![1, -1], ![-1, 1]]` is weakly row
diagonally dominant and positive semidefinite, but fails strict row diagonal dominance and has
determinant zero. -/
theorem isRowDiagDominant_and_det_eq_zero_twoByTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]
    A.IsRowDiagDominant ∧ A.PosSemidef ∧ ¬ A.IsStrictlyRowDiagDominant ∧ A.det = 0 := by
  dsimp only
  have hdom : (Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]).IsRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [offDiagRowSum_def, Fin.sum_univ_two]
  have hH : (Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]).IsHermitian :=
    IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hdiag : ∀ i : Fin 2, 0 ≤ RCLike.re (Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] i i) := fun i ↦ by
    fin_cases i <;> norm_num
  have hnot : ¬ (Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]).IsStrictlyRowDiagDominant := fun hs ↦ by
    have h0 := hs 0; simp [offDiagRowSum_def, Fin.sum_univ_two] at h0
  exact ⟨hdom, hH.posSemidef_of_isRowDiagDominant hdiag hdom, hnot, by rw [det_fin_two]; norm_num⟩

/-- Concrete `2 × 2` real swap witness: `Matrix.of ![![0, 1], ![1, 0]]` is neither weakly row nor
weakly column diagonally dominant. -/
theorem not_isRowDiagDominant_swap_twoByTwo :
    ¬ (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).IsRowDiagDominant ∧
      ¬ (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).IsColDiagDominant := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h 0; simp [offDiagRowSum_def, Fin.sum_univ_two] at h0; linarith
  · have h0 := h 0; simp [offDiagColSum_def, Fin.sum_univ_two] at h0; linarith

/-- Concrete `2 × 2` real witness: `Matrix.of ![![2, -3], ![0, 4]]` is strictly column diagonally
dominant but not weakly row diagonally dominant. -/
theorem isStrictlyColDiagDominant_not_row_twoByTwo :
    (Matrix.of ![![(2 : ℝ), -3], ![0, 4]]).IsStrictlyColDiagDominant ∧
      ¬ (Matrix.of ![![(2 : ℝ), -3], ![0, 4]]).IsRowDiagDominant := by
  refine ⟨fun j ↦ ?_, fun h ↦ ?_⟩
  · fin_cases j
    · simp [offDiagColSum_def, Fin.sum_univ_two]
    · simp [offDiagColSum_def, Fin.sum_univ_two]; norm_num
  · have h0 := h 0; simp [offDiagRowSum_def, Fin.sum_univ_two] at h0; norm_num at h0

/-- Concrete `3 × 3` real Taussky tridiagonal witness:
`A = Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 2]]` is weakly row diagonally dominant, fails
both strict row and strict column diagonal dominance, satisfies `A.offDiagRowSum 2 < ‖A 2 2‖` with
strongly connected `A.OffDiagAdj`, and is invertible and positive definite by Taussky's theorem. -/
theorem isRowDiagDominant_and_posDef_taussky_threeByThree :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), -1, 0], ![-1, 2, -1], ![0, -1, 2]]
    A.IsRowDiagDominant ∧ ¬ A.IsStrictlyRowDiagDominant ∧ ¬ A.IsStrictlyColDiagDominant ∧
      A.offDiagRowSum 2 < ‖A 2 2‖ ∧ (∀ i j : Fin 3, Relation.ReflTransGen A.OffDiagAdj i j) ∧
      IsUnit A ∧ A.PosDef := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), -1, 0], ![-1, 2, -1], ![0, -1, 2]]
  have hH : A.IsHermitian := IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hdiag : ∀ i : Fin 3, 0 ≤ RCLike.re (A i i) := fun i ↦ by fin_cases i <;> norm_num [A]
  have hdom : A.IsRowDiagDominant := fun i ↦ by
    fin_cases i
    · simp [A, offDiagRowSum_def, Fin.sum_univ_three]
    · simp [A, offDiagRowSum_def, Fin.sum_univ_three]; norm_num
    · simp [A, offDiagRowSum_def, Fin.sum_univ_three]
  have hnot_row : ¬ A.IsStrictlyRowDiagDominant := fun hs ↦ by
    have h0 := hs 0; simp [A, offDiagRowSum_def, Fin.sum_univ_three] at h0
  have hnot_col : ¬ A.IsStrictlyColDiagDominant :=
    fun hcol ↦ hnot_row (hH.isStrictlyColDiagDominant_iff.mp hcol)
  have h01 : A.OffDiagAdj 0 1 := by simp [A, OffDiagAdj]
  have h10 : A.OffDiagAdj 1 0 := by simp [A, OffDiagAdj]
  have h12 : A.OffDiagAdj 1 2 := by simp [A, OffDiagAdj]
  have h21 : A.OffDiagAdj 2 1 := by simp [A, OffDiagAdj]
  have hconn : ∀ i j : Fin 3, Relation.ReflTransGen A.OffDiagAdj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [.refl, .single h01, .tail (.single h01) h12, .single h10, .refl, .single h12,
      .tail (.single h21) h10, .single h21, .refl]
  have hrow2 : A.offDiagRowSum 2 < ‖A 2 2‖ := by simp [A, offDiagRowSum_def, Fin.sum_univ_three]
  exact ⟨hdom, hnot_row, hnot_col, hrow2, hconn,
    isUnit_of_isRowDiagDominant_of_stronglyConnected hdom hconn (Or.inr ⟨2, hrow2⟩),
    hH.posDef_of_isRowDiagDominant_of_stronglyConnected hdiag hdom hconn (Or.inr ⟨2, hrow2⟩)⟩

/-- Non-vacuity witness: there exists a strictly row dominant positive definite `2 × 2` matrix. -/
theorem exists_isStrictlyRowDiagDominant_and_posDef :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsStrictlyRowDiagDominant ∧ A.PosDef :=
  ⟨Matrix.of ![![(3 : ℝ), -1], ![-1, 3]], isStrictlyRowDiagDominant_and_posDef_twoByTwo⟩

/-- Non-tautology witness: there exists a `2 × 2` real matrix that is not weakly row dominant. -/
theorem exists_not_isRowDiagDominant : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsRowDiagDominant :=
  ⟨Matrix.of ![![(0 : ℝ), 1], ![1, 0]], not_isRowDiagDominant_swap_twoByTwo.1⟩

/-- Independence witness on `Matrix (Fin 2) (Fin 2) ℝ`: there exists a `2 × 2` real matrix that is
strictly column diagonally dominant but not weakly row diagonally dominant. -/
theorem exists_isStrictlyColDiagDominant_and_not_isRowDiagDominant :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsStrictlyColDiagDominant ∧ ¬ A.IsRowDiagDominant :=
  ⟨Matrix.of ![![(2 : ℝ), -3], ![0, 4]], isStrictlyColDiagDominant_not_row_twoByTwo⟩

/-- Boundary separation witness on `Matrix (Fin 2) (Fin 2) ℝ`: weak row diagonal dominance and
positive semidefiniteness do not imply strict row diagonal dominance or nonzero determinant. -/
theorem exists_isRowDiagDominant_not_strict_and_det_eq_zero :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsRowDiagDominant ∧ A.PosSemidef ∧ ¬ A.IsStrictlyRowDiagDominant ∧ A.det = 0 :=
  ⟨Matrix.of ![![(1 : ℝ), -1], ![-1, 1]], isRowDiagDominant_and_det_eq_zero_twoByTwo⟩

/-- Taussky separation witness on `Matrix (Fin 3) (Fin 3) ℝ`: there exists a weakly row diagonally
dominant `3 × 3` real matrix that is neither strictly row nor strictly column diagonally dominant,
yet is invertible and positive definite. -/
theorem exists_isRowDiagDominant_not_strict_and_posDef :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsRowDiagDominant ∧ ¬ A.IsStrictlyRowDiagDominant ∧ ¬ A.IsStrictlyColDiagDominant ∧
        IsUnit A ∧ A.PosDef := by
  obtain ⟨hdom, hnr, hnc, _, _, hunit, hpos⟩ := isRowDiagDominant_and_posDef_taussky_threeByThree
  exact ⟨Matrix.of ![![(1 : ℝ), -1, 0], ![-1, 2, -1], ![0, -1, 2]], hdom, hnr, hnc, hunit, hpos⟩

end Witnesses

end Matrix
