module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Substochastic Matrices, Seneta's Theorem, Resolvent Neumann Series, and Primitive Power Limits

Spectral, resolvent, and power-limit theory for finite-dimensional nonnegative, row-substochastic,
and row-stochastic matrices over `ℝ` (and ordered rings where applicable), reusing
`Mathlib.LinearAlgebra.Matrix.Stochastic`, `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`,
`TauCeti`'s irreducible Perron–Frobenius theory, `WeightedLaplacian`, `ConsensusProjection`,
`NonnegCyclic`, and `PerronReducible`:

1. **Complete consensus matrix**: `Matrix.completeConsensus ι` (entries `(Fintype.card ι : ℝ)⁻¹`,
   empty matrix when `IsEmpty ι`), symmetry, relation to `consensusProjMatrix`, row/column
   stochasticity, idempotence, exact `charpoly`, and real eigenvalue characterization.
2. **Row-substochastic matrices & walk-to-power bridge**: `IsRowSubstochastic`,
   `IsStrictlyRowSubstochastic`, closure laws, row-sum antitonicity along powers,
   `ReflTransGen`/`TransGen` walk-to-power equivalences on `A.supportDigraph`, exact irreducibility
   bridges (both general and `[Nontrivial ι]`), and principal submatrix row-sum contraction.
3. **Seneta's theorem & resolvent Neumann series**: uniform power row-sum contraction,
   `perronRoot A < 1` (covering both empty and nonempty `ι`), convergence `(μ⁻¹ ^ k) • A ^ k → 0`,
   invertibility of `μ • 1 - A` via the telescoping Neumann series `∑' k, (μ⁻¹ ^ (k + 1)) • A ^ k`,
   entrywise nonnegativity and (for irreducible `A`) strict positivity, plus `μ = 1` cases.
4. **Primitive Perron–Frobenius power limits**: `matrixPeriod A = 1` under a positive diagonal
   entry, `IsPrimitive ↔ IsIrreducible ∧ matrixPeriod = 1`, power limits
   `(r⁻¹ ^ t) • A ^ t → vecMulVec u v` for arbitrary `r > 0`, and row-stochastic stationary-vector
   uniqueness and sign-independent recovery `(∑ k, ν k)⁻¹ • ν = π`.
5. **Concrete witnesses**: `completeConsensus (Fin 2)` spectrum, `Fin 1` sharpness of
   `[Nontrivial ι]`, a strictly row-substochastic `Fin 2` matrix with explicit positive resolvent,
   and an asymmetric row-stochastic `Fin 2` witness with negative left `1`-eigenvector recovery.
-/

@[expose] public section

open Filter Polynomial
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Complete consensus (uniform averaging) matrix -/

section CompleteConsensus

/-- Uniform averaging (complete consensus) matrix on `ι` with entries `(Fintype.card ι : ℝ)⁻¹`
(degenerating to the empty matrix when `ι` is empty). -/
noncomputable def completeConsensus (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  fun _ _ ↦ (Fintype.card ι : ℝ)⁻¹

theorem completeConsensus_def (ι : Type*) [Fintype ι] :
    completeConsensus ι = fun _ _ ↦ (Fintype.card ι : ℝ)⁻¹ := rfl
@[simp] theorem transpose_completeConsensus (ι : Type*) [Fintype ι] :
    (completeConsensus ι)ᵀ = completeConsensus ι := rfl
/-- `completeConsensus ι` is symmetric. -/
theorem isSymm_completeConsensus (ι : Type*) [Fintype ι] : (completeConsensus ι).IsSymm := rfl
/-- Rank-one factorization `completeConsensus ι = 1 ⬝ (card ι)⁻¹`. -/
theorem completeConsensus_eq_vecMulVec (ι : Type*) [Fintype ι] :
    completeConsensus ι = vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  ext i j; simp [completeConsensus, vecMulVec_apply]

variable {ι : Type*} [Fintype ι]

@[simp, grind =] theorem completeConsensus_apply (i j : ι) :
    completeConsensus ι i j = (Fintype.card ι : ℝ)⁻¹ := rfl
/-- `completeConsensus ι` is the complementary orthogonal projector `1 - consensusProjMatrix ι`. -/
theorem completeConsensus_eq_one_sub_consensusProjMatrix [DecidableEq ι] :
    completeConsensus ι = 1 - consensusProjMatrix ι := by
  ext i j; simp [consensusProjMatrix_apply, Matrix.one_apply]
/-- Column-vector action of `completeConsensus ι` computes the uniform average of entries. -/
theorem completeConsensus_mulVec_apply (x : ι → ℝ) (i : ι) :
    (completeConsensus ι *ᵥ x) i = (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j := by
  simp only [mulVec, dotProduct, completeConsensus_apply, ← Finset.mul_sum]
/-- Row-vector action of `completeConsensus ι` computes the uniform average of entries. -/
theorem vecMul_completeConsensus_apply (x : ι → ℝ) (j : ι) :
    (x ᵥ* completeConsensus ι) j = (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i := by
  simp only [vecMul, dotProduct, completeConsensus_apply, ← Finset.sum_mul, mul_comm]

/-- On any finite domain, `completeConsensus ι *ᵥ 1 = 1` (vacuously on empty `ι`). -/
@[simp] theorem completeConsensus_mulVec_one : completeConsensus ι *ᵥ 1 = 1 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => ext i; exact isEmptyElim i
  | inr _ =>
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext i; rw [completeConsensus_mulVec_apply, Pi.one_apply]
    simp [Finset.sum_const, nsmul_eq_mul, hne]

@[simp] theorem one_vecMul_completeConsensus : 1 ᵥ* completeConsensus ι = 1 := by
  rw [← mulVec_transpose, transpose_completeConsensus, completeConsensus_mulVec_one]
/-- `completeConsensus ι` is row-stochastic. -/
theorem completeConsensus_mem_rowStochastic [DecidableEq ι] :
    completeConsensus ι ∈ rowStochastic ℝ ι :=
  ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), completeConsensus_mulVec_one⟩
/-- `completeConsensus ι` is column-stochastic. -/
theorem completeConsensus_mem_colStochastic [DecidableEq ι] :
    completeConsensus ι ∈ colStochastic ℝ ι :=
  ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), one_vecMul_completeConsensus⟩

/-- `completeConsensus ι` is idempotent. -/
@[simp] theorem completeConsensus_mul_self :
    completeConsensus ι * completeConsensus ι = completeConsensus ι := by
  cases isEmpty_or_nonempty ι with
  | inl _ => ext i; exact isEmptyElim i
  | inr _ =>
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext i j; simp only [Matrix.mul_apply, completeConsensus_apply, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; field_simp [hne]

/-- Every positive natural power of `completeConsensus ι` equals `completeConsensus ι`. -/
theorem completeConsensus_pow [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) :
    completeConsensus ι ^ k = completeConsensus ι := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, completeConsensus_mul_self]

/-- Kernel characterization: `completeConsensus ι *ᵥ x = 0` iff `∑ i, x i = 0`. -/
theorem completeConsensus_mulVec_eq_zero_iff (x : ι → ℝ) :
    completeConsensus ι *ᵥ x = 0 ↔ ∑ i, x i = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [funext_iff]
  | inr _ =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hne : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    refine ⟨fun hx ↦ ?_, fun hx ↦ by ext i; rw [completeConsensus_mulVec_apply, hx, mul_zero]; rfl⟩
    have h0 := congrFun hx i₀; rw [completeConsensus_mulVec_apply, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne

/-- Characteristic polynomial of `completeConsensus ι` on a nonempty finite index type. -/
theorem charpoly_completeConsensus [DecidableEq ι] [Nonempty ι] :
    (completeConsensus ι).charpoly = (X - 1) * X ^ (Fintype.card ι - 1) := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdot : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) = 1 := by
    simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hne
  rw [completeConsensus_eq_vecMulVec, charpoly_vecMulVec, hdot, one_smul,
    show (X : ℝ[X]) ^ Fintype.card ι = X * X ^ (Fintype.card ι - 1) by
      rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]]
  ring

/-- Real eigenvalues of `completeConsensus ι` on a nonempty finite index type:
`1` always, and `0` if and only if `2 ≤ Fintype.card ι`. -/
theorem exists_mulVec_eq_smul_completeConsensus_iff [Nonempty ι] (μ : ℝ) :
    (∃ v : ι → ℝ, v ≠ 0 ∧ completeConsensus ι *ᵥ v = μ • v) ↔
      μ = 1 ∨ (2 ≤ Fintype.card ι ∧ μ = 0) := by
  constructor
  · rintro ⟨v, hv0, hv⟩
    by_cases hsum : ∑ i, v i = 0
    · right
      have hμv : μ • v = 0 := by rw [← hv, (completeConsensus_mulVec_eq_zero_iff v).mpr hsum]
      refine ⟨?_, (smul_eq_zero.mp hμv).resolve_right hv0⟩
      by_contra hlt
      have _ : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
      have hu : (Finset.univ : Finset ι) = {i} := by ext j; simp [Subsingleton.elim j i]
      rw [hu, Finset.sum_singleton] at hsum; exact hi hsum
    · left
      have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hs : ∑ i, (completeConsensus ι *ᵥ v) i = ∑ i, (μ • v) i :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hv i
      simp only [completeConsensus_mulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hs
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hs
      exact mul_right_cancel₀ hsum (by linarith)
  · rintro (rfl | ⟨hcard, rfl⟩)
    · obtain ⟨i₀⟩ := ‹Nonempty ι›; exact ⟨1, fun h ↦ one_ne_zero (congrFun h i₀), by simp⟩
    · classical
      have _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
      let v : ι → ℝ := Pi.single i₀ (1 : ℝ) - Pi.single i₁ (1 : ℝ)
      exact ⟨v, fun h ↦ by simpa [v, Pi.single_eq_of_ne hne] using congrFun h i₀,
        by rw [zero_smul, (completeConsensus_mulVec_eq_zero_iff v).mpr
          (by simp [v, Finset.sum_sub_distrib])]⟩

/-- Real roots of `(completeConsensus ι).charpoly` coincide with its eigenvalues. -/
theorem isRoot_charpoly_completeConsensus_iff [DecidableEq ι] [Nonempty ι] (μ : ℝ) :
    (completeConsensus ι).charpoly.IsRoot μ ↔ μ = 1 ∨ (2 ≤ Fintype.card ι ∧ μ = 0) := by
  rw [Polynomial.IsRoot, charpoly_completeConsensus]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, mul_eq_zero, sub_eq_zero,
    pow_eq_zero_iff']
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨r, _⟩ ↦ Or.inr ⟨by omega, r⟩,
    fun h ↦ h.elim Or.inl fun ⟨_, r⟩ ↦ Or.inr ⟨r, by omega⟩⟩

end CompleteConsensus

/-! ### 2. Row-substochastic matrices, walk-to-power bridge, and submatrix contraction -/

section RowSubstochastic

variable {ι : Type*} [Fintype ι]

/-- A square real matrix `A` is row-substochastic if all entries are nonnegative and every row sum
is at most `1`. -/
def IsRowSubstochastic (A : Matrix ι ι ℝ) : Prop := (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j ≤ 1
theorem isRowSubstochastic_def (A : Matrix ι ι ℝ) :
    A.IsRowSubstochastic ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j ≤ 1 := Iff.rfl
@[grind =] theorem isRowSubstochastic_iff {A : Matrix ι ι ℝ} :
    A.IsRowSubstochastic ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j ≤ 1 := Iff.rfl
theorem IsRowSubstochastic.nonneg {A : Matrix ι ι ℝ} (hA : A.IsRowSubstochastic) (i j : ι) :
    0 ≤ A i j := hA.1 i j
theorem IsRowSubstochastic.rowSum_le_one {A : Matrix ι ι ℝ} (hA : A.IsRowSubstochastic) (i : ι) :
    ∑ j, A i j ≤ 1 := hA.2 i
theorem IsRowSubstochastic.le_one {A : Matrix ι ι ℝ} (hA : A.IsRowSubstochastic) (i j : ι) :
    A i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ hA.nonneg i k) (Finset.mem_univ j)).trans (hA.rowSum_le_one i)
@[simp] theorem isRowSubstochastic_zero : (0 : Matrix ι ι ℝ).IsRowSubstochastic :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩
@[simp] theorem isRowSubstochastic_one [DecidableEq ι] : (1 : Matrix ι ι ℝ).IsRowSubstochastic :=
  ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
    fun i ↦ by simp [Matrix.one_apply]⟩
/-- Every row-stochastic matrix is row-substochastic. -/
theorem IsRowSubstochastic.of_mem_rowStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) : A.IsRowSubstochastic :=
  ⟨fun _ _ ↦ nonneg_of_mem_rowStochastic hA, fun i ↦ (sum_row_of_mem_rowStochastic hA i).le⟩

/-- Right multiplication by a row-substochastic matrix does not increase row sums of a nonnegative
matrix. -/
theorem IsRowSubstochastic.rowSum_mul_le {A B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hA : A.IsRowSubstochastic) (i : ι) :
    ∑ j, (B * A) i j ≤ ∑ k, B i k := by
  calc ∑ j, (B * A) i j = ∑ k, B i k * ∑ j, A k j := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ k, B i k * 1 := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hA.rowSum_le_one k) (hB i k)
    _ = ∑ k, B i k := by simp

/-- The product of two row-substochastic matrices is row-substochastic. -/
theorem IsRowSubstochastic.mul {A B : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (hB : B.IsRowSubstochastic) : (A * B).IsRowSubstochastic :=
  ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.nonneg i k) (hB.nonneg k j),
    fun i ↦ (hB.rowSum_mul_le hA.nonneg i).trans (hA.rowSum_le_one i)⟩

/-- Natural-number powers of a row-substochastic matrix are row-substochastic. -/
theorem IsRowSubstochastic.pow [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) : ∀ k : ℕ, (A ^ k).IsRowSubstochastic
  | 0 => by simp
  | k + 1 => by rw [pow_succ]; exact (hA.pow k).mul hA

/-- Any principal submatrix of a row-substochastic matrix is row-substochastic. -/
theorem IsRowSubstochastic.submatrixClass {A : Matrix ι ι ℝ} (hA : A.IsRowSubstochastic)
    (S : Set ι) [Fintype S] : (Matrix.submatrixClass A S).IsRowSubstochastic :=
  ⟨fun i j ↦ hA.nonneg i.1 j.1, fun i ↦ by
    calc ∑ j : S, Matrix.submatrixClass A S i j
        = ∑ j ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.coe_injective⟩, A i.1 j := by
            rw [Finset.sum_map]; rfl
      _ ≤ ∑ j : ι, A i.1 j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ ↦ hA.nonneg i.1 l
      _ ≤ 1 := hA.rowSum_le_one i.1⟩

/-- Row sums of consecutive powers of a row-substochastic matrix are nonincreasing. -/
theorem IsRowSubstochastic.rowSum_pow_succ_le [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (i : ι) (k : ℕ) :
    ∑ j, (A ^ (k + 1)) i j ≤ ∑ j, (A ^ k) i j := by
  rw [pow_succ]; exact hA.rowSum_mul_le (hA.pow k).nonneg i

/-- For a row-substochastic matrix, each row sum of `A ^ k` is antitone in `k`. -/
theorem IsRowSubstochastic.rowSum_pow_antitone [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (i : ι) : Antitone (fun k : ℕ ↦ ∑ j, (A ^ k) i j) :=
  antitone_nat_of_succ_le (hA.rowSum_pow_succ_le i)

/-- A square real matrix `A` is strictly row-substochastic if it is row-substochastic and at least
one row sum is strictly less than `1`. -/
def IsStrictlyRowSubstochastic (A : Matrix ι ι ℝ) : Prop :=
  A.IsRowSubstochastic ∧ ∃ i, ∑ j, A i j < 1
theorem isStrictlyRowSubstochastic_def (A : Matrix ι ι ℝ) :
    A.IsStrictlyRowSubstochastic ↔ A.IsRowSubstochastic ∧ ∃ i, ∑ j, A i j < 1 := Iff.rfl
@[grind =] theorem isStrictlyRowSubstochastic_iff {A : Matrix ι ι ℝ} :
    A.IsStrictlyRowSubstochastic ↔ A.IsRowSubstochastic ∧ ∃ i, ∑ j, A i j < 1 := Iff.rfl
theorem IsStrictlyRowSubstochastic.isRowSubstochastic {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyRowSubstochastic) : A.IsRowSubstochastic := hA.1
theorem IsStrictlyRowSubstochastic.exists_rowSum_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyRowSubstochastic) : ∃ i, ∑ j, A i j < 1 := hA.2
/-- A strictly row-substochastic matrix is not row-stochastic. -/
theorem IsStrictlyRowSubstochastic.not_mem_rowStochastic [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsStrictlyRowSubstochastic) : A ∉ rowStochastic ℝ ι := fun hsto ↦
  let ⟨i, hi⟩ := hA.exists_rowSum_lt_one; hi.ne (sum_row_of_mem_rowStochastic hsto i)

end RowSubstochastic

section WalkPowerBridge

section IrreducibleSupport
variable {ι R : Type*} [Ring R] [LinearOrder R]

private lemma exists_pos_path_iff_transGen {A : Matrix ι ι R} {i j : ι} :
    (let _ : Quiver ι := A.toQuiver; ∃ p : Quiver.Path i j, 0 < p.length) ↔
      Relation.TransGen A.supportDigraph.Adj i j := by
  let _ : Quiver ι := A.toQuiver
  constructor
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact absurd hp (lt_irrefl 0)
    | @cons b c q e ih =>
      cases q with
      | nil => exact .single e.down
      | cons _ _ => exact (ih (Nat.succ_pos _)).tail e.down
  · intro h
    induction h with
    | single hab => exact ⟨Quiver.Path.nil.cons (PLift.up hab), Nat.one_pos⟩
    | tail _ hbc ih => obtain ⟨p, _⟩ := ih; exact ⟨p.cons (PLift.up hbc), Nat.succ_pos _⟩

/-- A nonnegative square matrix is irreducible iff every pair of vertices is joined by a
positive-length directed walk in `A.supportDigraph` (no finiteness assumption needed). -/
theorem isIrreducible_iff_forall_transGen {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ ∀ i j, Relation.TransGen A.supportDigraph.Adj i j := by
  rw [isIrreducible_iff]
  exact ⟨fun ⟨_, hc⟩ i j ↦ exists_pos_path_iff_transGen.mp (hc i j),
    fun h ↦ ⟨hA, fun i j ↦ exists_pos_path_iff_transGen.mpr (h i j)⟩⟩

/-- Every irreducible matrix has a strongly connected support digraph. -/
theorem IsIrreducible.isStronglyConnected_supportDigraph {A : Matrix ι ι R}
    (hA : A.IsIrreducible) : A.supportDigraph.IsStronglyConnected := fun i j ↦
  ((isIrreducible_iff_forall_transGen hA.nonneg).mp hA i j).to_reflTransGen

/-- Exact irreducibility criterion for all index types: `A` is irreducible iff `A.supportDigraph`
is strongly connected and every row has a strictly positive entry. -/
theorem isIrreducible_iff_isStronglyConnected_and_exists_pos {A : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ A.supportDigraph.IsStronglyConnected ∧ ∀ i, ∃ j, 0 < A i j := by
  rw [isIrreducible_iff_forall_transGen hA]
  refine ⟨fun h ↦ ⟨fun i j ↦ (h i j).to_reflTransGen, fun i ↦ ?_⟩, fun ⟨hc, hp⟩ i j ↦ ?_⟩
  · obtain ⟨j, hij, _⟩ := Relation.TransGen.head'_iff.mp (h i i); exact ⟨j, hij⟩
  · obtain ⟨k, hik⟩ := hp i; exact Relation.TransGen.head' hik (hc k j)

/-- On a nontrivial index type (`card ι ≥ 2`), irreducibility of a nonnegative matrix is equivalent
to strong connectivity of its support digraph. -/
theorem isIrreducible_iff_isStronglyConnected_supportDigraph [Nontrivial ι] {A : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) : A.IsIrreducible ↔ A.supportDigraph.IsStronglyConnected := by
  rw [isIrreducible_iff_isStronglyConnected_and_exists_pos hA]
  refine ⟨And.left, fun hc ↦ ⟨hc, fun i ↦ ?_⟩⟩
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨k, hik, _⟩ := Relation.TransGen.head'_iff.mp
    ((Relation.reflTransGen_iff_eq_or_transGen.mp (hc i j)).resolve_left hij)
  exact ⟨k, hik⟩

end IrreducibleSupport

section OrderedSemiring
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [LinearOrder R]
  [IsStrictOrderedRing R]

private lemma mul_pos_step {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} {i l j : ι}
    (hl : 0 < (A ^ k) i l) (hlj : 0 < A l j) : 0 < (A ^ (k + 1)) i j := by
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (pow_apply_nonneg hA k i m) (hA m j))
    ⟨l, Finset.mem_univ l, mul_pos hl hlj⟩

private lemma exists_mid_of_pow_succ_pos {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) {k : ℕ}
    {i j : ι} (hpos : 0 < (A ^ (k + 1)) i j) : ∃ l : ι, 0 < (A ^ k) i l ∧ 0 < A l j := by
  rw [pow_succ, Matrix.mul_apply] at hpos
  obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun m _ ↦
    mul_nonneg (pow_apply_nonneg hA k i m) (hA m j)).mp hpos
  exact ⟨l, lt_of_le_of_ne (pow_apply_nonneg hA k i l) fun h0 ↦ by simp [← h0] at hl,
    lt_of_le_of_ne (hA l j) fun h0 ↦ by simp [← h0] at hl⟩

/-- Reachability in `A.supportDigraph` (zero or more steps) is equivalent to positivity of some
power `(A ^ k) i j`. -/
theorem reflTransGen_supportDigraph_iff_exists_pow_pos {A : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) (i j : ι) :
    Relation.ReflTransGen A.supportDigraph.Adj i j ↔ ∃ k : ℕ, 0 < (A ^ k) i j := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ hbc ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, mul_pos_step hA hk hbc⟩
  · rintro ⟨k, hk⟩
    induction k generalizing i j with
    | zero => by_cases hij : i = j <;> [subst hij; simp [hij] at hk]; exact .refl
    | succ k ih =>
      obtain ⟨l, hl, hlj⟩ := exists_mid_of_pow_succ_pos hA hk; exact (ih i l hl).tail hlj

/-- Positive-length reachability in `A.supportDigraph` is equivalent to positivity of `(A ^ k) i j`
for some `k > 0`. -/
theorem transGen_supportDigraph_iff_exists_pow_pos {A : Matrix ι ι R}
    (hA : ∀ i j, 0 ≤ A i j) (i j : ι) :
    Relation.TransGen A.supportDigraph.Adj i j ↔ ∃ k : ℕ, 0 < k ∧ 0 < (A ^ k) i j := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk_pos, hk⟩ ↦ ?_⟩
  · induction h with
    | single hab => exact ⟨1, Nat.one_pos, by simpa using hab⟩
    | tail _ hbc ih =>
      obtain ⟨k, _, hk⟩ := ih; exact ⟨k + 1, Nat.succ_pos k, mul_pos_step hA hk hbc⟩
  · cases k with
    | zero => exact absurd hk_pos (lt_irrefl 0)
    | succ m =>
      obtain ⟨l, hl, hlj⟩ := exists_mid_of_pow_succ_pos hA hk
      exact Relation.TransGen.tail'
        ((reflTransGen_supportDigraph_iff_exists_pow_pos hA i l).mpr ⟨m, hl⟩) hlj

end OrderedSemiring

/-- **Principal submatrix row-sum contraction**: if `A` is row-substochastic, `S ⊆ ι`, and state
`i : S` reaches some `j ∉ S` in `A.supportDigraph`, then some positive power of
`submatrixClass A S` has `i`-th row sum strictly less than `1`. -/
theorem exists_pow_rowSum_lt_one_of_reaches_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsRowSubstochastic) (S : Set ι) [Fintype S] (i : S)
    (hreach : ∃ j ∉ S, Relation.ReflTransGen A.supportDigraph.Adj i.1 j) :
    ∃ p : ℕ, 0 < p ∧ ∑ l : S, ((submatrixClass A S) ^ p) i l < 1 := by
  obtain ⟨j, hjS, hrt⟩ := hreach
  obtain ⟨p, hp_pos, hp_entry⟩ := (transGen_supportDigraph_iff_exists_pow_pos hA.nonneg i.1 j).mp
    ((Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left fun h ↦ hjS (h ▸ i.2))
  refine ⟨p, hp_pos, ?_⟩
  let T : Finset ι := (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.coe_injective⟩
  have hjT : j ∉ T := fun hmem ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem; exact hjS (hx ▸ x.2)
  have hsum_le : ∑ l : S, ((submatrixClass A S) ^ p) i l ≤ ∑ l ∈ T, (A ^ p) i.1 l := by
    calc ∑ l : S, ((submatrixClass A S) ^ p) i l
        ≤ ∑ l : S, (A ^ p) i.1 l.1 :=
          Finset.sum_le_sum fun l _ ↦ pow_submatrixClass_le_of_nonneg hA.nonneg S p i l
      _ = ∑ l ∈ T, (A ^ p) i.1 l := by rw [Finset.sum_map]; rfl
  have hinsert : (A ^ p) i.1 j + ∑ l ∈ T, (A ^ p) i.1 l ≤ ∑ l : ι, (A ^ p) i.1 l := by
    rw [← Finset.sum_insert hjT]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun l _ _ ↦ (hA.pow p).nonneg i.1 l
  linarith [(hA.pow p).rowSum_le_one i.1]

end WalkPowerBridge

/-! ### 3. Seneta's theorem and general resolvent Neumann series -/

section SenetaAndResolvent

/-- On an empty index type, the Perron root of any real matrix is `0`. -/
theorem perronRoot_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (A : Matrix ι ι ℝ) :
    perronRoot A = 0 := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, Subsingleton.elim (A.map Complex.ofReal) 0, gelfandRadius_zero]

section SenetaDecidable
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Row-sum uniformity**: if every row of a row-substochastic matrix `A` contracts strictly below
`1` at some positive power `p i`, then a single positive power `P` strictly contracts all rows. -/
theorem IsRowSubstochastic.exists_pow_forall_rowSum_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (h : ∀ i : ι, ∃ p : ℕ, 0 < p ∧ ∑ j, (A ^ p) i j < 1) :
    ∃ P : ℕ, 0 < P ∧ ∀ i : ι, ∑ j, (A ^ P) i j < 1 := by
  choose p _ hp_lt using h
  refine ⟨max 1 (Finset.univ.sup p), lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun i ↦ ?_⟩
  exact (hA.rowSum_pow_antitone i
    ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))).trans_lt (hp_lt i)

/-- **Seneta's theorem**: if `A` is row-substochastic and every row has some positive power with
row sum strictly less than `1`, then `perronRoot A < 1` (covering both empty and nonempty `ι`). -/
theorem perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsRowSubstochastic) (h : ∀ i : ι, ∃ p : ℕ, 0 < p ∧ ∑ j, (A ^ p) i j < 1) :
    perronRoot A < 1 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => rw [perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  | inr _ =>
    obtain ⟨P, hP_pos, hP_lt⟩ := hA.exists_pow_forall_rowSum_lt_one h
    have hpow : perronRoot A ^ P < 1 := perronRoot_lt_of_pow_rowSum_lt hA.nonneg hP_pos hP_lt
    by_contra! hge; exact hpow.not_ge (one_le_pow₀ hge)

private lemma exists_geom_bound_of_perronRoot_lt {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : perronRoot A < μ) :
    ∃ C > 0, ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ (k : ℕ) (i j : ι),
      ‖((μ⁻¹ ^ k) • A ^ k) i j‖ ≤ C * q ^ k := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt (perronRoot_nonneg A) hμ
  obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hbound⟩ := exists_norm_pow_le_of_perronRoot_lt hμ
  refine ⟨C, hC, ρ / μ, ⟨div_nonneg hρ_pos.le hμ_pos.le, (div_lt_one hμ_pos).mpr hρ_lt⟩,
    fun k i j ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) k)]
  calc μ⁻¹ ^ k * |(A ^ k) i j| ≤ μ⁻¹ ^ k * (C * ρ ^ k) :=
        mul_le_mul_of_nonneg_left (hbound k i j) (pow_nonneg (inv_nonneg.mpr hμ_pos.le) k)
    _ = C * (ρ / μ) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring

/-- If `perronRoot A < μ`, then `(μ⁻¹ ^ k) • A ^ k → 0` as `k → ∞` in the matrix topology. -/
theorem tendsto_inv_pow_smul_pow_atTop_zero_of_perronRoot_lt {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : perronRoot A < μ) : Tendsto (fun k : ℕ ↦ (μ⁻¹ ^ k) • A ^ k) atTop (𝓝 0) := by
  obtain ⟨C, _, q, ⟨hq0, hq1⟩, hbound⟩ := exists_geom_bound_of_perronRoot_lt hμ
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ squeeze_zero_norm
    (fun k ↦ hbound k i j)
    (by simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C)

/-- If `perronRoot A < 1`, then `A ^ k → 0` as `k → ∞` in the matrix topology. -/
theorem tendsto_pow_atTop_zero_of_perronRoot_lt_one {A : Matrix ι ι ℝ} (hA : perronRoot A < 1) :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by
  simpa using tendsto_inv_pow_smul_pow_atTop_zero_of_perronRoot_lt hA

/-- If `perronRoot A < μ`, the Neumann series terms `(μ⁻¹ ^ (k + 1)) • A ^ k` are summable. -/
theorem summable_inv_pow_smul_pow_of_perronRoot_lt {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : perronRoot A < μ) : Summable (fun k : ℕ ↦ (μ⁻¹ ^ (k + 1)) • A ^ k) := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt (perronRoot_nonneg A) hμ
  obtain ⟨C, _, q, ⟨hq0, hq1⟩, hbound⟩ := exists_geom_bound_of_perronRoot_lt hμ
  refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
    Summable.of_norm_bounded (g := fun k ↦ (μ⁻¹ * C) * q ^ k)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (μ⁻¹ * C)) fun k ↦ ?_
  simpa only [Matrix.smul_apply, smul_eq_mul, pow_succ', mul_assoc, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)] using
    mul_le_mul_of_nonneg_left (hbound k i j) (inv_nonneg.mpr hμ_pos.le)

private lemma neumann_partial_identities (A : Matrix ι ι ℝ) {μ : ℝ} (hμ : μ ≠ 0) (N : ℕ) :
    (μ • (1 : Matrix ι ι ℝ) - A) * ∑ k ∈ Finset.range N, (μ⁻¹ ^ (k + 1)) • A ^ k =
        1 - (μ⁻¹ ^ N) • A ^ N ∧
      (∑ k ∈ Finset.range N, (μ⁻¹ ^ (k + 1)) • A ^ k) * (μ • (1 : Matrix ι ι ℝ) - A) =
        1 - (μ⁻¹ ^ N) • A ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hinv : μ * μ⁻¹ ^ (N + 1) = μ⁻¹ ^ N := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
    constructor
    · rw [Finset.sum_range_succ, Matrix.mul_add, ih.1, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_smul, smul_smul, hinv, ← pow_succ']; abel
    · rw [Finset.sum_range_succ, Matrix.add_mul, ih.2, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.smul_mul, smul_smul, hinv, ← pow_succ]; abel

private lemma resolvent_mul_tsum {A : Matrix ι ι ℝ} {μ : ℝ} (hμ : perronRoot A < μ) :
    let S := ∑' k : ℕ, (μ⁻¹ ^ (k + 1)) • A ^ k
    (μ • (1 : Matrix ι ι ℝ) - A) * S = 1 ∧ S * (μ • (1 : Matrix ι ι ℝ) - A) = 1 := by
  have hμ_ne : μ ≠ 0 := (lt_of_le_of_lt (perronRoot_nonneg A) hμ).ne'
  have hsum := summable_inv_pow_smul_pow_of_perronRoot_lt hμ
  have hrhs : Tendsto (fun N : ℕ ↦ (1 : Matrix ι ι ℝ) - (μ⁻¹ ^ N) • A ^ N) atTop (𝓝 1) := by
    simpa [sub_zero] using
      tendsto_const_nhds.sub (tendsto_inv_pow_smul_pow_atTop_zero_of_perronRoot_lt hμ)
  have hl : Tendsto
      (fun N ↦ (μ • (1 : Matrix ι ι ℝ) - A) * ∑ k ∈ Finset.range N, (μ⁻¹ ^ (k + 1)) • A ^ k)
      atTop (𝓝 ((μ • (1 : Matrix ι ι ℝ) - A) * ∑' k, (μ⁻¹ ^ (k + 1)) • A ^ k)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have hr : Tendsto
      (fun N ↦ (∑ k ∈ Finset.range N, (μ⁻¹ ^ (k + 1)) • A ^ k) * (μ • (1 : Matrix ι ι ℝ) - A))
      atTop (𝓝 ((∑' k, (μ⁻¹ ^ (k + 1)) • A ^ k) * (μ • (1 : Matrix ι ι ℝ) - A))) :=
    ((continuous_id.matrix_mul continuous_const).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  exact ⟨tendsto_nhds_unique hl (by simpa only [
      (neumann_partial_identities A hμ_ne _).1] using hrhs),
    tendsto_nhds_unique hr (by simpa only [
      (neumann_partial_identities A hμ_ne _).2] using hrhs)⟩

/-- Whenever `perronRoot A < μ`, the shifted resolvent matrix `μ • 1 - A` is a unit. -/
theorem isUnit_smul_one_sub_of_perronRoot_lt {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : perronRoot A < μ) : IsUnit (μ • (1 : Matrix ι ι ℝ) - A) :=
  let ⟨hl, hr⟩ := resolvent_mul_tsum hμ
  ⟨⟨μ • 1 - A, ∑' k : ℕ, (μ⁻¹ ^ (k + 1)) • A ^ k, hl, hr⟩, rfl⟩

/-- **Resolvent Neumann series**: whenever `perronRoot A < μ`, the series
`∑' k, (μ⁻¹ ^ (k + 1)) • A ^ k` converges to `(μ • 1 - A)⁻¹`. -/
theorem hasSum_inv_pow_smul_pow_of_perronRoot_lt {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : perronRoot A < μ) :
    HasSum (fun k : ℕ ↦ (μ⁻¹ ^ (k + 1)) • A ^ k) (μ • (1 : Matrix ι ι ℝ) - A)⁻¹ := by
  rw [Matrix.inv_eq_right_inv (resolvent_mul_tsum hμ).1]
  exact (summable_inv_pow_smul_pow_of_perronRoot_lt hμ).hasSum

/-- Explicit `tsum` formula for the resolvent inverse `(μ • 1 - A)⁻¹` when `perronRoot A < μ`. -/
theorem inv_smul_one_sub_eq_tsum_of_perronRoot_lt {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : perronRoot A < μ) :
    (μ • (1 : Matrix ι ι ℝ) - A)⁻¹ = ∑' k : ℕ, (μ⁻¹ ^ (k + 1)) • A ^ k :=
  (hasSum_inv_pow_smul_pow_of_perronRoot_lt hμ).tsum_eq.symm

/-- Entrywise `HasSum` expansion of the resolvent inverse `(μ • 1 - A)⁻¹`. -/
theorem hasSum_inv_smul_one_sub_apply {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : perronRoot A < μ) (i j : ι) :
    HasSum (fun k : ℕ ↦ (μ⁻¹ ^ (k + 1)) * (A ^ k) i j) ((μ • (1 : Matrix ι ι ℝ) - A)⁻¹ i j) := by
  simpa only [Matrix.smul_apply, smul_eq_mul] using
    Pi.hasSum.mp (Pi.hasSum.mp (hasSum_inv_pow_smul_pow_of_perronRoot_lt hμ) i) j

/-- For a nonnegative matrix `A` with `perronRoot A < μ`, `(μ • 1 - A)⁻¹` is entrywise
nonnegative. -/
theorem inv_smul_one_sub_nonneg_of_perronRoot_lt {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {μ : ℝ} (hμ : perronRoot A < μ) (i j : ι) :
    0 ≤ (μ • (1 : Matrix ι ι ℝ) - A)⁻¹ i j := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt (perronRoot_nonneg A) hμ
  rw [← (hasSum_inv_smul_one_sub_apply hμ i j).tsum_eq]
  exact tsum_nonneg fun k ↦
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) (k + 1)) (pow_apply_nonneg hA k i j)

/-- For an irreducible matrix `A` with `perronRoot A < μ`, every entry of `(μ • 1 - A)⁻¹` is
strictly positive. -/
theorem inv_smul_one_sub_pos_of_isIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {μ : ℝ} (hμ : perronRoot A < μ) (i j : ι) :
    0 < (μ • (1 : Matrix ι ι ℝ) - A)⁻¹ i j := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt (perronRoot_nonneg A) hμ
  have hsum := hasSum_inv_smul_one_sub_apply hμ i j
  obtain ⟨k, _, hk⟩ := hA.hasAccess i j
  rw [← hsum.tsum_eq]
  exact lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hμ_pos) (k + 1)) hk)
    (hsum.summable.le_tsum k fun n _ ↦
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hμ_pos.le) (n + 1)) (pow_apply_nonneg hA.nonneg n i j))

/-- Specialization at `μ = 1`: `1 - A` is a unit whenever `perronRoot A < 1`. -/
theorem isUnit_one_sub_of_perronRoot_lt_one {A : Matrix ι ι ℝ} (hA : perronRoot A < 1) :
    IsUnit ((1 : Matrix ι ι ℝ) - A) := by
  simpa [one_smul] using isUnit_smul_one_sub_of_perronRoot_lt hA
/-- Specialization at `μ = 1`: `HasSum (fun k ↦ A ^ k) (1 - A)⁻¹` whenever `perronRoot A < 1`. -/
theorem hasSum_pow_inv_one_sub_of_perronRoot_lt_one {A : Matrix ι ι ℝ} (hA : perronRoot A < 1) :
    HasSum (fun k : ℕ ↦ A ^ k) ((1 : Matrix ι ι ℝ) - A)⁻¹ := by
  simpa [one_smul, inv_one, one_pow] using hasSum_inv_pow_smul_pow_of_perronRoot_lt hA
/-- Specialization at `μ = 1`: `(1 - A)⁻¹` is entrywise nonnegative when `A ≥ 0`, `ρ(A) < 1`. -/
theorem inv_one_sub_nonneg_of_perronRoot_lt_one {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : perronRoot A < 1) (i j : ι) :
    0 ≤ ((1 : Matrix ι ι ℝ) - A)⁻¹ i j := by
  simpa [one_smul] using inv_smul_one_sub_nonneg_of_perronRoot_lt hA hρ i j
/-- Specialization at `μ = 1`: `(1 - A)⁻¹` is entrywise positive when `A` is irreducible,
`perronRoot A < 1`. -/
theorem inv_one_sub_pos_of_isIrreducible_of_perronRoot_lt_one {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hρ : perronRoot A < 1) (i j : ι) :
    0 < ((1 : Matrix ι ι ℝ) - A)⁻¹ i j := by
  simpa [one_smul] using inv_smul_one_sub_pos_of_isIrreducible hA hρ i j

end SenetaDecidable

/-- If every vertex in `S ⊆ ι` reaches `Sᶜ` in `A.supportDigraph`, then `submatrixClass A S` has
Perron root strictly less than `1`. -/
theorem perronRoot_submatrixClass_lt_one_of_forall_reaches_compl {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsRowSubstochastic) (S : Set ι) [Fintype S]
    (hreach : ∀ i ∈ S, ∃ j ∉ S, Relation.ReflTransGen A.supportDigraph.Adj i j) :
    perronRoot (submatrixClass A S) < 1 := by
  classical
  exact perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one (hA.submatrixClass S) fun i ↦
    exists_pow_rowSum_lt_one_of_reaches_compl hA S i (hreach i.1 i.2)

end SenetaAndResolvent

/-! ### 4. Primitive Perron–Frobenius power limits and row-stochastic stationary limits -/

section PrimitiveAndStochastic

section Primitivity

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- An irreducible matrix with a strictly positive diagonal entry has period `1`. -/
theorem matrixPeriod_eq_one_of_pos_diag {A : Matrix ι ι R} (hA : A.IsIrreducible)
    (hdiag : ∃ i : ι, 0 < A i i) : matrixPeriod A = 1 := by
  obtain ⟨i, hi⟩ := hdiag; rw [matrixPeriod_eq_statePeriod hA i]
  exact Nat.dvd_one.mp (statePeriod_dvd_of_pow_pos (k := 1) le_rfl (by simpa using hi))

/-- An irreducible matrix of period `1` is primitive. -/
theorem isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one {A : Matrix ι ι R}
    (hA : A.IsIrreducible) (hper : matrixPeriod A = 1) : A.IsPrimitive := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨hA.nonneg, 1, Nat.one_pos, fun i ↦ isEmptyElim i⟩
  | inr _ =>
    have hdiag : ∀ i : ι, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < (A ^ m) i i := fun i ↦ by
      let s : Set ℕ := {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i}
      obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge s
      refine ⟨N, fun m hm ↦ ?_⟩
      have hg : Nat.setGcd s = 1 := by
        rw [← statePeriod_def, ← matrixPeriod_eq_statePeriod hA i, hper]
      exact AddSubmonoid.closure_induction (fun _ hx ↦ hx.2) (by simp)
        (fun _ _ _ _ ha hb ↦ pow_apply_add_pos_of_pos hA.nonneg ha hb)
        (hN m hm (by rw [hg]; exact one_dvd m))
    choose N hN using hdiag
    let Nmax : ℕ := Finset.univ.sup N
    let Tmax : ℕ := Finset.univ.sup fun p : ι × ι ↦ firstPassageTime A p.1 p.2
    let K : ℕ := max 1 (Nmax + Tmax)
    refine ⟨hA.nonneg, K, lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun i j ↦ ?_⟩
    set t := firstPassageTime A i j
    have ht_le : t ≤ Tmax := Finset.le_sup (f := fun p : ι × ι ↦ firstPassageTime A p.1 p.2)
      (Finset.mem_univ (i, j))
    have hNi_le : N i ≤ Nmax := Finset.le_sup (Finset.mem_univ i)
    have hK : Nmax + Tmax ≤ K := le_max_right _ _
    rw [show K = (K - t) + t by omega]
    exact pow_apply_add_pos_of_pos hA.nonneg (hN i (K - t) (by omega))
      (pow_firstPassageTime_pos (hA.hasAccess i j))

/-- On a nonempty finite index type, primitivity is equivalent to irreducibility with period `1`. -/
theorem isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one [Nonempty ι] {A : Matrix ι ι R} :
    A.IsPrimitive ↔ A.IsIrreducible ∧ matrixPeriod A = 1 := by
  refine ⟨fun hprim ↦ ?_, fun ⟨hirr, hper⟩ ↦
    isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one hirr hper⟩
  have hirr : A.IsIrreducible := hprim.isIrreducible
  refine ⟨hirr, ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨_, k, hk_pos, hk_all⟩ := hprim
  obtain ⟨l, hli⟩ := ((isIrreducible_iff_isStronglyConnected_and_exists_pos
    hirr.transpose.nonneg).mp hirr.transpose).2 i₀
  have hk1 : 0 < (A ^ (k + 1)) i₀ i₀ := by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (pow_apply_nonneg hirr.nonneg k i₀ m)
      (hirr.nonneg m i₀)) ⟨l, Finset.mem_univ l, mul_pos (hk_all i₀ l) hli⟩
  rw [matrixPeriod_eq_statePeriod hirr i₀]
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (statePeriod_dvd_of_pow_pos hk_pos (hk_all i₀ i₀))).mp
    (statePeriod_dvd_of_pow_pos (Nat.succ_pos k) hk1))

/-- An irreducible matrix with a strictly positive diagonal entry is primitive. -/
theorem isPrimitive_of_isIrreducible_of_pos_diag {A : Matrix ι ι R} (hA : A.IsIrreducible)
    (hdiag : ∃ i : ι, 0 < A i i) : A.IsPrimitive :=
  isPrimitive_of_isIrreducible_of_matrixPeriod_eq_one hA (matrixPeriod_eq_one_of_pos_diag hA hdiag)

end Primitivity

section PowerLimits

variable {ι : Type*} [Fintype ι]

/-- **Sign-independent recovery of the stationary vector**: for an irreducible matrix `A` with a
strictly positive left `1`-eigenvector `π` summing to `1`, *any* nonzero left `1`-eigenvector `ν`
(with no positivity assumption) has nonzero coordinate sum and normalizes to `π`. -/
theorem stationaryVec_eq_inv_sum_smul_of_vecMul_eq {A : Matrix ι ι ℝ} (hirr : A.IsIrreducible)
    {π ν : ι → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1) (hπA : π ᵥ* A = π)
    (hν0 : ν ≠ 0) (hνA : ν ᵥ* A = ν) : ∑ k, ν k ≠ 0 ∧ (∑ k, ν k)⁻¹ • ν = π := by
  have hTπ : Aᵀ *ᵥ π = (1 : ℝ) • π := by rwa [mulVec_transpose, one_smul]
  have hTν : Aᵀ *ᵥ ν = (1 : ℝ) • ν := by rwa [mulVec_transpose, one_smul]
  obtain ⟨c, hc⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul hπ_pos hTπ hTν
  have hc0 : c ≠ 0 := fun h ↦ hν0 (by rw [hc, h, zero_smul])
  have hsum : ∑ k, ν k = c := by
    simp only [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ_sum, mul_one]
  exact ⟨by rwa [hsum], by rw [hsum, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

variable [DecidableEq ι]

/-- **Primitive Perron–Frobenius power limit**: for an irreducible real matrix `A` with period `1`,
Perron root `r > 0`, and positive right/left eigenvectors `u`, `v` normalized so that `v ⬝ᵥ u = 1`,
`(r⁻¹ ^ t) • A ^ t → vecMulVec u v` as `t → ∞` in the matrix topology. -/
theorem tendsto_inv_pow_smul_pow_of_matrixPeriod_eq_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hper : matrixPeriod A = 1) {r : ℝ} (hr : 0 < r)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hAu : A *ᵥ u = r • u) (hvA : v ᵥ* A = r • v) (hvu : v ⬝ᵥ u = 1) :
    Tendsto (fun t : ℕ ↦ (r⁻¹ ^ t) • A ^ t) atTop (𝓝 (vecMulVec u v)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  obtain ⟨q₀, _, hq₀⟩ := hA.hasAccess i j
  simpa [hper, vecMulVec_apply] using tendsto_pow_cyclic_of_isIrreducible hA hr hu hv hAu hvA hvu
    i j 0 ⟨q₀, by simpa [hper] using hq₀⟩

/-- Bundled primitive Perron–Frobenius projection theorem for period `1`. -/
theorem exists_perronProjection_of_isIrreducible_of_matrixPeriod_eq_one [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hper : matrixPeriod A = 1) :
    ∃ u v : ι → ℝ, 0 < perronRoot A ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      v ⬝ᵥ u = 1 ∧ A *ᵥ u = perronRoot A • u ∧ v ᵥ* A = perronRoot A • v ∧
      Tendsto (fun t : ℕ ↦ ((perronRoot A)⁻¹ ^ t) • A ^ t) atTop (𝓝 (vecMulVec u v)) := by
  obtain ⟨r, u, v, hr, hu, hv, hAu, hvA, hvu⟩ := exists_left_right_perron_eigenvectors hA
  rw [perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu]
  exact ⟨u, v, hr, hu, hv, hvu, hAu, hvA,
    tendsto_inv_pow_smul_pow_of_matrixPeriod_eq_one hA hper hr hu hv hAu hvA hvu⟩

/-- Bundled primitive Perron–Frobenius projection theorem under a positive diagonal entry. -/
theorem exists_perronProjection_of_isIrreducible_of_pos_diag [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hdiag : ∃ i : ι, 0 < A i i) :
    ∃ u v : ι → ℝ, 0 < perronRoot A ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      v ⬝ᵥ u = 1 ∧ A *ᵥ u = perronRoot A • u ∧ v ᵥ* A = perronRoot A • v ∧
      Tendsto (fun t : ℕ ↦ ((perronRoot A)⁻¹ ^ t) • A ^ t) atTop (𝓝 (vecMulVec u v)) :=
  exists_perronProjection_of_isIrreducible_of_matrixPeriod_eq_one hA
    (matrixPeriod_eq_one_of_pos_diag hA hdiag)

/-- Every row-stochastic matrix on a nonempty finite index type has Perron root `1`. -/
theorem perronRoot_eq_one_of_mem_rowStochastic [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) : perronRoot A = 1 :=
  le_antisymm (le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ by
    simpa using (perronRoot_lt_of_pow_rowSum_lt hA.1 Nat.one_pos fun i ↦ by
      rw [pow_one, sum_row_of_mem_rowStochastic hA i]; exact hθ).le)
    (le_perronRoot_of_le_rowSum hA.1 zero_le_one fun i ↦ (sum_row_of_mem_rowStochastic hA i).ge)

/-- Every irreducible row-stochastic matrix on a nonempty finite index type has a unique strictly
positive left stationary probability vector `π`. -/
theorem existsUnique_stationaryVec_of_isIrreducible_rowStochastic [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible) :
    ∃! π : ι → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* A = π := by
  obtain ⟨s, _, v₀, hv₀, hv₀A⟩ := hirr.transpose.exists_mulVec_eq_smul
  rw [mulVec_transpose] at hv₀A
  have hv₀_sum : 0 < ∑ i, v₀ i := Finset.sum_pos (fun i _ ↦ hv₀ i) Finset.univ_nonempty
  have hs_eq : s = 1 := by
    have hpair : s * (v₀ ⬝ᵥ 1) = v₀ ⬝ᵥ 1 := calc
      s * (v₀ ⬝ᵥ 1) = (s • v₀) ⬝ᵥ 1 := by rw [smul_dotProduct, smul_eq_mul]
      _ = (v₀ ᵥ* A) ⬝ᵥ 1 := by rw [hv₀A]
      _ = v₀ ⬝ᵥ (A *ᵥ 1) := (dotProduct_mulVec v₀ A 1).symm
      _ = v₀ ⬝ᵥ 1 := by rw [one_vecMul_of_mem_rowStochastic hA]
    have hdot : v₀ ⬝ᵥ 1 = ∑ i, v₀ i := by simp [dotProduct]
    rw [hdot] at hpair; exact mul_right_cancel₀ hv₀_sum.ne' (by linarith)
  rw [hs_eq, one_smul] at hv₀A
  let π : ι → ℝ := (∑ i, v₀ i)⁻¹ • v₀
  have hπ_pos : ∀ i, 0 < π i := fun i ↦ mul_pos (inv_pos.mpr hv₀_sum) (hv₀ i)
  have hπ_sum : ∑ i, π i = 1 := by
    simp only [π, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hv₀_sum.ne'
  refine ⟨π, ⟨hπ_pos, hπ_sum, by rw [smul_vecMul, hv₀A]⟩, fun π' ⟨hπ'_pos, hπ'_sum, hπ'A⟩ ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa [hπ'_sum] using (stationaryVec_eq_inv_sum_smul_of_vecMul_eq hirr hπ_pos hπ_sum
    (by rw [smul_vecMul, hv₀A]) (fun h ↦ (hπ'_pos i₀).ne' (congrFun h i₀)) hπ'A).2

/-- Powers of a primitive irreducible row-stochastic matrix converge to the rank-one matrix
`vecMulVec (fun _ ↦ 1) π` whose rows all equal the stationary distribution `π`. -/
theorem tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible)
    (hper : matrixPeriod A = 1) {π : ι → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1)
    (hπA : π ᵥ* A = π) :
    Tendsto (fun t : ℕ ↦ A ^ t) atTop (𝓝 (vecMulVec (fun _ ↦ (1 : ℝ)) π)) := by
  have h1 : A *ᵥ (fun _ ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    ext i; simp [mulVec, dotProduct, sum_row_of_mem_rowStochastic hA i]
  have hlim := tendsto_inv_pow_smul_pow_of_matrixPeriod_eq_one hirr hper one_pos
    (u := fun _ ↦ (1 : ℝ)) (v := π) (fun _ ↦ one_pos) hπ_pos h1 (by simpa using hπA)
    (by simpa [dotProduct] using hπ_sum)
  simpa only [inv_one, one_pow, one_smul] using hlim

/-- Powers of a primitive irreducible row-stochastic matrix converge to the rank-one limit
determined by *any* nonzero left `1`-eigenvector `ν` (regardless of sign). -/
theorem tendsto_pow_of_vecMul_eq_of_isIrreducible_rowStochastic [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible) (hper : matrixPeriod A = 1)
    {ν : ι → ℝ} (hν0 : ν ≠ 0) (hνA : ν ᵥ* A = ν) :
    ∑ k, ν k ≠ 0 ∧ Tendsto (fun t : ℕ ↦ A ^ t) atTop
      (𝓝 (vecMulVec (fun _ ↦ (1 : ℝ)) ((∑ k, ν k)⁻¹ • ν))) := by
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπA⟩, _⟩ :=
    existsUnique_stationaryVec_of_isIrreducible_rowStochastic hA hirr
  obtain ⟨hsum_ne, hnorm⟩ :=
    stationaryVec_eq_inv_sum_smul_of_vecMul_eq hirr hπ_pos hπ_sum hπA hν0 hνA
  exact ⟨hsum_ne, hnorm.symm ▸
    tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one hA hirr hper hπ_pos
      hπ_sum hπA⟩

/-- Entrywise power limit of a primitive irreducible row-stochastic matrix from any nonzero left
`1`-eigenvector `ν`. -/
theorem tendsto_pow_apply_of_vecMul_eq_of_isIrreducible_rowStochastic [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible)
    (hper : matrixPeriod A = 1) {ν : ι → ℝ} (hν0 : ν ≠ 0) (hνA : ν ᵥ* A = ν) (i j : ι) :
    Tendsto (fun t : ℕ ↦ (A ^ t) i j) atTop (𝓝 ((∑ k, ν k)⁻¹ * ν j)) := by
  simpa [vecMulVec_apply, Pi.smul_apply, smul_eq_mul] using
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (tendsto_pow_of_vecMul_eq_of_isIrreducible_rowStochastic hA hirr hper hν0 hνA).2 i)) j

end PowerLimits

end PrimitiveAndStochastic

/-! ### 5. Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness for `completeConsensus (Fin 2)`: `charpoly = (X - 1) * X`, eigenvalues
`1` and `0` (and not `2`), row-stochasticity, not strictly row-substochastic, `perronRoot = 1`. -/
theorem completeConsensus_fin_two_properties :
    (completeConsensus (Fin 2)).charpoly = (X - 1) * X ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ completeConsensus (Fin 2) *ᵥ v = (1 : ℝ) • v) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ completeConsensus (Fin 2) *ᵥ v = (0 : ℝ) • v) ∧
      ¬ (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ completeConsensus (Fin 2) *ᵥ v = (2 : ℝ) • v) ∧
      completeConsensus (Fin 2) ∈ rowStochastic ℝ (Fin 2) ∧
      ¬ (completeConsensus (Fin 2)).IsStrictlyRowSubstochastic ∧
      perronRoot (completeConsensus (Fin 2)) = 1 :=
  ⟨by simpa using charpoly_completeConsensus (ι := Fin 2),
    (exists_mulVec_eq_smul_completeConsensus_iff (ι := Fin 2) 1).mpr (Or.inl rfl),
    (exists_mulVec_eq_smul_completeConsensus_iff (ι := Fin 2) 0).mpr (Or.inr ⟨by decide, rfl⟩),
    by rw [exists_mulVec_eq_smul_completeConsensus_iff]; norm_num,
    completeConsensus_mem_rowStochastic,
    fun h ↦ h.not_mem_rowStochastic completeConsensus_mem_rowStochastic,
    perronRoot_eq_one_of_mem_rowStochastic completeConsensus_mem_rowStochastic⟩

/-- Sharpness witness for `[Nontrivial ι]`: the `1 × 1` zero matrix on `Fin 1` has a strongly
connected support digraph (vacuously reflexive), yet is not irreducible. -/
theorem zero_fin_one_stronglyConnected_not_isIrreducible :
    (0 : Matrix (Fin 1) (Fin 1) ℝ).supportDigraph.IsStronglyConnected ∧
      ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).IsIrreducible := by
  refine ⟨fun i j ↦ Subsingleton.elim i j ▸ .refl, fun hirr ↦ ?_⟩
  obtain ⟨k, hk_pos, hk⟩ := hirr.hasAccess 0 0
  simp [zero_pow (by omega : k ≠ 0)] at hk

/-- Strictly row-substochastic symmetric primitive `2 × 2` matrix `[[1/2, 1/4], [1/4, 1/2]]`. -/
noncomputable def finTwoSubstochastic : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![1 / 4, 1 / 2]]

/-- Complete witness for `finTwoSubstochastic`: strictly row-substochastic, irreducible, primitive
with period `1`, Perron root `3 / 4 < 1`, unit `1 - A`, explicit inverse `[[8/3, 4/3], [4/3, 8/3]]`,
and strictly positive resolvent entries. -/
theorem finTwoSubstochastic_properties :
    finTwoSubstochastic.IsStrictlyRowSubstochastic ∧
      finTwoSubstochastic ∉ rowStochastic ℝ (Fin 2) ∧ finTwoSubstochastic.IsIrreducible ∧
      matrixPeriod finTwoSubstochastic = 1 ∧ finTwoSubstochastic.IsPrimitive ∧
      perronRoot finTwoSubstochastic = 3 / 4 ∧ perronRoot finTwoSubstochastic < 1 ∧
      IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - finTwoSubstochastic) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - finTwoSubstochastic)⁻¹ =
        Matrix.of ![![(8 / 3 : ℝ), 4 / 3], ![4 / 3, 8 / 3]] ∧
      ∀ i j : Fin 2, 0 < ((1 : Matrix (Fin 2) (Fin 2) ℝ) - finTwoSubstochastic)⁻¹ i j := by
  have hnn : ∀ i j : Fin 2, 0 ≤ finTwoSubstochastic i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoSubstochastic]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, finTwoSubstochastic i j = 3 / 4 := fun i ↦ by
    fin_cases i <;> norm_num [finTwoSubstochastic, Fin.sum_univ_two]
  have hstrict : finTwoSubstochastic.IsStrictlyRowSubstochastic :=
    ⟨⟨hnn, fun i ↦ by rw [hrow i]; norm_num⟩, 0, by rw [hrow 0]; norm_num⟩
  have hpos : ∀ i j : Fin 2, 0 < finTwoSubstochastic i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoSubstochastic]
  have hirr : finTwoSubstochastic.IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess hnn).mpr fun i j ↦ ⟨1, le_rfl, by simpa using hpos i j⟩
  have hρ : perronRoot finTwoSubstochastic = 3 / 4 :=
    perronRoot_eq_of_isIrreducible_mulVec hirr (by norm_num) (fun _ ↦ zero_lt_one)
      (by ext i; simp [mulVec, dotProduct, hrow i])
  have hρ_lt : perronRoot finTwoSubstochastic < 1 := by rw [hρ]; norm_num
  have hinv_eq : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - finTwoSubstochastic)⁻¹ =
      Matrix.of ![![(8 / 3 : ℝ), 4 / 3], ![4 / 3, 8 / 3]] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [finTwoSubstochastic, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hstrict, hstrict.not_mem_rowStochastic, hirr,
    matrixPeriod_eq_one_of_pos_diag hirr ⟨0, hpos 0 0⟩,
    isPrimitive_of_isIrreducible_of_pos_diag hirr ⟨0, hpos 0 0⟩, hρ, hρ_lt,
    isUnit_one_sub_of_perronRoot_lt_one hρ_lt, hinv_eq,
    inv_one_sub_pos_of_isIrreducible_of_perronRoot_lt_one hirr hρ_lt⟩

/-- Asymmetric primitive row-stochastic `2 × 2` matrix `[[1/2, 1/2], [1/4, 3/4]]`. -/
noncomputable def finTwoStochasticAsymm : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 4, 3 / 4]]

/-- Witness showing sign-independent recovery of the stationary distribution `![1/3, 2/3]` of
`finTwoStochasticAsymm` from the negative left `1`-eigenvector `![-1, -2]`, with power limit. -/
theorem finTwoStochasticAsymm_properties :
    finTwoStochasticAsymm ∈ rowStochastic ℝ (Fin 2) ∧ finTwoStochasticAsymm.IsIrreducible ∧
      matrixPeriod finTwoStochasticAsymm = 1 ∧ perronRoot finTwoStochasticAsymm = 1 ∧
      (![(-1 : ℝ), -2] ᵥ* finTwoStochasticAsymm = ![(-1 : ℝ), -2]) ∧
      ((∑ k : Fin 2, (![(-1 : ℝ), -2] : Fin 2 → ℝ) k)⁻¹ • (![(-1 : ℝ), -2] : Fin 2 → ℝ) =
        ![(1 / 3 : ℝ), 2 / 3]) ∧
      Tendsto (fun t : ℕ ↦ finTwoStochasticAsymm ^ t) atTop
        (𝓝 (vecMulVec (fun _ ↦ (1 : ℝ)) ![(1 / 3 : ℝ), 2 / 3])) := by
  have hsto : finTwoStochasticAsymm ∈ rowStochastic ℝ (Fin 2) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finTwoStochasticAsymm],
       fun i ↦ by fin_cases i <;> norm_num [finTwoStochasticAsymm, Fin.sum_univ_two]⟩
  have hirr : finTwoStochasticAsymm.IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess hsto.1).mpr fun i j ↦
      ⟨1, le_rfl, by rw [pow_one]; fin_cases i <;> fin_cases j <;> norm_num [finTwoStochasticAsymm]⟩
  have hper : matrixPeriod finTwoStochasticAsymm = 1 :=
    matrixPeriod_eq_one_of_pos_diag hirr ⟨0, by norm_num [finTwoStochasticAsymm]⟩
  have hν0 : (![(-1 : ℝ), -2] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hνA : ![(-1 : ℝ), -2] ᵥ* finTwoStochasticAsymm = ![(-1 : ℝ), -2] := by
    ext j; fin_cases j <;> norm_num [finTwoStochasticAsymm, vecMul, dotProduct, Fin.sum_univ_two]
  have hnorm :
      (∑ k : Fin 2, (![(-1 : ℝ), -2] : Fin 2 → ℝ) k)⁻¹ • (![(-1 : ℝ), -2] : Fin 2 → ℝ) =
        ![(1 / 3 : ℝ), 2 / 3] := by
    ext j; fin_cases j <;> norm_num [Fin.sum_univ_two]
  have hlim := (tendsto_pow_of_vecMul_eq_of_isIrreducible_rowStochastic hsto hirr hper hν0 hνA).2
  rw [hnorm] at hlim
  exact ⟨hsto, hirr, hper, perronRoot_eq_one_of_mem_rowStochastic hsto, hνA, hnorm, hlim⟩

end Witnesses

end Matrix
