module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Connected

/-!
# Weighted Digraphs, Out-Laplacians, Weight Balance, and Dirichlet Forms

Combinatorial and spectral theory of weighted directed graphs modeled directly on square matrices
`A : Matrix V V R` (and `Matrix V V ℝ`), reusing `PaperLib.Combinatorics.Digraph.Basic`,
`TauCeti.Combinatorics.Digraph.ArrowWalk`, `TauCeti.LinearAlgebra.Matrix.Connected`, and
`PaperLib.LinearAlgebra.Matrix.DiagDominant`:

1. Support digraphs, weighted degrees, balance, out-Laplacians, symmetry, reindexing, and cuts.
2. Three-way weight-balance equivalence `Matrix.isWeightBalanced_tfae` (via diagonal dominance).
3. Scalar and inner-product-space Dirichlet identities and `outWeight` energy bounds.
4. Kernel rigidity under strong connectivity (`Matrix.eq_smul_of_mulVec_eq_zero`) and
   `Fin 3`/`Fin 2` witnesses.

## Main declarations

- `Matrix.supportDigraph`, `Matrix.IsNonnegWeightMatrix`, `Matrix.outWeight`, `Matrix.inWeight`,
  `Matrix.IsWeightBalanced`, `Matrix.IsStronglyConnected`, `Matrix.outLaplacian`,
  `Matrix.symOutLaplacian`
- `Matrix.isStronglyConnected_iff_digraph_isStronglyConnected`,
  `Matrix.isStronglyConnected_iff_no_cut`, `Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian`,
  `Matrix.isWeightBalanced_iff_forall_cut_sum_eq`
- `Matrix.isWeightBalanced_of_posSemidef_symOutLaplacian`, `Matrix.isWeightBalanced_tfae`
- `Matrix.sum_inner_dirichlet_eq`, `Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet`,
  `Matrix.dotProduct_symOutLaplacian_mulVec_eq_dirichlet`,
  `Matrix.sum_mul_norm_sub_sq_le_of_isWeightBalanced`,
  `Matrix.dotProduct_outLaplacian_mulVec_le_two_mul_outWeight`
- `Matrix.eq_const_of_outLaplacian_mulVec_eq_zero`,
  `Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq`,
  `Matrix.symOutLaplacian_mulVec_eq_zero_iff_forall_eq`,
  `Matrix.dotProduct_outLaplacian_mulVec_eq_zero_iff_forall_eq`,
  `Matrix.directedCycle3`, `Matrix.undirectedCycle3`, `Matrix.unbalancedCycle3`
-/

@[expose] public section

namespace Matrix

/-! ### Support digraphs, weights, balance, and out-Laplacians -/

section SupportAndNonneg
variable {V W R : Type*}

private lemma reflTransGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail (hf _ _ hab)

section NonnegPred
variable [Zero R] [LE R]
/-- A matrix `A` is a nonnegative weight matrix if every entry satisfies `0 ≤ A i j`. -/
def IsNonnegWeightMatrix (A : Matrix V V R) : Prop := ∀ i j, 0 ≤ A i j
lemma isNonnegWeightMatrix_def (A : Matrix V V R) :
    A.IsNonnegWeightMatrix ↔ ∀ i j, 0 ≤ A i j := Iff.rfl
@[grind =] theorem isNonnegWeightMatrix_iff {A : Matrix V V R} :
    A.IsNonnegWeightMatrix ↔ ∀ i j, 0 ≤ A i j := Iff.rfl
theorem IsNonnegWeightMatrix.apply_nonneg {A : Matrix V V R} (hA : A.IsNonnegWeightMatrix)
    (i j : V) : 0 ≤ A i j := hA i j
@[simp] theorem isNonnegWeightMatrix_transpose_iff {A : Matrix V V R} :
    Aᵀ.IsNonnegWeightMatrix ↔ A.IsNonnegWeightMatrix := forall_comm
/-- Principal reindexing along an equivalence preserves and reflects `IsNonnegWeightMatrix`. -/
theorem isNonnegWeightMatrix_submatrix_equiv {A : Matrix V V R} (e : W ≃ V) :
    (A.submatrix e e).IsNonnegWeightMatrix ↔ A.IsNonnegWeightMatrix :=
  ⟨fun h i j ↦ by simpa using h (e.symm i) (e.symm j), fun h i j ↦ h (e i) (e j)⟩
end NonnegPred

@[simp] theorem isNonnegWeightMatrix_zero [Zero R] [Preorder R] :
    (0 : Matrix V V R).IsNonnegWeightMatrix := fun _ _ ↦ le_rfl

section SupportDigraph
variable [Zero R] [LT R]
/-- The directed support digraph of a square matrix `A`, with an arc `i → j` iff `0 < A i j`. -/
def supportDigraph (A : Matrix V V R) : Digraph V where Adj i j := 0 < A i j
lemma supportDigraph_def (A : Matrix V V R) : A.supportDigraph = ⟨fun i j ↦ 0 < A i j⟩ := rfl
@[simp, grind =] theorem supportDigraph_adj (A : Matrix V V R) (i j : V) :
    A.supportDigraph.Adj i j ↔ 0 < A i j := Iff.rfl
/-- The support digraph of `Aᵀ` is the converse of `A.supportDigraph`. -/
@[simp] theorem supportDigraph_transpose (A : Matrix V V R) :
    Aᵀ.supportDigraph = A.supportDigraph.reverse := rfl
/-- Principal reindexing along `e : W ≃ V` induces a digraph isomorphism on support digraphs. -/
def supportDigraphSubmatrixIso (A : Matrix V V R) (e : W ≃ V) :
    (A.submatrix e e).supportDigraph.Iso A.supportDigraph where
  toEquiv := e
  map_rel_iff' := Iff.rfl
/-- A matrix `A` is strongly connected if every vertex reaches every other along positive-weight
directed walks in `A.supportDigraph`. -/
def IsStronglyConnected (A : Matrix V V R) : Prop :=
  ∀ i j, Relation.ReflTransGen A.supportDigraph.Adj i j
lemma isStronglyConnected_def (A : Matrix V V R) :
    A.IsStronglyConnected ↔ ∀ i j, Relation.ReflTransGen A.supportDigraph.Adj i j := Iff.rfl
@[grind =] theorem isStronglyConnected_iff {A : Matrix V V R} :
    A.IsStronglyConnected ↔ ∀ i j, Relation.ReflTransGen A.supportDigraph.Adj i j := Iff.rfl
/-- Matrix strong connectivity coincides with `Quiver.IsStronglyConnected` on
`A.supportDigraph.AdjHom`, via `Digraph.isStronglyConnected_iff`. -/
theorem isStronglyConnected_iff_digraph_isStronglyConnected (A : Matrix V V R) :
    A.IsStronglyConnected ↔ @Quiver.IsStronglyConnected V ⟨A.supportDigraph.AdjHom⟩ :=
  Digraph.isStronglyConnected_iff.symm
/-- Transposition preserves and reflects strong connectivity. -/
@[simp] theorem isStronglyConnected_transpose_iff {A : Matrix V V R} :
    Aᵀ.IsStronglyConnected ↔ A.IsStronglyConnected := by
  simp only [isStronglyConnected_iff, supportDigraph_transpose, Digraph.reflTransGen_reverse_iff]
  exact forall_comm
/-- Strong connectivity of `A` is equivalent to strong connectivity of its loopless positive
off-diagonal support relation `x ≠ y ∧ 0 < A x y`. -/
theorem isStronglyConnected_iff_forall_ne_reflTransGen (A : Matrix V V R) :
    A.IsStronglyConnected ↔ ∀ i j, Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < A x y) i j := by
  refine forall₂_congr fun i j ↦ ⟨fun h ↦ ?_, reflTransGen_map id fun _ _ h ↦ h.2⟩
  induction h with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    by_cases hne : y = z
    · rwa [← hne]
    · exact ih.tail ⟨hne, hyz⟩
/-- Principal reindexing along an equivalence preserves and reflects strong connectivity. -/
theorem isStronglyConnected_submatrix_equiv {A : Matrix V V R} (e : W ≃ V) :
    (A.submatrix e e).IsStronglyConnected ↔ A.IsStronglyConnected := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · simpa using reflTransGen_map (s := A.supportDigraph.Adj) e (fun _ _ hab ↦ hab)
      (h (e.symm i) (e.symm j))
  · simpa using reflTransGen_map (s := (A.submatrix e e).supportDigraph.Adj) e.symm
      (fun _ _ hab ↦ by simpa [supportDigraph_adj, submatrix_apply] using hab) (h (e i) (e j))
/-- For a symmetric matrix, strong connectivity coincides with preconnectedness of the inclusive
underlying simple graph of `A.supportDigraph`. -/
theorem IsSymm.isStronglyConnected_iff_preconnected {A : Matrix V V R} (hA : A.IsSymm) :
    A.IsStronglyConnected ↔ A.supportDigraph.toSimpleGraphInclusive.Preconnected := by
  rw [isStronglyConnected_iff_forall_ne_reflTransGen]
  refine forall₂_congr fun i j ↦ ?_
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have hadj : A.supportDigraph.toSimpleGraphInclusive.Adj = fun x y ↦ x ≠ y ∧ 0 < A x y := by
    ext x y
    have hxy : A y x = A x y := hA.apply x y
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hxy]
  rw [hadj]
end SupportDigraph

@[simp] theorem supportDigraph_zero [Zero R] [Preorder R] :
    (0 : Matrix V V R).supportDigraph = ⊥ := by ext; simp

/-- For a matrix with nonnegative off-diagonal entries, strong connectivity is equivalent to the
absence of a disconnecting cut (via `Matrix.forall_reflTransGen_ne_and_pos_iff`). -/
theorem isStronglyConnected_iff_no_cut [PartialOrder R] [Zero R] {A : Matrix V V R}
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) :
    A.IsStronglyConnected ↔
      ∀ s : Set V, s.Nonempty → s ≠ Set.univ → ¬ ∀ i ∈ s, ∀ j ∉ s, A i j = 0 :=
  (isStronglyConnected_iff_forall_ne_reflTransGen A).trans
    (forall_reflTransGen_ne_and_pos_iff A hA)

end SupportAndNonneg

section WeightsAndBalance
variable {V W R : Type*} [Fintype V]

section AddCommMonoid
variable [AddCommMonoid R]
/-- The weighted out-degree `∑ j, A i j` of vertex `i` in `A`. -/
def outWeight (A : Matrix V V R) (i : V) : R := ∑ j, A i j
theorem outWeight_def (A : Matrix V V R) (i : V) : A.outWeight i = ∑ j, A i j := rfl
/-- The weighted in-degree `∑ j, A j i` of vertex `i` in `A`. -/
def inWeight (A : Matrix V V R) (i : V) : R := ∑ j, A j i
theorem inWeight_def (A : Matrix V V R) (i : V) : A.inWeight i = ∑ j, A j i := rfl
/-- The weighted in-degree of `i` in `Aᵀ` equals the weighted out-degree of `i` in `A`. -/
@[simp, grind =] theorem inWeight_transpose (A : Matrix V V R) (i : V) :
    Aᵀ.inWeight i = A.outWeight i := rfl
@[simp, grind =] theorem outWeight_transpose (A : Matrix V V R) (i : V) :
    Aᵀ.outWeight i = A.inWeight i := rfl
@[simp, grind =] theorem outWeight_zero (i : V) : (0 : Matrix V V R).outWeight i = 0 := by
  simp [outWeight_def]
@[simp, grind =] theorem inWeight_zero (i : V) : (0 : Matrix V V R).inWeight i = 0 := by
  simp [inWeight_def]
/-- Principal reindexing along `e : W ≃ V` transports weighted out-degrees via `e`. -/
@[simp, grind =] theorem outWeight_submatrix_equiv [Fintype W] (A : Matrix V V R) (e : W ≃ V)
    (i : W) : (A.submatrix e e).outWeight i = A.outWeight (e i) := by
  simpa [outWeight_def, submatrix_apply] using Equiv.sum_comp e (fun j ↦ A (e i) j)
/-- Principal reindexing along `e : W ≃ V` transports weighted in-degrees via `e`. -/
@[simp, grind =] theorem inWeight_submatrix_equiv [Fintype W] (A : Matrix V V R) (e : W ≃ V)
    (i : W) : (A.submatrix e e).inWeight i = A.inWeight (e i) := by
  simpa [inWeight_def, submatrix_apply] using Equiv.sum_comp e (fun j ↦ A j (e i))
/-- Handshaking identity: the total weighted out-degree equals the total weighted in-degree. -/
theorem sum_outWeight_eq_sum_inWeight (A : Matrix V V R) :
    ∑ i, A.outWeight i = ∑ i, A.inWeight i := by
  simp only [outWeight_def, inWeight_def]; exact Finset.sum_comm
/-- A square matrix `A` is weight-balanced if `A.outWeight i = A.inWeight i` for every `i`. -/
def IsWeightBalanced (A : Matrix V V R) : Prop := ∀ i, A.outWeight i = A.inWeight i
lemma isWeightBalanced_def (A : Matrix V V R) :
    A.IsWeightBalanced ↔ ∀ i, A.outWeight i = A.inWeight i := Iff.rfl
@[grind =] theorem isWeightBalanced_iff {A : Matrix V V R} :
    A.IsWeightBalanced ↔ ∀ i, A.outWeight i = A.inWeight i := Iff.rfl
theorem IsWeightBalanced.outWeight_eq_inWeight {A : Matrix V V R} (hA : A.IsWeightBalanced)
    (i : V) : A.outWeight i = A.inWeight i := hA i
/-- Every symmetric matrix is weight-balanced. -/
theorem IsSymm.isWeightBalanced {A : Matrix V V R} (hA : A.IsSymm) : A.IsWeightBalanced :=
  fun i ↦ by rw [← outWeight_transpose, hA]
/-- Transposition preserves and reflects weight balance. -/
@[simp] theorem isWeightBalanced_transpose_iff {A : Matrix V V R} :
    Aᵀ.IsWeightBalanced ↔ A.IsWeightBalanced := ⟨fun h i ↦ (h i).symm, fun h i ↦ (h i).symm⟩
@[simp] theorem isWeightBalanced_zero : (0 : Matrix V V R).IsWeightBalanced := fun _ ↦ rfl
/-- Principal reindexing along an equivalence preserves and reflects weight balance. -/
theorem isWeightBalanced_submatrix_equiv [Fintype W] {A : Matrix V V R} (e : W ≃ V) :
    (A.submatrix e e).IsWeightBalanced ↔ A.IsWeightBalanced := by
  simp only [isWeightBalanced_iff, outWeight_submatrix_equiv, inWeight_submatrix_equiv]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩
end AddCommMonoid

section OrderedWeight
variable [PartialOrder R] [AddCommMonoid R] [IsOrderedAddMonoid R]
/-- Every weighted out-degree of a nonnegative weight matrix is nonnegative. -/
theorem outWeight_nonneg {A : Matrix V V R} (hA : ∀ i j, 0 ≤ A i j) (i : V) :
    0 ≤ A.outWeight i := Finset.sum_nonneg fun j _ ↦ hA i j
/-- Every weighted in-degree of a nonnegative weight matrix is nonnegative. -/
theorem inWeight_nonneg {A : Matrix V V R} (hA : ∀ i j, 0 ≤ A i j) (i : V) :
    0 ≤ A.inWeight i := Finset.sum_nonneg fun j _ ↦ hA j i
end OrderedWeight

section OutLaplacian
variable [DecidableEq V]

section AddCommGroup
variable [AddCommGroup R]
/-- The out-Laplacian `Matrix.diagonal A.outWeight - A` of a square matrix `A`. -/
def outLaplacian (A : Matrix V V R) : Matrix V V R := Matrix.diagonal A.outWeight - A
theorem outLaplacian_def (A : Matrix V V R) :
    A.outLaplacian = Matrix.diagonal A.outWeight - A := rfl
@[simp, grind =] theorem outLaplacian_apply (A : Matrix V V R) (i j : V) :
    A.outLaplacian i j = (if i = j then A.outWeight i else 0) - A i j := by
  simp [outLaplacian_def, diagonal_apply]
theorem outLaplacian_diag (A : Matrix V V R) (i : V) :
    A.outLaplacian i i = A.outWeight i - A i i := by simp
theorem outLaplacian_apply_of_ne (A : Matrix V V R) {i j : V} (hij : i ≠ j) :
    A.outLaplacian i j = -A i j := by simp [hij]
@[simp] theorem outLaplacian_zero : (0 : Matrix V V R).outLaplacian = 0 := by ext; simp
/-- The out-Laplacian of `A` is symmetric if and only if `A` is symmetric. -/
@[simp] theorem isSymm_outLaplacian_iff (A : Matrix V V R) :
    A.outLaplacian.IsSymm ↔ A.IsSymm := by
  refine ⟨fun h ↦ ext fun i j ↦ ?_, fun h ↦ ext fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · simpa [transpose_apply, hij, Ne.symm hij] using congrFun₂ h i j
  · by_cases hij : i = j
    · subst hij; rfl
    · have h' : A j i = A i j := h.apply i j
      simp [transpose_apply, hij, Ne.symm hij, h']
/-- Principal reindexing commutes with taking the out-Laplacian. -/
theorem outLaplacian_submatrix_equiv [Fintype W] [DecidableEq W] (A : Matrix V V R) (e : W ≃ V) :
    (A.submatrix e e).outLaplacian = A.outLaplacian.submatrix e e := by
  ext i j; simp [submatrix_apply, e.apply_eq_iff_eq]
/-- Cut-balance characterization: `A` is weight-balanced iff for every `s : Finset V`, the total
weight leaving `s` equals the total weight entering `s`. -/
theorem isWeightBalanced_iff_forall_cut_sum_eq (A : Matrix V V R) :
    A.IsWeightBalanced ↔
      ∀ s : Finset V, ∑ i ∈ s, ∑ j ∈ sᶜ, A i j = ∑ i ∈ sᶜ, ∑ j ∈ s, A i j := by
  classical
  have hsplit : ∀ s : Finset V,
      ∑ i ∈ s, (A.outWeight i - A.inWeight i) =
        (∑ i ∈ s, ∑ j ∈ sᶜ, A i j) - ∑ i ∈ sᶜ, ∑ j ∈ s, A i j := fun s ↦ by
    have h1 : ∑ i ∈ s, A.outWeight i = (∑ i ∈ s, ∑ j ∈ s, A i j) + ∑ i ∈ s, ∑ j ∈ sᶜ, A i j := by
      simp only [outWeight_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_sum_compl s (fun j ↦ A i j)).symm
    have h2 : ∑ i ∈ s, A.inWeight i = (∑ i ∈ s, ∑ j ∈ s, A j i) + ∑ j ∈ sᶜ, ∑ i ∈ s, A j i := by
      simp only [inWeight_def]
      rw [← Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_sum_compl s (fun j ↦ A j i),
        Finset.sum_add_distrib, Finset.sum_comm (s := s) (t := sᶜ)]
    rw [Finset.sum_sub_distrib, h1, h2, Finset.sum_comm (s := s) (t := s) (f := fun i j ↦ A j i)]
    abel
  refine ⟨fun h s ↦ sub_eq_zero.mp ?_, fun h i ↦ sub_eq_zero.mp ?_⟩
  · simpa [Finset.sum_congr rfl fun i _ ↦ sub_eq_zero.mpr (h i)] using (hsplit s).symm
  · simpa [h {i}] using hsplit {i}
end AddCommGroup

section Ring
variable [NonUnitalNonAssocRing R]
/-- Action of `A.outLaplacian` on a vector `x : V → R`. -/
theorem outLaplacian_mulVec_apply (A : Matrix V V R) (x : V → R) (i : V) :
    (A.outLaplacian *ᵥ x) i = ∑ j, A i j * (x i - x j) := by
  simp only [mulVec, dotProduct, outLaplacian_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, outWeight_def,
    Finset.sum_mul, mul_sub]
/-- Constant vectors lie in the right kernel of `A.outLaplacian`. -/
theorem outLaplacian_mulVec_const (A : Matrix V V R) (c : R) :
    A.outLaplacian *ᵥ (fun _ ↦ c) = 0 := by ext i; simp [outLaplacian_mulVec_apply]
/-- Any vector taking a uniform value on `V` lies in the right kernel of `A.outLaplacian`. -/
theorem outLaplacian_mulVec_eq_zero_of_const (A : Matrix V V R) {x : V → R}
    (hx : ∀ i j, x i = x j) : A.outLaplacian *ᵥ x = 0 := by
  ext i; rw [outLaplacian_mulVec_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hx i j, sub_self, mul_zero]
/-- Left multiplication of `A.outLaplacian` by a constant row vector `fun _ ↦ c`. -/
theorem vecMul_const_outLaplacian_apply (A : Matrix V V R) (c : R) (j : V) :
    ((fun _ ↦ c) ᵥ* A.outLaplacian) j = c * (A.outWeight j - A.inWeight j) := by
  simp only [vecMul, dotProduct, outLaplacian_apply, mul_sub, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inWeight_def,
    Finset.mul_sum]
end Ring

section UnitalRing
variable [Ring R]
/-- Left multiplication of `A.outLaplacian` by the all-ones vector gives `outWeight - inWeight`. -/
theorem vecMul_outLaplacian_apply (A : Matrix V V R) (j : V) :
    ((fun _ ↦ (1 : R)) ᵥ* A.outLaplacian) j = A.outWeight j - A.inWeight j := by
  simpa using vecMul_const_outLaplacian_apply A (1 : R) j
/-- Weight balance holds if and only if `(fun _ ↦ (1 : R)) ᵥ* A.outLaplacian = 0`. -/
theorem isWeightBalanced_iff_vecMul_one_outLaplacian (A : Matrix V V R) :
    A.IsWeightBalanced ↔ (fun _ ↦ (1 : R)) ᵥ* A.outLaplacian = 0 := by
  simp only [isWeightBalanced_iff, funext_iff, Pi.zero_apply, vecMul_outLaplacian_apply,
    sub_eq_zero]
end UnitalRing

end OutLaplacian
end WeightsAndBalance

/-! ### Symmetric out-Laplacian and weight-balance characterization -/

section SymOutLaplacianAndTFAE
variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The symmetric part `(2 : ℝ)⁻¹ • (A.outLaplacian + A.outLaplacianᵀ)` of the out-Laplacian. -/
noncomputable def symOutLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ :=
  (2 : ℝ)⁻¹ • (A.outLaplacian + A.outLaplacianᵀ)
theorem symOutLaplacian_def (A : Matrix V V ℝ) :
    A.symOutLaplacian = (2 : ℝ)⁻¹ • (A.outLaplacian + A.outLaplacianᵀ) := rfl
@[simp, grind =] theorem symOutLaplacian_apply (A : Matrix V V ℝ) (i j : V) :
    A.symOutLaplacian i j =
      (2 : ℝ)⁻¹ * ((if i = j then 2 * A.outWeight i else 0) - (A i j + A j i)) := by
  rw [symOutLaplacian_def, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
    outLaplacian_apply, outLaplacian_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij, Ne.symm hij]; ring
theorem symOutLaplacian_diag (A : Matrix V V ℝ) (i : V) :
    A.symOutLaplacian i i = A.outWeight i - A i i := by simp; ring
theorem symOutLaplacian_apply_of_ne (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    A.symOutLaplacian i j = -(2 : ℝ)⁻¹ * (A i j + A j i) := by simp [hij]; ring
@[simp] theorem symOutLaplacian_zero : (0 : Matrix V V ℝ).symOutLaplacian = 0 := by ext; simp

/-- The symmetric out-Laplacian is symmetric. -/
theorem isSymm_symOutLaplacian (A : Matrix V V ℝ) : A.symOutLaplacian.IsSymm := by
  ext i j
  simp only [transpose_apply, symOutLaplacian_apply, eq_comm (a := j) (b := i), add_comm (A j i)]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij]
/-- The symmetric out-Laplacian is Hermitian. -/
theorem isHermitian_symOutLaplacian (A : Matrix V V ℝ) : A.symOutLaplacian.IsHermitian :=
  isHermitian_iff_isSymm.mpr A.isSymm_symOutLaplacian
/-- For a symmetric matrix `A`, `A.symOutLaplacian = A.outLaplacian`. -/
theorem symOutLaplacian_eq_of_isSymm {A : Matrix V V ℝ} (hA : A.IsSymm) :
    A.symOutLaplacian = A.outLaplacian := by
  rw [symOutLaplacian_def, (isSymm_outLaplacian_iff A).mpr hA]; ext i j; simp; ring
/-- Principal reindexing commutes with taking the symmetric out-Laplacian. -/
theorem symOutLaplacian_submatrix_equiv [Fintype W] [DecidableEq W] (A : Matrix V V ℝ)
    (e : W ≃ V) : (A.submatrix e e).symOutLaplacian = A.symOutLaplacian.submatrix e e := by
  ext i j; simp [submatrix_apply, e.apply_eq_iff_eq]
/-- Quadratic forms of `A.symOutLaplacian` and `A.outLaplacian` coincide identically. -/
theorem dotProduct_symOutLaplacian_mulVec (A : Matrix V V ℝ) (x : V → ℝ) :
    x ⬝ᵥ A.symOutLaplacian *ᵥ x = x ⬝ᵥ A.outLaplacian *ᵥ x := by
  have htr : x ⬝ᵥ A.outLaplacianᵀ *ᵥ x = x ⬝ᵥ A.outLaplacian *ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [symOutLaplacian_def, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, htr,
    smul_eq_mul]; ring
/-- Action of `A.symOutLaplacian` on the all-ones vector measures half the balance defect. -/
theorem symOutLaplacian_mulVec_one_apply (A : Matrix V V ℝ) (j : V) :
    (A.symOutLaplacian *ᵥ (fun _ ↦ (1 : ℝ))) j = (2 : ℝ)⁻¹ * (A.outWeight j - A.inWeight j) := by
  rw [symOutLaplacian_def, smul_mulVec, add_mulVec, Pi.smul_apply, Pi.add_apply,
    outLaplacian_mulVec_const, Pi.zero_apply, zero_add, ← vecMul_transpose, transpose_transpose,
    vecMul_outLaplacian_apply, smul_eq_mul]
/-- For a weight-balanced matrix, constant vectors lie in the kernel of `A.symOutLaplacian`. -/
theorem symOutLaplacian_mulVec_const {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (c : ℝ) :
    A.symOutLaplacian *ᵥ (fun _ ↦ c) = 0 := by
  have h1 : A.symOutLaplacian *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext j; rw [symOutLaplacian_mulVec_one_apply, hbal j, sub_self, mul_zero, Pi.zero_apply]
  have hc : (fun _ : V ↦ c) = c • (fun _ : V ↦ (1 : ℝ)) := by ext; simp
  rw [hc, mulVec_smul, h1, smul_zero]

/-- Unconditionally (without nonnegativity), positive semidefiniteness of `A.symOutLaplacian`
forces `A` to be weight-balanced. -/
theorem isWeightBalanced_of_posSemidef_symOutLaplacian {A : Matrix V V ℝ}
    (hpsd : A.symOutLaplacian.PosSemidef) : A.IsWeightBalanced := by
  have hq : star (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ A.symOutLaplacian *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
    rw [star_trivial, dotProduct_symOutLaplacian_mulVec, outLaplacian_mulVec_const, dotProduct_zero]
  have h0 := hpsd.dotProduct_mulVec_zero_iff.mp hq
  intro j
  have hj := congrFun h0 j
  rw [symOutLaplacian_mulVec_one_apply, Pi.zero_apply] at hj; linarith

/-- For a nonnegative weight-balanced matrix, `A.symOutLaplacian` is weakly row diagonally dominant
with nonnegative diagonal entries and hence positive semidefinite. -/
theorem posSemidef_symOutLaplacian_of_isWeightBalanced {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) : A.symOutLaplacian.PosSemidef := by
  have herase : ∀ (i : V) (f : V → ℝ), ∑ j ∈ Finset.univ.erase i, f j = (∑ j, f j) - f i :=
    fun i f ↦ eq_sub_of_add_eq' (Finset.add_sum_erase _ _ (Finset.mem_univ i))
  have hdiag : ∀ i : V, 0 ≤ A.symOutLaplacian i i := fun i ↦ by
    rw [symOutLaplacian_diag, outWeight_def, ← herase]; exact Finset.sum_nonneg fun j _ ↦ hA i j
  have hdom : A.symOutLaplacian.IsRowDiagDominant := fun i ↦ by
    rw [offDiagRowSum_def, Real.norm_of_nonneg (hdiag i), symOutLaplacian_diag]
    have hoff : ∑ j ∈ Finset.univ.erase i, ‖A.symOutLaplacian i j‖ =
        (2 : ℝ)⁻¹ * ((∑ j ∈ Finset.univ.erase i, A i j) + ∑ j ∈ Finset.univ.erase i, A j i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [symOutLaplacian_apply_of_ne A (Finset.mem_erase.mp hj).1.symm, Real.norm_eq_abs, neg_mul,
        abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (hA i j) (hA j i)))]
    rw [hoff, herase, herase, ← outWeight_def, ← inWeight_def, ← hbal i]; linarith
  exact A.isHermitian_symOutLaplacian.posSemidef_of_isRowDiagDominant
    (fun i ↦ by simpa using hdiag i) hdom

/-- **Weight-balance three-way equivalence**: for a nonnegative matrix `A : Matrix V V ℝ`, weight
balance, left annihilation of `A.outLaplacian` by the all-ones vector, and positive
semidefiniteness of `A.symOutLaplacian` are equivalent. -/
theorem isWeightBalanced_tfae {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    List.TFAE [A.IsWeightBalanced, (fun _ ↦ (1 : ℝ)) ᵥ* A.outLaplacian = 0,
      A.symOutLaplacian.PosSemidef] := by
  tfae_have 1 ↔ 2 := isWeightBalanced_iff_vecMul_one_outLaplacian A
  tfae_have 1 → 3 := posSemidef_symOutLaplacian_of_isWeightBalanced hA
  tfae_have 3 → 1 := isWeightBalanced_of_posSemidef_symOutLaplacian
  tfae_finish

end SymOutLaplacianAndTFAE

/-! ### Dirichlet quadratic identities and vector-valued energy bounds -/

section DirichletForms
variable {V E : Type*} [Fintype V]

/-- General vector-valued Dirichlet decomposition on any real inner product space `E`. -/
theorem two_mul_sum_inner_dirichlet_eq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix V V ℝ) (x : V → E) :
    2 * ∑ i, inner ℝ (x i) (∑ j, A i j • (x i - x j)) =
      (∑ i, ∑ j, A i j * ‖x i - x j‖ ^ 2) + ∑ i, (A.outWeight i - A.inWeight i) * ‖x i‖ ^ 2 := by
  have h1 : ∑ i, inner ℝ (x i) (∑ j, A i j • (x i - x j)) =
      (∑ i, A.outWeight i * ‖x i‖ ^ 2) - ∑ i, ∑ j, A i j * inner ℝ (x i) (x j) := by
    simp only [inner_sum, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← outWeight_def]
  have h2 : ∑ i, ∑ j, A i j * ‖x i - x j‖ ^ 2 =
      (∑ i, A.outWeight i * ‖x i‖ ^ 2) - 2 * (∑ i, ∑ j, A i j * inner ℝ (x i) (x j)) +
        ∑ j, A.inWeight j * ‖x j‖ ^ 2 := by
    have hexp : ∀ i j, A i j * ‖x i - x j‖ ^ 2 =
        (A i j * ‖x i‖ ^ 2 - 2 * (A i j * inner ℝ (x i) (x j))) + A i j * ‖x j‖ ^ 2 := fun i j ↦ by
      rw [norm_sub_sq_real]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← outWeight_def]
    congr 1; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, ← inWeight_def]
  have hdef : ∑ i, (A.outWeight i - A.inWeight i) * ‖x i‖ ^ 2 =
      (∑ i, A.outWeight i * ‖x i‖ ^ 2) - ∑ i, A.inWeight i * ‖x i‖ ^ 2 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- Vector-valued Dirichlet energy identity on any real inner product space `E` for a
weight-balanced matrix `A : Matrix V V ℝ`. -/
theorem sum_inner_dirichlet_eq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced) (x : V → E) :
    ∑ i, inner ℝ (x i) (∑ j, A i j • (x i - x j)) =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, A i j * ‖x i - x j‖ ^ 2 := by
  have h0 : ∑ i, (A.outWeight i - A.inWeight i) * ‖x i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hbal i, sub_self, zero_mul]
  linarith [two_mul_sum_inner_dirichlet_eq A x]

/-- General scalar Dirichlet decomposition for any real weight matrix `A : Matrix V V ℝ`. -/
theorem two_mul_dotProduct_outLaplacian_mulVec_eq [DecidableEq V] (A : Matrix V V ℝ) (x : V → ℝ) :
    2 * (x ⬝ᵥ A.outLaplacian *ᵥ x) =
      (∑ i, ∑ j, A i j * (x i - x j) ^ 2) + ∑ i, (A.outWeight i - A.inWeight i) * (x i) ^ 2 := by
  have hlhs : ∑ i, inner ℝ (x i) (∑ j, A i j • (x i - x j)) = x ⬝ᵥ A.outLaplacian *ᵥ x := by
    simp [dotProduct, outLaplacian_mulVec_apply, mul_comm]
  simpa only [hlhs, Real.norm_eq_abs, sq_abs] using two_mul_sum_inner_dirichlet_eq A x

/-- Scalar Dirichlet quadratic identity for a weight-balanced matrix `A`. -/
theorem dotProduct_outLaplacian_mulVec_eq_dirichlet [DecidableEq V] {A : Matrix V V ℝ}
    (hbal : A.IsWeightBalanced) (x : V → ℝ) :
    x ⬝ᵥ A.outLaplacian *ᵥ x = (2 : ℝ)⁻¹ * ∑ i, ∑ j, A i j * (x i - x j) ^ 2 := by
  have h0 : ∑ i, (A.outWeight i - A.inWeight i) * (x i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hbal i, sub_self, zero_mul]
  linarith [two_mul_dotProduct_outLaplacian_mulVec_eq A x]

/-- Symmetric out-Laplacian Dirichlet quadratic identity for a weight-balanced matrix `A`. -/
theorem dotProduct_symOutLaplacian_mulVec_eq_dirichlet [DecidableEq V] {A : Matrix V V ℝ}
    (hbal : A.IsWeightBalanced) (x : V → ℝ) :
    x ⬝ᵥ A.symOutLaplacian *ᵥ x = (2 : ℝ)⁻¹ * ∑ i, ∑ j, A i j * (x i - x j) ^ 2 := by
  rw [dotProduct_symOutLaplacian_mulVec, dotProduct_outLaplacian_mulVec_eq_dirichlet hbal]

/-- General vector-valued Dirichlet upper bound for any nonnegative weight matrix `A`. -/
theorem sum_mul_norm_sub_sq_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (x : V → E) :
    ∑ i, ∑ j, A i j * ‖x i - x j‖ ^ 2 ≤
      2 * ∑ i, (A.outWeight i + A.inWeight i) * ‖x i‖ ^ 2 := by
  have hpara : ∀ i j, A i j * ‖x i - x j‖ ^ 2 ≤
      2 * (A i j * ‖x i‖ ^ 2) + 2 * (A i j * ‖x j‖ ^ 2) := fun i j ↦ by
    have hp := parallelogram_law_with_norm ℝ (x i) (x j)
    have hle : ‖x i - x j‖ ^ 2 ≤ 2 * ‖x i‖ ^ 2 + 2 * ‖x j‖ ^ 2 := by
      nlinarith [sq_nonneg ‖x i + x j‖]
    linarith [mul_le_mul_of_nonneg_left hle (hA i j)]
  calc
    ∑ i, ∑ j, A i j * ‖x i - x j‖ ^ 2
        ≤ ∑ i, ∑ j, (2 * (A i j * ‖x i‖ ^ 2) + 2 * (A i j * ‖x j‖ ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpara i j
    _ = 2 * (∑ i, A.outWeight i * ‖x i‖ ^ 2) + 2 * (∑ j, A.inWeight j * ‖x j‖ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← outWeight_def]
      congr 2; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, ← inWeight_def]
    _ = 2 * ∑ i, (A.outWeight i + A.inWeight i) * ‖x i‖ ^ 2 := by
      simp_rw [add_mul, Finset.sum_add_distrib]; ring

/-- Vector-valued Dirichlet upper bound for a nonnegative weight-balanced matrix `A`. -/
theorem sum_mul_norm_sub_sq_le_of_isWeightBalanced [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (x : V → E) :
    ∑ i, ∑ j, A i j * ‖x i - x j‖ ^ 2 ≤ 4 * ∑ i, A.outWeight i * ‖x i‖ ^ 2 := by
  have heq : ∑ i, (A.outWeight i + A.inWeight i) * ‖x i‖ ^ 2 =
      2 * ∑ i, A.outWeight i * ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hbal i]; ring
  linarith [sum_mul_norm_sub_sq_le hA x]

/-- Vector-valued Laplacian pairing bound for a nonnegative weight-balanced matrix `A`. -/
theorem sum_inner_dirichlet_le_two_mul_outWeight [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (x : V → E) :
    ∑ i, inner ℝ (x i) (∑ j, A i j • (x i - x j)) ≤ 2 * ∑ i, A.outWeight i * ‖x i‖ ^ 2 := by
  rw [sum_inner_dirichlet_eq hbal]
  linarith [sum_mul_norm_sub_sq_le_of_isWeightBalanced hA hbal x]

/-- Scalar quadratic-form upper bound for a nonnegative weight-balanced matrix `A`. -/
theorem dotProduct_outLaplacian_mulVec_le_two_mul_outWeight [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (x : V → ℝ) :
    x ⬝ᵥ A.outLaplacian *ᵥ x ≤ 2 * ∑ i, A.outWeight i * (x i) ^ 2 := by
  rw [dotProduct_outLaplacian_mulVec_eq_dirichlet hbal]
  have h := sum_mul_norm_sub_sq_le_of_isWeightBalanced hA hbal x
  simp only [Real.norm_eq_abs, sq_abs] at h; linarith

end DirichletForms

/-! ### Kernel characterizations under strong connectivity -/

section KernelCharacterization
variable {V E : Type*} [Fintype V]

/-- **Right-kernel rigidity for strongly connected nonnegative weight matrices**: every vector in
the right kernel of `A.outLaplacian` is constant (via `Matrix.eq_smul_of_mulVec_eq_zero`). -/
theorem eq_const_of_outLaplacian_mulVec_eq_zero [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hconn : A.IsStronglyConnected) {x : V → ℝ}
    (hx : A.outLaplacian *ᵥ x = 0) : ∃ c : ℝ, x = fun _ ↦ c := by
  have hwalk : ∀ i j, Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < (-A.outLaplacian) u v) i j := by
    have hrel : (fun u v ↦ u ≠ v ∧ 0 < (-A.outLaplacian) u v) = fun u v ↦ u ≠ v ∧ 0 < A u v := by
      ext u v; by_cases huv : u = v <;> simp [huv]
    rw [hrel]; exact (isStronglyConnected_iff_forall_ne_reflTransGen A).mp hconn
  obtain ⟨c, hc⟩ := eq_smul_of_mulVec_eq_zero (-A.outLaplacian)
    (fun i j hij ↦ by simpa [hij] using hA i j) hwalk (fun _ ↦ (1 : ℝ)) x (fun _ ↦ zero_lt_one)
    (by rw [neg_mulVec, outLaplacian_mulVec_const, neg_zero]) (by rw [neg_mulVec, hx, neg_zero])
  exact ⟨c, by simpa [Pi.smul_def] using hc⟩

/-- Right-kernel characterization for strongly connected nonnegative weight matrices. -/
theorem outLaplacian_mulVec_eq_zero_iff_forall_eq [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hconn : A.IsStronglyConnected) {x : V → ℝ} :
    A.outLaplacian *ᵥ x = 0 ↔ ∀ i j, x i = x j := by
  refine ⟨fun hx i j ↦ ?_, outLaplacian_mulVec_eq_zero_of_const A⟩
  obtain ⟨c, rfl⟩ := eq_const_of_outLaplacian_mulVec_eq_zero hA hconn hx; rfl

/-- On a nonempty finite vertex set, `ker A.outLaplacian.toLin'` is spanned by `fun _ ↦ 1` and has
`finrank` `1` for any strongly connected nonnegative weight matrix. -/
theorem finrank_ker_toLin'_outLaplacian_eq_one [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hconn : A.IsStronglyConnected) :
    Module.finrank ℝ (LinearMap.ker A.outLaplacian.toLin') = 1 := by
  have hker : LinearMap.ker A.outLaplacian.toLin' = ℝ ∙ (fun _ : V ↦ (1 : ℝ)) := by
    ext x; rw [LinearMap.mem_ker, toLin'_apply, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨c, hc⟩ := eq_const_of_outLaplacian_mulVec_eq_zero hA hconn hx
      exact ⟨c, by ext i; simp [hc]⟩
    · rintro ⟨c, rfl⟩
      have hconst : c • (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ c := by ext; simp
      rw [hconst, outLaplacian_mulVec_const]
  rw [hker]
  exact finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V))

/-- Vector-valued Dirichlet energy vanishes on a strongly connected nonnegative weight matrix iff
the map `x : V → E` is constant on `V`. -/
theorem sum_mul_norm_sub_sq_eq_zero_iff [NormedAddCommGroup E] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hconn : A.IsStronglyConnected) (x : V → E) :
    (∑ i, ∑ j, A i j * ‖x i - x j‖ ^ 2 = 0) ↔ ∀ i j, x i = x j := by
  refine ⟨fun h0 i j ↦ ?_,
    fun hconst ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · have hstep : ∀ {u v : V}, A.supportDigraph.Adj u v → x u = x v := fun {u v} huv ↦ by
      have hu : ∑ w, A u w * ‖x u - x w‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ mul_nonneg (hA a b) (sq_nonneg _)).mp h0 u (Finset.mem_univ u)
      have huv0 : A u v * ‖x u - x v‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          mul_nonneg (hA u b) (sq_nonneg _)).mp hu v (Finset.mem_univ v)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp huv0).resolve_left huv.ne')))
    induction hconn i j with
    | refl => rfl
    | tail _ huv ih => exact ih.trans (hstep huv)
  · rw [hconst i j, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- For a nonnegative, weight-balanced, strongly connected matrix `A`, `x ⬝ᵥ A.outLaplacian *ᵥ x`
vanishes iff `x` is constant. -/
theorem dotProduct_outLaplacian_mulVec_eq_zero_iff_forall_eq [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected)
    {x : V → ℝ} : x ⬝ᵥ A.outLaplacian *ᵥ x = 0 ↔ ∀ i j, x i = x j := by
  rw [dotProduct_outLaplacian_mulVec_eq_dirichlet hbal, mul_eq_zero, inv_eq_zero,
    or_iff_right (by norm_num : (2 : ℝ) ≠ 0)]
  simpa only [Real.norm_eq_abs, sq_abs] using sum_mul_norm_sub_sq_eq_zero_iff hA hconn x

/-- Constant-vector form of `dotProduct_outLaplacian_mulVec_eq_zero_iff_forall_eq`. -/
theorem eq_const_of_dotProduct_outLaplacian_eq_zero [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected)
    {x : V → ℝ} (hx : x ⬝ᵥ A.outLaplacian *ᵥ x = 0) : ∃ c : ℝ, x = fun _ ↦ c := by
  have hall := (dotProduct_outLaplacian_mulVec_eq_zero_iff_forall_eq hA hbal hconn).mp hx
  rcases isEmpty_or_nonempty V with hE | hN
  · exact ⟨0, funext fun i ↦ hE.elim i⟩
  · obtain ⟨i₀⟩ := hN; exact ⟨x i₀, funext fun i ↦ hall i i₀⟩

/-- For a nonnegative, weight-balanced, strongly connected matrix `A`, `A.symOutLaplacian *ᵥ x = 0`
holds iff `x` is constant on `V`. -/
theorem symOutLaplacian_mulVec_eq_zero_iff_forall_eq [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected)
    {x : V → ℝ} : A.symOutLaplacian *ᵥ x = 0 ↔ ∀ i j, x i = x j := by
  have hpsd := posSemidef_symOutLaplacian_of_isWeightBalanced hA hbal
  rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial, dotProduct_symOutLaplacian_mulVec,
    dotProduct_outLaplacian_mulVec_eq_zero_iff_forall_eq hA hbal hconn]

/-- Constant-vector form of `symOutLaplacian_mulVec_eq_zero_iff_forall_eq`. -/
theorem eq_const_of_symOutLaplacian_mulVec_eq_zero [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected)
    {x : V → ℝ} (hx : A.symOutLaplacian *ᵥ x = 0) : ∃ c : ℝ, x = fun _ ↦ c :=
  eq_const_of_dotProduct_outLaplacian_eq_zero hA hbal hconn
    (by rw [← dotProduct_symOutLaplacian_mulVec, hx, dotProduct_zero])

/-- For a nonnegative, weight-balanced, strongly connected matrix `A`, the left kernel of
`A.outLaplacian` consists precisely of constant vectors. -/
theorem vecMul_outLaplacian_eq_zero_iff_forall_eq [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected)
    {x : V → ℝ} : x ᵥ* A.outLaplacian = 0 ↔ ∀ i j, x i = x j := by
  have htr : A.outLaplacianᵀ = Aᵀ.outLaplacian := by
    ext i j
    simp only [transpose_apply, outLaplacian_apply, outWeight_transpose, eq_comm (a := j) (b := i)]
    by_cases hij : i = j
    · subst hij; simp [hbal i]
    · simp [hij]
  rw [show x ᵥ* A.outLaplacian = Aᵀ.outLaplacian *ᵥ x by
    rw [← htr, ← vecMul_transpose, transpose_transpose]]
  exact outLaplacian_mulVec_eq_zero_iff_forall_eq (fun i j ↦ hA j i)
    (isStronglyConnected_transpose_iff.mpr hconn)

/-- Strict positivity of the out-Laplacian quadratic form on nonzero zero-sum vectors for a
nonnegative, weight-balanced, strongly connected matrix `A`. -/
theorem dotProduct_outLaplacian_mulVec_pos_of_sum_eq_zero [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) (hconn : A.IsStronglyConnected)
    {x : V → ℝ} (hx_ne : x ≠ 0) (hx_sum : ∑ i, x i = 0) : 0 < x ⬝ᵥ A.outLaplacian *ᵥ x := by
  have hnn : 0 ≤ x ⬝ᵥ A.outLaplacian *ᵥ x := by
    simpa [dotProduct_symOutLaplacian_mulVec] using
      (posSemidef_symOutLaplacian_of_isWeightBalanced hA hbal).dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  obtain ⟨c, rfl⟩ := eq_const_of_dotProduct_outLaplacian_eq_zero hA hbal hconn h0.symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hx_sum
  exact hi₀ ((mul_eq_zero.mp hx_sum).resolve_left hcard.ne')

end KernelCharacterization

/-! ### Concrete `[Nontrivial]` witnesses and sharpness counterexamples -/

section Witnesses

/-- Directed `3`-cycle weight matrix on `Fin 3` with unit arcs `0 → 1 → 2 → 0`. -/
def directedCycle3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0
/-- Complete loopless undirected `3`-cycle weight matrix on `Fin 3`. -/
def undirectedCycle3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0
/-- Unbalanced strongly connected `3`-cycle on `Fin 3` with weight `2` on `0 → 1`. -/
def unbalancedCycle3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else if j = i + 1 then 1 else 0

@[simp, grind =] theorem directedCycle3_apply (i j : Fin 3) :
    directedCycle3 i j = if j = i + 1 then 1 else 0 := rfl
@[simp, grind =] theorem undirectedCycle3_apply (i j : Fin 3) :
    undirectedCycle3 i j = if i ≠ j then 1 else 0 := rfl
@[simp, grind =] theorem unbalancedCycle3_apply (i j : Fin 3) :
    unbalancedCycle3 i j = if i = 0 ∧ j = 1 then 2 else if j = i + 1 then 1 else 0 := rfl

private lemma isStronglyConnected_of_cycle3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : A.supportDigraph.Adj 0 1) (h12 : A.supportDigraph.Adj 1 2)
    (h20 : A.supportDigraph.Adj 2 0) : A.IsStronglyConnected := fun i j ↦ by
  fin_cases i <;> fin_cases j
  exacts [.refl, .single h01, .tail (.single h01) h12, .tail (.single h12) h20, .refl, .single h12,
    .single h20, .tail (.single h20) h01, .refl]

/-- Non-vacuity and asymmetry witness on `Fin 3`: `directedCycle3` is nonnegative, weight-balanced,
strongly connected, nonsymmetric, has `symOutLaplacian.PosSemidef`, and has strictly positive
Dirichlet energy at `(1, -1, 0)`. -/
theorem directedCycle3_properties :
    directedCycle3.IsNonnegWeightMatrix ∧ directedCycle3.IsWeightBalanced ∧
      directedCycle3.IsStronglyConnected ∧ ¬ directedCycle3.IsSymm ∧
      directedCycle3.symOutLaplacian.PosSemidef ∧
      0 < (![(1 : ℝ), -1, 0] ⬝ᵥ directedCycle3.outLaplacian *ᵥ ![(1 : ℝ), -1, 0]) := by
  have hnn : directedCycle3.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [directedCycle3_apply]; split_ifs <;> norm_num
  have hbal : directedCycle3.IsWeightBalanced := fun i ↦ by
    rw [outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]; fin_cases i <;> simp
  have hconn : directedCycle3.IsStronglyConnected :=
    isStronglyConnected_of_cycle3 (by simp) (by simp) (by simp)
  have hnsym : ¬ directedCycle3.IsSymm := fun h ↦ by
    have h01 : directedCycle3 1 0 = directedCycle3 0 1 := h.apply 0 1; simp at h01
  refine ⟨hnn, hbal, hconn, hnsym, posSemidef_symOutLaplacian_of_isWeightBalanced hnn hbal, ?_⟩
  refine dotProduct_outLaplacian_mulVec_pos_of_sum_eq_zero hnn hbal hconn ?_
    (by simp [Fin.sum_univ_three])
  intro h0; have := congrFun h0 0; norm_num at this

/-- Symmetric connected witness on `Fin 3`: `undirectedCycle3` is nonnegative, symmetric,
weight-balanced, strongly connected, and has `symOutLaplacian = outLaplacian` positive
semidefinite. -/
theorem undirectedCycle3_properties :
    undirectedCycle3.IsNonnegWeightMatrix ∧ undirectedCycle3.IsSymm ∧
      undirectedCycle3.IsWeightBalanced ∧ undirectedCycle3.IsStronglyConnected ∧
      undirectedCycle3.symOutLaplacian = undirectedCycle3.outLaplacian ∧
      undirectedCycle3.outLaplacian.PosSemidef := by
  have hnn : undirectedCycle3.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [undirectedCycle3_apply]; split_ifs <;> norm_num
  have hsym : undirectedCycle3.IsSymm := ext fun i j ↦ by
    simp only [transpose_apply, undirectedCycle3_apply, ne_comm]
  have hconn : undirectedCycle3.IsStronglyConnected := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact .refl
    · exact .single (by simp [hij])
  have heq := symOutLaplacian_eq_of_isSymm hsym
  refine ⟨hnn, hsym, hsym.isWeightBalanced, hconn, heq, ?_⟩
  rw [← heq]; exact posSemidef_symOutLaplacian_of_isWeightBalanced hnn hsym.isWeightBalanced

/-- Disconnected balanced negative witness on `Fin 3`: `0` and a single undirected edge on `{0, 1}`
are nonnegative, symmetric, and weight-balanced, yet fail strong connectivity and admit a
nonconstant vector in `ker outLaplacian`. -/
theorem disconnected_balanced_three_witness :
    (¬ (0 : Matrix (Fin 3) (Fin 3) ℝ).IsStronglyConnected) ∧
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A ≠ 0 ∧ A.IsNonnegWeightMatrix ∧ A.IsSymm ∧
        A.IsWeightBalanced ∧ ¬ A.IsStronglyConnected ∧
        ∃ x : Fin 3 → ℝ, A.outLaplacian *ᵥ x = 0 ∧ x 0 ≠ x 2 := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rcases Relation.ReflTransGen.cases_head (hc 0 1) with h | ⟨_, hadj, _⟩
    · exact absurd h (by decide)
    · simp at hadj
  · let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    have hnn : A.IsNonnegWeightMatrix := fun i j ↦ by
      simp only [A, of_apply]; split_ifs <;> norm_num
    have hsym : A.IsSymm := ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
    have hnc : ¬ A.IsStronglyConnected := fun hc ↦ by
      refine (isStronglyConnected_iff_no_cut fun i j _ ↦ hnn i j).mp hc {0, 1} ⟨0, by simp⟩
        (fun hu ↦ by have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hu.symm ▸ trivial; simp at this)
        fun i hi j hj ↦ ?_
      have hj2 : j = 2 := by fin_cases j <;> simp_all
      subst hj2; fin_cases i <;> simp [A]
    refine ⟨A, fun h ↦ by have h01 := congrFun₂ h 0 1; simp [A] at h01, hnn, hsym,
      hsym.isWeightBalanced, hnc, ![(0 : ℝ), 0, 1], ?_, by norm_num⟩
    ext i; fin_cases i <;> simp [A, outLaplacian_mulVec_apply]

/-- Unbalanced strongly connected negative witness on `Fin 3`: `unbalancedCycle3` is nonnegative
and strongly connected, yet fails weight balance and `symOutLaplacian.PosSemidef`. -/
theorem unbalancedCycle3_properties :
    unbalancedCycle3.IsNonnegWeightMatrix ∧ unbalancedCycle3.IsStronglyConnected ∧
      ¬ unbalancedCycle3.IsWeightBalanced ∧ ¬ unbalancedCycle3.symOutLaplacian.PosSemidef := by
  have hnn : unbalancedCycle3.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [unbalancedCycle3_apply]; split_ifs <;> norm_num
  have hconn : unbalancedCycle3.IsStronglyConnected :=
    isStronglyConnected_of_cycle3 (by simp) (by simp) (by simp)
  have hnbal : ¬ unbalancedCycle3.IsWeightBalanced := fun hb ↦ by
    have h0 := hb 0
    rw [outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three] at h0; simp at h0
  exact ⟨hnn, hconn, hnbal, fun hpsd ↦ hnbal (isWeightBalanced_of_posSemidef_symOutLaplacian hpsd)⟩

/-- Sharpness of nonnegativity on `Fin 2`: a signed symmetric weight-balanced matrix whose
symmetric out-Laplacian fails to be positive semidefinite. -/
theorem signed_balanced_not_posSemidef_twoByTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![-1, 0]]
    A.IsSymm ∧ A.IsWeightBalanced ∧ ¬ A.IsNonnegWeightMatrix ∧ ¬ A.symOutLaplacian.PosSemidef := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![-1, 0]]
  have hsym : A.IsSymm := ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨hsym, hsym.isWeightBalanced, fun h ↦ by have h01 := h 0 1; norm_num [A] at h01,
    fun hpsd ↦ ?_⟩
  have hq := hpsd.dotProduct_mulVec_nonneg ![(1 : ℝ), 0]
  rw [star_trivial, dotProduct_symOutLaplacian_mulVec] at hq
  simp [A, dotProduct, outLaplacian_mulVec_apply, Fin.sum_univ_two] at hq; norm_num at hq

end Witnesses

end Matrix
