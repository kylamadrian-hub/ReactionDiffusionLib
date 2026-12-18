module

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Connected
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# M-Matrices, Block Irreducibility, and Almost Non-Singular M-Matrices

Block reducibility and irreducibility for arbitrary square matrices, the diagonal-perturbation
determinant expansion over commutative rings, and the real theory of M-matrices, nonsingular
M-matrices, singular M-matrices, and almost non-singular M-matrices (including the diagonal
perturbation TFAE, positive-nullvector characterization, one-dimensional kernel, rank
`Fintype.card ι - 1`, and concrete `2 × 2` separation witnesses).

## Main declarations

* `Matrix.IsBlockReducible`, `Matrix.isBlockReducible_def`, `Matrix.isBlockReducible_iff`,
  `Matrix.isBlockReducible_iff_exists_equiv_fromBlocks`,
  `Matrix.det_eq_principalMinor_mul_principalMinor_compl_of_block_zero`,
  `Matrix.IsBlockReducible.exists_det_eq_principalMinor_mul_principalMinor_compl`,
  `Matrix.isBlockReducible_add_diagonal_iff`, `Matrix.IsBlockIrreducible`,
  `Matrix.isBlockIrreducible_def`, `Matrix.isBlockIrreducible_iff`,
  `Matrix.IsBlockIrreducible.nonempty`, `Matrix.IsBlockIrreducible.not_isBlockReducible`,
  `Matrix.IsBlockIrreducible.exists_apply_ne_zero_of_nonempty_of_ne_univ`,
  `Matrix.isBlockIrreducible_add_diagonal_iff`, `Matrix.IsIrreducible.isBlockIrreducible`,
  `Matrix.isIrreducible_iff_isBlockIrreducible_of_diag_pos`,
  `Matrix.isIrreducible_iff_isBlockIrreducible`,
  `Matrix.IsBlockIrreducible.isIrreducible_smul_one_sub`.
* `Matrix.det_add_diagonal_piSingle`, `Matrix.det_add_diagonal`.
* `Matrix.IsMMatrix`, `Matrix.isMMatrix_def`, `Matrix.isMMatrix_iff`,
  `Matrix.IsNonsingularMMatrix`, `Matrix.isNonsingularMMatrix_def`,
  `Matrix.isNonsingularMMatrix_iff`, `Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix`,
  `Matrix.IsSingularMMatrix`, `Matrix.isSingularMMatrix_def`, `Matrix.isSingularMMatrix_iff`,
  `Matrix.IsAlmostNonsingularMMatrix`, `Matrix.isAlmostNonsingularMMatrix_def`,
  `Matrix.isAlmostNonsingularMMatrix_iff`.
* `Matrix.IsZMatrix.tfae_isAlmostNonsingularMMatrix`,
  `Matrix.IsZMatrix.isAlmostNonsingularMMatrix_iff_forall_add_diagonal_isNonsingularMMatrix`,
  `Matrix.IsZMatrix.isAlmostNonsingularMMatrix_iff_det_nonneg_and_strictMono`,
  `Matrix.IsAlmostNonsingularMMatrix.det_add_diagonal_pos`,
  `Matrix.IsAlmostNonsingularMMatrix.det_add_diagonal_ne_zero`,
  `Matrix.IsAlmostNonsingularMMatrix.eq_zero_of_det_add_diagonal_eq_zero`.
* `Matrix.IsZMatrix.isMMatrix_of_exists_pos_mulVec_eq_zero`,
  `Matrix.IsZMatrix.isSingularMMatrix_of_exists_pos_mulVec_eq_zero`,
  `Matrix.IsZMatrix.isAlmostNonsingularMMatrix_and_det_eq_zero_iff`,
  `Matrix.IsZMatrix.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible`,
  `Matrix.IsZMatrix.rank_of_isBlockIrreducible_of_mulVec_eq_zero`.
* `Matrix.exists_isNonsingularMMatrix_twoByTwo`,
  `Matrix.exists_isAlmostNonsingularMMatrix_isSingularMMatrix_twoByTwo`,
  `Matrix.exists_isSingularMMatrix_not_isAlmostNonsingularMMatrix_twoByTwo`,
  `Matrix.exists_isZMatrix_not_isMMatrix_twoByTwo`.
-/

@[expose] public section

open scoped Matrix Topology
open Filter

namespace Matrix

private lemma exists_notMem_of_ne_univ {ι : Type*} [Fintype ι] {s : Finset ι}
    (hs : s ≠ Finset.univ) : ∃ x : ι, x ∉ s := by
  by_contra hall; push Not at hall; exact hs (Finset.eq_univ_iff_forall.mpr hall)

private lemma compl_nonempty_and_ne_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι}
    (hs : s.Nonempty) (hs_ne : s ≠ Finset.univ) : sᶜ.Nonempty ∧ sᶜ ≠ Finset.univ := by
  obtain ⟨x, hx⟩ := exists_notMem_of_ne_univ hs_ne
  obtain ⟨y, hy⟩ := hs
  exact ⟨⟨x, Finset.mem_compl.mpr hx⟩, fun h ↦ Finset.mem_compl.mp (h ▸ Finset.mem_univ y) hy⟩

/-! ### 1. Block reducibility and irreducibility -/

section BlockReducible

section Basic

variable {ι κ R : Type*} [Fintype ι] [Zero R]

/-- A finite square matrix `A : Matrix ι ι R` is **block-reducible** if there exists a proper
nonempty subset `s : Finset ι` such that `A i j = 0` for all `i ∉ s` and `j ∈ s`. -/
def IsBlockReducible (A : Matrix ι ι R) : Prop :=
  ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧ ∀ i ∉ s, ∀ j ∈ s, A i j = 0

/-- Definitional expansion of `Matrix.IsBlockReducible`. -/
theorem isBlockReducible_def (A : Matrix ι ι R) :
    A.IsBlockReducible ↔
      ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧ ∀ i ∉ s, ∀ j ∈ s, A i j = 0 := Iff.rfl

/-- `A.IsBlockReducible` holds iff some proper nonempty subset cuts off its incoming entries. -/
@[simp, grind =]
theorem isBlockReducible_iff {A : Matrix ι ι R} :
    A.IsBlockReducible ↔
      ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧ ∀ i ∉ s, ∀ j ∈ s, A i j = 0 := Iff.rfl

/-- A finite square matrix `A : Matrix ι ι R` is **block-irreducible** if `ι` is nonempty and `A`
is not block-reducible. -/
def IsBlockIrreducible (A : Matrix ι ι R) : Prop :=
  Nonempty ι ∧ ¬ A.IsBlockReducible

/-- Definitional expansion of `Matrix.IsBlockIrreducible`. -/
theorem isBlockIrreducible_def (A : Matrix ι ι R) :
    A.IsBlockIrreducible ↔ Nonempty ι ∧ ¬ A.IsBlockReducible := Iff.rfl

/-- `A.IsBlockIrreducible` holds iff `ι` is nonempty and `A` is not block-reducible. -/
@[simp, grind =]
theorem isBlockIrreducible_iff {A : Matrix ι ι R} :
    A.IsBlockIrreducible ↔ Nonempty ι ∧ ¬ A.IsBlockReducible := Iff.rfl

/-- A block-irreducible matrix has nonempty index type. -/
theorem IsBlockIrreducible.nonempty {A : Matrix ι ι R} (hA : A.IsBlockIrreducible) : Nonempty ι :=
  hA.1

/-- A block-irreducible matrix is not block-reducible. -/
theorem IsBlockIrreducible.not_isBlockReducible {A : Matrix ι ι R} (hA : A.IsBlockIrreducible) :
    ¬ A.IsBlockReducible := hA.2

/-- In a block-irreducible matrix, every proper nonempty subset `s` admits an entry `A i j ≠ 0`
with `i ∉ s` and `j ∈ s`. -/
theorem IsBlockIrreducible.exists_apply_ne_zero_of_nonempty_of_ne_univ {A : Matrix ι ι R}
    (hA : A.IsBlockIrreducible) {s : Finset ι} (hs : s.Nonempty) (hs_ne : s ≠ Finset.univ) :
    ∃ i ∉ s, ∃ j ∈ s, A i j ≠ 0 := by
  by_contra hno; push Not at hno; exact hA.2 ⟨s, hs, hs_ne, hno⟩

end Basic

/-- Block reducibility is equivalent to simultaneous permutation similarity to a nontrivial block
upper-triangular matrix `Matrix.fromBlocks A₁ B 0 A₂`. -/
theorem isBlockReducible_iff_exists_equiv_fromBlocks.{u, v} {ι : Type u} {R : Type v} [Fintype ι]
    [Zero R] {A : Matrix ι ι R} :
    A.IsBlockReducible ↔
      ∃ (κ₁ κ₂ : Type u), Nonempty κ₁ ∧ Nonempty κ₂ ∧
        ∃ (e : κ₁ ⊕ κ₂ ≃ ι) (A₁ : Matrix κ₁ κ₁ R) (B : Matrix κ₁ κ₂ R) (A₂ : Matrix κ₂ κ₂ R),
          A.submatrix e e = fromBlocks A₁ B 0 A₂ := by
  classical
  constructor
  · rintro ⟨s, ⟨x₁, hx₁⟩, hs_ne, hzero⟩
    obtain ⟨x₂, hx₂⟩ := exists_notMem_of_ne_univ hs_ne
    let e : {x : ι // x ∈ s} ⊕ {x : ι // x ∉ s} ≃ ι :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x ↦ if hx : x ∈ s then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
        left_inv := fun z ↦ by rcases z with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx]
        right_inv := fun x ↦ by by_cases hx : x ∈ s <;> simp [hx] }
    refine ⟨{x : ι // x ∈ s}, {x : ι // x ∉ s}, ⟨⟨x₁, hx₁⟩⟩, ⟨⟨x₂, hx₂⟩⟩, e,
      A.submatrix Subtype.val Subtype.val, A.submatrix Subtype.val Subtype.val,
      A.submatrix Subtype.val Subtype.val, ?_⟩
    ext (r | r) (c | c)
    · rfl
    · rfl
    · exact hzero r.1 r.2 c.1 c.2
    · rfl
  · rintro ⟨κ₁, κ₂, ⟨k₁⟩, ⟨k₂⟩, e, A₁, B, A₂, heq⟩
    let s : Finset ι := Finset.univ.filter fun x ↦ (e.symm x).isLeft
    have hs : s.Nonempty := ⟨e (Sum.inl k₁), by simp [s]⟩
    have hs_ne : s ≠ Finset.univ := fun huniv ↦ by
      have hmem : e (Sum.inr k₂) ∈ s := huniv ▸ Finset.mem_univ _
      simp [s] at hmem
    refine ⟨s, hs, hs_ne, fun i hi j hj ↦ ?_⟩
    have hi' : ¬ (e.symm i).isLeft := by simpa [s] using hi
    have hj' : (e.symm j).isLeft := by simpa [s] using hj
    cases hri : e.symm i with
    | inl a => simp [hri] at hi'
    | inr a =>
      cases hcj : e.symm j with
      | inr b => simp [hcj] at hj'
      | inl b =>
        have hi_eq : e (Sum.inr a) = i := by rw [← hri, e.apply_symm_apply]
        have hj_eq : e (Sum.inl b) = j := by rw [← hcj, e.apply_symm_apply]
        simpa [hi_eq, hj_eq] using congr_fun₂ heq (Sum.inr a) (Sum.inl b)

section Invariance

variable {ι κ R : Type*} [Fintype ι] [Zero R]

/-- Transposition preserves and reflects block reducibility. -/
theorem isBlockReducible_transpose_iff {A : Matrix ι ι R} :
    Aᵀ.IsBlockReducible ↔ A.IsBlockReducible := by
  classical
  constructor <;> rintro ⟨s, hs, hs_ne, hzero⟩ <;>
    obtain ⟨hcne, hcnu⟩ := compl_nonempty_and_ne_univ hs hs_ne <;>
    exact ⟨sᶜ, hcne, hcnu, fun i hi j hj ↦ hzero j (Finset.mem_compl.mp hj) i (by simpa using hi)⟩

/-- Transposition preserves and reflects block irreducibility. -/
theorem isBlockIrreducible_transpose_iff {A : Matrix ι ι R} :
    Aᵀ.IsBlockIrreducible ↔ A.IsBlockIrreducible := by
  rw [isBlockIrreducible_iff, isBlockIrreducible_iff, isBlockReducible_transpose_iff]

private lemma isBlockReducible_of_submatrix_equiv [Fintype κ] {A : Matrix ι ι R} (e : κ ≃ ι)
    (h : (A.submatrix e e).IsBlockReducible) : A.IsBlockReducible := by
  classical
  obtain ⟨s, hs, hs_ne, hzero⟩ := h
  refine ⟨s.map e.toEmbedding, hs.map, fun huniv ↦ hs_ne ?_, fun i hi j hj ↦ ?_⟩
  · ext k
    rcases Finset.mem_map.mp (huniv ▸ Finset.mem_univ (e k)) with ⟨k', hk', hfk⟩
    simpa [e.injective hfk] using hk'
  · have hi' : e.symm i ∉ s := fun hm ↦ hi (Finset.mem_map.mpr ⟨e.symm i, hm, by simp⟩)
    rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
    simpa using hzero (e.symm i) hi' j' hj'

/-- Simultaneous reindexing along a bijection preserves and reflects block reducibility. -/
theorem isBlockReducible_submatrix_equiv_iff [Fintype κ] {A : Matrix ι ι R} (e : κ ≃ ι) :
    (A.submatrix e e).IsBlockReducible ↔ A.IsBlockReducible :=
  ⟨isBlockReducible_of_submatrix_equiv e, fun h ↦
    isBlockReducible_of_submatrix_equiv e.symm (by simpa using h)⟩

/-- Simultaneous reindexing along a bijection preserves and reflects block irreducibility. -/
theorem isBlockIrreducible_submatrix_equiv_iff [Fintype κ] {A : Matrix ι ι R} (e : κ ≃ ι) :
    (A.submatrix e e).IsBlockIrreducible ↔ A.IsBlockIrreducible := by
  rw [isBlockIrreducible_iff, isBlockIrreducible_iff, isBlockReducible_submatrix_equiv_iff e,
    e.nonempty_congr]

end Invariance

section Algebra

variable {ι R : Type*} [Fintype ι]

/-- Adding any diagonal matrix preserves and reflects block reducibility. -/
theorem isBlockReducible_add_diagonal_iff [DecidableEq ι] [AddZeroClass R]
    (A : Matrix ι ι R) (d : ι → R) : (A + diagonal d).IsBlockReducible ↔ A.IsBlockReducible := by
  constructor <;> rintro ⟨s, hs, hs_ne, hzero⟩ <;>
    exact ⟨s, hs, hs_ne, fun i hi j hj ↦ by
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simpa [hij] using hzero i hi j hj⟩

/-- Adding any diagonal matrix preserves and reflects block irreducibility. -/
theorem isBlockIrreducible_add_diagonal_iff [DecidableEq ι] [AddZeroClass R]
    (A : Matrix ι ι R) (d : ι → R) :
    (A + diagonal d).IsBlockIrreducible ↔ A.IsBlockIrreducible := by
  rw [isBlockIrreducible_iff, isBlockIrreducible_iff, isBlockReducible_add_diagonal_iff]

/-- Negation preserves and reflects block reducibility. -/
theorem isBlockReducible_neg_iff [AddGroup R] (A : Matrix ι ι R) :
    (-A).IsBlockReducible ↔ A.IsBlockReducible := by
  constructor <;> rintro ⟨s, hs, hs_ne, hzero⟩ <;>
    exact ⟨s, hs, hs_ne, fun i hi j hj ↦ by simpa using hzero i hi j hj⟩

/-- Negation preserves and reflects block irreducibility. -/
theorem isBlockIrreducible_neg_iff [AddGroup R] (A : Matrix ι ι R) :
    (-A).IsBlockIrreducible ↔ A.IsBlockIrreducible := by
  rw [isBlockIrreducible_iff, isBlockIrreducible_iff, isBlockReducible_neg_iff]

/-- A matrix with a vanishing lower-left block on `sᶜ × s` has determinant equal to the product
of its complementary principal minors `A.principalMinor s * A.principalMinor sᶜ`. -/
theorem det_eq_principalMinor_mul_principalMinor_compl_of_block_zero [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} {s : Finset ι} (hzero : ∀ i ∉ s, ∀ j ∈ s, A i j = 0) :
    A.det = A.principalMinor s * A.principalMinor sᶜ := by
  let e : ↥s ⊕ ↥(sᶜ) ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦
        if hx : x ∈ s then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · simp [Finset.mem_compl.mp hx]
      right_inv := fun x ↦ by by_cases hx : x ∈ s <;> simp [hx] }
  rw [← det_submatrix_equiv_self e]
  have hblocks : A.submatrix e e =
      fromBlocks (A.submatrix (Subtype.val : ↥s → ι) Subtype.val)
        (A.submatrix (Subtype.val : ↥s → ι) (Subtype.val : ↥(sᶜ) → ι)) 0
        (A.submatrix (Subtype.val : ↥(sᶜ) → ι) Subtype.val) := by
    ext (r | r) (c | c)
    · rfl
    · rfl
    · exact hzero r.1 (Finset.mem_compl.mp r.2) c.1 c.2
    · rfl
  rw [hblocks, det_fromBlocks_zero₂₁, ← principalMinor_def, ← principalMinor_def]

/-- The determinant of a block-reducible matrix factors as the product of two complementary
proper principal minors. -/
theorem IsBlockReducible.exists_det_eq_principalMinor_mul_principalMinor_compl [DecidableEq ι]
    [CommRing R] {A : Matrix ι ι R} (hA : A.IsBlockReducible) :
    ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧
      A.det = A.principalMinor s * A.principalMinor sᶜ := by
  obtain ⟨s, hs, hs_ne, hzero⟩ := hA
  exact ⟨s, hs, hs_ne, det_eq_principalMinor_mul_principalMinor_compl_of_block_zero hzero⟩

end Algebra

section BridgeStrongConn

/-- A block-irreducible matrix with nonnegative off-diagonal entries has strongly connected
off-diagonal positive-entry graph (under `Relation.ReflTransGen`). -/
theorem IsBlockIrreducible.forall_reflTransGen_ne_and_pos {ι R : Type*} [Fintype ι]
    [PartialOrder R] [Zero R] {N : Matrix ι ι R}
    (hoff : ∀ i j, i ≠ j → 0 ≤ N i j) (hirr : N.IsBlockIrreducible) :
    ∀ i j : ι, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < N a b) i j := by
  classical
  rw [forall_reflTransGen_ne_and_pos_iff N hoff]
  intro s hs hs_ne hcut
  let t : Finset ι := (Finset.univ.filter fun x ↦ x ∈ s)ᶜ
  have ht_ne : t.Nonempty := by
    have : ∃ x : ι, x ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨x, hx⟩ := this
    exact ⟨x, by simp [t, hx]⟩
  have ht_nu : t ≠ Finset.univ := fun huniv ↦ by
    obtain ⟨x, hx⟩ := hs
    have hxmem : x ∈ t := huniv ▸ Finset.mem_univ x
    simp [t, hx] at hxmem
  obtain ⟨i, hi, j, hj, hij⟩ := hirr.exists_apply_ne_zero_of_nonempty_of_ne_univ ht_ne ht_nu
  exact hij (hcut i (by simpa [t] using hi) j (by simpa [t] using hj))

end BridgeStrongConn

section BridgeIrreducible

private lemma exists_pos_path_of_reflTransGen {ι R : Type*} [Ring R] [LinearOrder R]
    {N : Matrix ι ι R} {i j : ι}
    (h : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < N a b) i j) (hij : i ≠ j) :
    ∃ p : @Quiver.Path ι N.toQuiver i j, 0 < @Quiver.Path.length ι N.toQuiver i j p := by
  let _ : Quiver ι := N.toQuiver
  induction h with
  | refl => exact absurd rfl hij
  | @tail b c _ hbc ih =>
    by_cases hib : i = b
    · subst hib
      exact ⟨@Quiver.Hom.toPath ι N.toQuiver i c (PLift.up hbc.2), by
        rw [Quiver.Path.length_toPath]; exact Nat.zero_lt_one⟩
    · obtain ⟨p, _⟩ := ih hib
      exact ⟨@Quiver.Path.cons ι N.toQuiver i b c p (PLift.up hbc.2), by
        rw [Quiver.Path.length_cons]; exact Nat.succ_pos _⟩

variable {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R]

/-- Every `Matrix.IsIrreducible` matrix on a nonempty finite index type is block-irreducible. -/
theorem IsIrreducible.isBlockIrreducible [Nonempty ι] {N : Matrix ι ι R} (hN : N.IsIrreducible) :
    N.IsBlockIrreducible := by
  classical
  refine ⟨‹Nonempty ι›, fun ⟨s, ⟨j, hj⟩, hs_ne, hzero⟩ ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_notMem_of_ne_univ hs_ne
  obtain ⟨p, _⟩ := hN.connected i j
  have hcross : ∀ {b : ι} (q : @Quiver.Path ι N.toQuiver i b),
      b ∈ s → ∃ u ∉ s, ∃ v ∈ s, 0 < N u v := by
    intro b q hb
    induction q with
    | nil => exact absurd hb hi
    | @cons c d _ e ih =>
      by_cases hc : c ∈ s
      · exact ih hc
      · exact ⟨c, hc, d, hb, e.down⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hcross p hj
  exact huv.ne' (hzero u hu v hv)

/-- A block-irreducible entrywise nonnegative matrix with strictly positive diagonal entries is
`Matrix.IsIrreducible` (including on `Subsingleton` index types). -/
theorem isIrreducible_of_isBlockIrreducible_of_diag_pos {N : Matrix ι ι R}
    (hnn : N.IsEntrywiseNonneg) (hdiag : ∀ i, 0 < N i i) (hirr : N.IsBlockIrreducible) :
    N.IsIrreducible := by
  let _ : Quiver ι := N.toQuiver
  refine ⟨fun i j ↦ hnn.apply i j, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨@Quiver.Hom.toPath ι N.toQuiver i i (PLift.up (hdiag i)), by
      rw [Quiver.Path.length_toPath]; exact Nat.zero_lt_one⟩
  · exact exists_pos_path_of_reflTransGen
      (hirr.forall_reflTransGen_ne_and_pos (fun a b _ ↦ hnn.apply a b) i j) hij

/-- For an entrywise nonnegative matrix with strictly positive diagonal on a nonempty finite index
type, `Matrix.IsIrreducible` and `Matrix.IsBlockIrreducible` coincide. -/
theorem isIrreducible_iff_isBlockIrreducible_of_diag_pos [Nonempty ι] {N : Matrix ι ι R}
    (hnn : N.IsEntrywiseNonneg) (hdiag : ∀ i, 0 < N i i) :
    N.IsIrreducible ↔ N.IsBlockIrreducible :=
  ⟨IsIrreducible.isBlockIrreducible, isIrreducible_of_isBlockIrreducible_of_diag_pos hnn hdiag⟩

/-- On any nontrivial finite index type, `Matrix.IsIrreducible` and `Matrix.IsBlockIrreducible`
coincide for entrywise nonnegative matrices. -/
theorem isIrreducible_iff_isBlockIrreducible [Nontrivial ι] {N : Matrix ι ι R}
    (hnn : N.IsEntrywiseNonneg) : N.IsIrreducible ↔ N.IsBlockIrreducible := by
  refine ⟨IsIrreducible.isBlockIrreducible, fun hirr ↦ ?_⟩
  let _ : Quiver ι := N.toQuiver
  refine ⟨fun i j ↦ hnn.apply i j, fun i j ↦ ?_⟩
  have hrtg := hirr.forall_reflTransGen_ne_and_pos (fun a b _ ↦ hnn.apply a b)
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    obtain ⟨p₁, hp₁⟩ := exists_pos_path_of_reflTransGen (hrtg i k) hki.symm
    obtain ⟨p₂, _⟩ := exists_pos_path_of_reflTransGen (hrtg k i) hki
    exact ⟨@Quiver.Path.comp ι N.toQuiver i k i p₁ p₂, by rw [Quiver.Path.length_comp]; omega⟩
  · exact exists_pos_path_of_reflTransGen (hrtg i j) hij

/-- Shifting a block-irreducible Z-matrix `M` to `α • 1 - M` with `α` strictly above every
diagonal entry produces an irreducible nonnegative matrix (`Matrix.IsIrreducible`). -/
theorem IsBlockIrreducible.isIrreducible_smul_one_sub [DecidableEq ι] [IsStrictOrderedRing R]
    {M : Matrix ι ι R} (hZ : M.IsZMatrix) (hirr : M.IsBlockIrreducible) {α : R}
    (hα : ∀ i, M i i < α) : (α • (1 : Matrix ι ι R) - M).IsIrreducible := by
  have hnn : (α • (1 : Matrix ι ι R) - M).IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_iff]; intro i j
    change 0 ≤ α * (1 : Matrix ι ι R) i j - M i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hα i)).le
    · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij
  have hdiag : ∀ i, 0 < (α • (1 : Matrix ι ι R) - M) i i := fun i ↦ by
    change 0 < α * (1 : Matrix ι ι R) i i - M i i
    rw [Matrix.one_apply_eq, mul_one]; exact sub_pos.mpr (hα i)
  have hbirr : (α • (1 : Matrix ι ι R) - M).IsBlockIrreducible := by
    have heq : α • (1 : Matrix ι ι R) - M = (-M) + diagonal (fun _ ↦ α) := by
      ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_neg_add]
    rw [heq, isBlockIrreducible_add_diagonal_iff, isBlockIrreducible_neg_iff]
    exact hirr
  exact isIrreducible_of_isBlockIrreducible_of_diag_pos hnn hdiag hbirr

end BridgeIrreducible

end BlockReducible

/-! ### 2. Diagonal determinant expansion -/

section DetAddDiagonal

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private def complSumUnitEquiv (i₀ : ι) : ↥({i₀}ᶜ : Finset ι) ⊕ Unit ≃ ι where
  toFun
    | Sum.inl x => x.1
    | Sum.inr () => i₀
  invFun x := if hx : x = i₀ then Sum.inr () else Sum.inl ⟨x, by simp [hx]⟩
  left_inv
    | Sum.inl x => by simp [Finset.notMem_singleton.mp (Finset.mem_compl.mp x.2)]
    | Sum.inr () => by simp
  right_inv x := by by_cases hx : x = i₀ <;> simp [hx]

private lemma det_updateCol_single_eq_principalMinor_compl (A : Matrix ι ι R) (i₀ : ι) :
    (A.updateCol i₀ (Pi.single i₀ 1)).det = A.principalMinor {i₀}ᶜ := by
  let e : ↥({i₀}ᶜ : Finset ι) ⊕ Unit ≃ ι := complSumUnitEquiv i₀
  rw [← det_submatrix_equiv_self e]
  have hblocks :
      (A.updateCol i₀ (Pi.single i₀ 1)).submatrix e e =
        fromBlocks (A.submatrix (Subtype.val : ↥({i₀}ᶜ : Finset ι) → ι) Subtype.val) 0
          (of fun (_ : Unit) (c : ({i₀}ᶜ : Finset ι)) ↦ A i₀ c.1) 1 := by
    ext (r | ⟨⟩) (c | ⟨⟩)
    · exact updateCol_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp c.2))
    · change (A.updateCol i₀ (Pi.single i₀ 1)) r.1 i₀ = 0
      rw [updateCol_self, Pi.single_eq_of_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2))]
    · exact updateCol_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp c.2))
    · change (A.updateCol i₀ (Pi.single i₀ 1)) i₀ i₀ = 1
      rw [updateCol_self, Pi.single_eq_same]
  rw [hblocks, det_fromBlocks_zero₁₂, det_one, mul_one, ← principalMinor_def]

/-- Rank-one diagonal perturbation formula: adding `c` to the `(i, i)` entry changes `det A` by
`c * A.principalMinor {i}ᶜ`. -/
theorem det_add_diagonal_piSingle (A : Matrix ι ι R) (i : ι) (c : R) :
    (A + diagonal (Pi.single i c)).det = A.det + c * A.principalMinor {i}ᶜ := by
  have hcol : A + diagonal (Pi.single i c) =
      A.updateCol i ((fun r ↦ A r i) + c • Pi.single i 1) := by
    ext r j
    by_cases hj : j = i
    · subst hj; by_cases hr : r = j <;> simp [hr]
    · simp only [updateCol_ne hj]; by_cases hrj : r = j <;> simp [hrj, hj]
  rw [hcol, det_updateCol_add, updateCol_eq_self, det_updateCol_smul,
    det_updateCol_single_eq_principalMinor_compl]

private lemma det_add_diagonal_indicator_aux :
    ∀ (k : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ R) (d : κ → R)
      (t : Finset κ), t.card = k →
      (A + diagonal (fun i ↦ if i ∈ t then d i else 0)).det =
        ∑ s ∈ t.powerset, (∏ i ∈ s, d i) * A.principalMinor sᶜ
  | 0, κ, _, _, A, d, t, ht => by
    obtain rfl : t = ∅ := Finset.card_eq_zero.mp ht
    have hd0 : diagonal (fun i : κ ↦ if i ∈ (∅ : Finset κ) then d i else 0) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd0, add_zero]; simp
  | k + 1, κ, _, _, A, d, t, ht => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    let t' : Finset κ := t.erase a
    have hat' : a ∉ t' := Finset.notMem_erase a t
    have hcard' : t'.card = k := by rw [Finset.card_erase_of_mem ha, ht]; omega
    let f' : κ → R := fun i ↦ if i ∈ t' then d i else 0
    have hsplit : A + diagonal (fun i ↦ if i ∈ t then d i else 0) =
        (A + diagonal f') + diagonal (Pi.single a (d a)) := by
      ext r c; by_cases hrc : r = c
      · subst hrc; by_cases hra : r = a <;> simp [f', t', ha, hra]
      · simp [hrc]
    rw [hsplit, det_add_diagonal_piSingle]
    have h1 := det_add_diagonal_indicator_aux k A d t' hcard'
    let u : Finset κ := {a}ᶜ
    let emb : u ↪ κ := ⟨Subtype.val, Subtype.val_injective⟩
    let Au : Matrix u u R := A.submatrix emb emb
    let du : u → R := fun x ↦ d x.1
    let tu : Finset u := Finset.univ.filter fun x : u ↦ x.1 ∈ t'
    have hne_a (x : u) : (x : κ) ≠ a := Finset.notMem_singleton.mp (Finset.mem_compl.mp x.2)
    have htu_map : tu.map emb = t' := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk, tu]
      exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hxt' ↦
        ⟨⟨x, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun h ↦ hat' (h ▸ hxt'))⟩,
          hxt', rfl⟩⟩
    have hsub_eq : (A + diagonal f').submatrix (Subtype.val : u → κ) Subtype.val =
        Au + diagonal (fun x : u ↦ if x ∈ tu then du x else 0) := by
      ext r c; by_cases hrc : r = c
      · subst hrc; simp [Au, du, tu, f', emb]
      · simp [Au, emb, hrc, show (r : κ) ≠ c from fun h ↦ hrc (Subtype.ext h)]
    have h2 : (A + diagonal f').principalMinor {a}ᶜ =
        ∑ s' ∈ tu.powerset, (∏ x ∈ s', du x) * Au.principalMinor s'ᶜ := by
      rw [principalMinor_def, hsub_eq]
      exact det_add_diagonal_indicator_aux k Au du tu
        (by rw [← Finset.card_map emb, htu_map, hcard'])
    have ha_not_map (s' : Finset u) : a ∉ s'.map emb := by
      simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
      exact fun x _ hx ↦ hne_a x hx
    have hsum_ins : d a * (∑ s' ∈ tu.powerset, (∏ x ∈ s', du x) * Au.principalMinor s'ᶜ) =
        ∑ s ∈ t'.powerset.image (insert a), (∏ i ∈ s, d i) * A.principalMinor sᶜ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s' _ ↦ insert a (s'.map emb))
        (fun s' hs' ↦ Finset.mem_image.mpr ⟨s'.map emb, by
          rw [Finset.mem_powerset, ← htu_map]
          exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hs'), rfl⟩)
        (fun s₁ _ s₂ _ h ↦ (Finset.map_inj (f := emb)).mp (by
          simpa [Finset.erase_insert (ha_not_map s₁), Finset.erase_insert (ha_not_map s₂)] using
            congrArg (fun w : Finset κ ↦ w.erase a) h))
        (fun s hs ↦ by
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          have hwt' : w ⊆ t' := Finset.mem_powerset.mp hw
          let s' : Finset u := Finset.univ.filter fun x : u ↦ x.1 ∈ w
          refine ⟨s', Finset.mem_powerset.mpr fun x hx ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwt' (Finset.mem_filter.mp hx).2⟩, ?_⟩
          congr 1; ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
            Function.Embedding.coeFn_mk, s']
          exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hxw ↦
            ⟨⟨x, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun h ↦ hat' (h ▸ hwt' hxw))⟩,
              hxw, rfl⟩⟩)
        (fun s' _ ↦ by
          have hprod : d a * ∏ x ∈ s', du x = ∏ i ∈ insert a (s'.map emb), d i := by
            rw [Finset.prod_insert (ha_not_map s'), Finset.prod_map]; rfl
          have hminor : Au.principalMinor s'ᶜ = A.principalMinor (insert a (s'.map emb))ᶜ := by
            rw [principalMinor_submatrix]; congr 1; ext x
            simp only [Finset.mem_map, Finset.mem_compl, emb, Function.Embedding.coeFn_mk,
              Finset.mem_insert, not_or]
            refine ⟨fun ⟨y, hys', hy⟩ ↦ hy ▸ ⟨hne_a y, fun ⟨z, hzs', hzy⟩ ↦
              hys' ((Subtype.ext hzy : z = y) ▸ hzs')⟩, fun ⟨hxa, hnot⟩ ↦ ?_⟩
            let y : u := ⟨x, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hxa)⟩
            exact ⟨y, fun hys' ↦ hnot ⟨y, hys', rfl⟩, rfl⟩
          rw [← mul_assoc, hprod, hminor])
    have hdisj : Disjoint t'.powerset (t'.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        rcases Finset.mem_image.mp hw2 with ⟨v, _, rfl⟩
        exact hat' (Finset.mem_powerset.mp hw1 (Finset.mem_insert_self a v))
    rw [h1, h2, hsum_ins, ← Finset.sum_union hdisj, ← Finset.powerset_insert,
      Finset.insert_erase ha]

/-- **Diagonal determinant expansion**: for any square matrix `A` and diagonal vector `d` over a
commutative ring, `det (A + diagonal d)` equals `∑ s : Finset ι, (∏ i ∈ s, d i) * A.principalMinor
sᶜ`. -/
theorem det_add_diagonal (A : Matrix ι ι R) (d : ι → R) :
    (A + diagonal d).det = ∑ s : Finset ι, (∏ i ∈ s, d i) * A.principalMinor sᶜ := by
  have h := det_add_diagonal_indicator_aux (Finset.univ : Finset ι).card A d Finset.univ rfl
  have hd : (fun i : ι ↦ if i ∈ (Finset.univ : Finset ι) then d i else 0) = d := by
    funext i; simp
  simpa [hd] using h

end DetAddDiagonal

/-! ### 3. M-matrix hierarchy -/

section MMatrixDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is an **M-matrix** if `A = α • 1 - N` for some
nonnegative scalar `α ≥ 0` and entrywise nonnegative matrix `N` with `perronRoot N ≤ α`. -/
def IsMMatrix (A : Matrix ι ι ℝ) : Prop :=
  ∃ (α : ℝ) (N : Matrix ι ι ℝ),
    0 ≤ α ∧ N.IsEntrywiseNonneg ∧ perronRoot N ≤ α ∧ A = α • 1 - N

/-- Definitional expansion of `Matrix.IsMMatrix`. -/
theorem isMMatrix_def (A : Matrix ι ι ℝ) :
    A.IsMMatrix ↔
      ∃ (α : ℝ) (N : Matrix ι ι ℝ),
        0 ≤ α ∧ N.IsEntrywiseNonneg ∧ perronRoot N ≤ α ∧ A = α • 1 - N := Iff.rfl

/-- `A.IsMMatrix` holds iff `A = α • 1 - N` with `0 ≤ α`, `N ≥ 0`, and `perronRoot N ≤ α`. -/
@[simp, grind =]
theorem isMMatrix_iff {A : Matrix ι ι ℝ} :
    A.IsMMatrix ↔
      ∃ (α : ℝ) (N : Matrix ι ι ℝ),
        0 ≤ α ∧ N.IsEntrywiseNonneg ∧ perronRoot N ≤ α ∧ A = α • 1 - N := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` is a **nonsingular M-matrix** if `A = α • 1 - N` for
some `α ≥ 0` and entrywise nonnegative matrix `N` with `perronRoot N < α`. -/
def IsNonsingularMMatrix (A : Matrix ι ι ℝ) : Prop :=
  ∃ (α : ℝ) (N : Matrix ι ι ℝ),
    0 ≤ α ∧ N.IsEntrywiseNonneg ∧ perronRoot N < α ∧ A = α • 1 - N

/-- Definitional expansion of `Matrix.IsNonsingularMMatrix`. -/
theorem isNonsingularMMatrix_def (A : Matrix ι ι ℝ) :
    A.IsNonsingularMMatrix ↔
      ∃ (α : ℝ) (N : Matrix ι ι ℝ),
        0 ≤ α ∧ N.IsEntrywiseNonneg ∧ perronRoot N < α ∧ A = α • 1 - N := Iff.rfl

/-- `A.IsNonsingularMMatrix` holds iff `A = α • 1 - N` with `0 ≤ α`, `N ≥ 0`, and
`perronRoot N < α`. -/
@[simp, grind =]
theorem isNonsingularMMatrix_iff {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔
      ∃ (α : ℝ) (N : Matrix ι ι ℝ),
        0 ≤ α ∧ N.IsEntrywiseNonneg ∧ perronRoot N < α ∧ A = α • 1 - N := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` is a **singular M-matrix** if it is an M-matrix with
zero determinant. -/
def IsSingularMMatrix (A : Matrix ι ι ℝ) : Prop :=
  A.IsMMatrix ∧ A.det = 0

/-- Definitional expansion of `Matrix.IsSingularMMatrix`. -/
theorem isSingularMMatrix_def (A : Matrix ι ι ℝ) :
    A.IsSingularMMatrix ↔ A.IsMMatrix ∧ A.det = 0 := Iff.rfl

/-- `A.IsSingularMMatrix` holds iff `A` is an M-matrix with `A.det = 0`. -/
@[simp, grind =]
theorem isSingularMMatrix_iff {A : Matrix ι ι ℝ} :
    A.IsSingularMMatrix ↔ A.IsMMatrix ∧ A.det = 0 := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` is an **almost non-singular M-matrix** if it is a
Z-matrix with nonnegative determinant and strictly positive proper nonempty principal minors. -/
def IsAlmostNonsingularMMatrix (A : Matrix ι ι ℝ) : Prop :=
  A.IsZMatrix ∧ 0 ≤ A.det ∧
    ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s

/-- Definitional expansion of `Matrix.IsAlmostNonsingularMMatrix`. -/
theorem isAlmostNonsingularMMatrix_def (A : Matrix ι ι ℝ) :
    A.IsAlmostNonsingularMMatrix ↔
      A.IsZMatrix ∧ 0 ≤ A.det ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s := Iff.rfl

/-- `A.IsAlmostNonsingularMMatrix` holds iff `A` is a Z-matrix with `0 ≤ A.det` and strictly
positive proper nonempty principal minors. -/
@[simp, grind =]
theorem isAlmostNonsingularMMatrix_iff {A : Matrix ι ι ℝ} :
    A.IsAlmostNonsingularMMatrix ↔
      A.IsZMatrix ∧ 0 ≤ A.det ∧
        ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s := Iff.rfl

/-- Every M-matrix is a Z-matrix. -/
theorem IsMMatrix.isZMatrix {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) : A.IsZMatrix := by
  obtain ⟨α, N, _, hN, _, rfl⟩ := hA
  rw [isZMatrix_iff]; intro i j hij
  change α * (1 : Matrix ι ι ℝ) i j - N i j ≤ 0
  rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonpos]
  exact hN.apply i j

/-- Every nonsingular M-matrix is an M-matrix. -/
theorem IsNonsingularMMatrix.isMMatrix {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    A.IsMMatrix :=
  let ⟨α, N, hα, hN, hρ, hEq⟩ := hA; ⟨α, N, hα, hN, hρ.le, hEq⟩

/-- Every nonsingular M-matrix is a Z-matrix. -/
theorem IsNonsingularMMatrix.isZMatrix {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    A.IsZMatrix := hA.isMMatrix.isZMatrix

/-- Every singular M-matrix is an M-matrix. -/
theorem IsSingularMMatrix.isMMatrix {A : Matrix ι ι ℝ} (hA : A.IsSingularMMatrix) : A.IsMMatrix :=
  hA.1

/-- Every singular M-matrix has determinant zero. -/
theorem IsSingularMMatrix.det_eq_zero {A : Matrix ι ι ℝ} (hA : A.IsSingularMMatrix) :
    A.det = 0 := hA.2

/-- Every singular M-matrix is a Z-matrix. -/
theorem IsSingularMMatrix.isZMatrix {A : Matrix ι ι ℝ} (hA : A.IsSingularMMatrix) : A.IsZMatrix :=
  hA.1.isZMatrix

/-- Every almost non-singular M-matrix is a Z-matrix. -/
theorem IsAlmostNonsingularMMatrix.isZMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostNonsingularMMatrix) : A.IsZMatrix := hA.1

/-- Every almost non-singular M-matrix has nonnegative determinant. -/
theorem IsAlmostNonsingularMMatrix.det_nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostNonsingularMMatrix) : 0 ≤ A.det := hA.2.1

/-- Every proper nonempty principal minor of an almost non-singular M-matrix is positive. -/
theorem IsAlmostNonsingularMMatrix.principalMinor_pos {A : Matrix ι ι ℝ}
    (hA : A.IsAlmostNonsingularMMatrix) {s : Finset ι} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : 0 < A.principalMinor s := hA.2.2 s hs hs_ne

end MMatrixDefs

/-! ### 4. Nonsingular M-matrices as Z-matrices that are P-matrices -/

section NonsingularMMatrix

private lemma perronRoot_zero_of_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ] :
    perronRoot (0 : Matrix κ κ ℝ) = 0 := by
  rw [perronRoot_def]
  have hspec : spectrum ℂ ((0 : Matrix κ κ ℝ).map Complex.ofReal) = ∅ := by
    ext μ; simp [Subsingleton.elim _ (1 : Matrix κ κ ℂ)]
  rw [spectralRadius_eq_of_unital, hspec]; simp

private lemma exists_shift_nonneg_of_isZMatrix {κ : Type*} [Finite κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (∀ i, A i i < α) ∧ (α • (1 : Matrix κ κ ℝ) - A).IsEntrywiseNonneg := by
  let _ := Fintype.ofFinite κ
  let α : ℝ := 1 + ∑ i : κ, max (A i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : κ, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : κ, A i i < α := fun i ↦ by
    have hle : A i i ≤ ∑ j : κ, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  refine ⟨α, hα_pos, hα_gt, ?_⟩
  rw [isEntrywiseNonneg_iff]; intro i j
  change 0 ≤ α * (1 : Matrix κ κ ℝ) i j - A i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, mul_one]; exact (sub_pos.mpr (hα_gt i)).le
  · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij

private lemma norm_le_perronRoot_of_mulVec_eq_smul {κ : Type*} [Fintype κ]
    {N : Matrix κ κ ℝ} {r : ℝ} {v : κ → ℝ} (hv : v ≠ 0) (hNv : N *ᵥ v = r • v) :
    |r| ≤ perronRoot N := by
  classical
  have hz : (fun i ↦ (v i : ℂ)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact fun h0 ↦ hi (by simpa using congrFun h0 i)
  have hNz : N.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) = (r : ℂ) • (fun i ↦ (v i : ℂ)) := by
    ext i; simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hNv i)
  have hmem : (r : ℂ) ∈ spectrum ℂ (N.map Complex.ofReal) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hz, hNz⟩
  have hle : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (N.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le (r : ℂ) hmem le_rfl
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot N, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg N)).mp hle

private lemma det_smul_one_sub_pos_of_perronRoot_lt {κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : Matrix κ κ ℝ} {α : ℝ} (hρ : perronRoot N < α) :
    0 < (α • (1 : Matrix κ κ ℝ) - N).det := by
  have hα : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
  let M : ℝ → Matrix κ κ ℝ := fun t ↦ α • (1 : Matrix κ κ ℝ) - t • N
  have hcont : Continuous fun t : ℝ ↦ (M t).det :=
    (continuous_matrix fun _ _ ↦
      continuous_const.sub (continuous_id.mul continuous_const)).matrix_det
  have h0 : 0 < (M 0).det := by
    simp only [M, zero_smul, sub_zero, det_smul, det_one, mul_one]; exact pow_pos hα _
  by_contra hle; push Not at hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    ⟨by simpa [M] using hle, h0.le⟩
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · exact h0.ne' ht0
  · obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr ht0
    have hNv : N *ᵥ v = (α / t) • v := by
      have h1 : α • v - t • (N *ᵥ v) = 0 := by
        simpa [M, sub_mulVec, smul_mulVec, one_mulVec] using hMv
      calc N *ᵥ v = t⁻¹ • (t • (N *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
        _ = t⁻¹ • (α • v) := by rw [(sub_eq_zero.mp h1).symm]
        _ = (α / t) • v := by rw [smul_smul, div_eq_inv_mul]
    have hbound := norm_le_perronRoot_of_mulVec_eq_smul hv hNv
    rw [abs_of_pos (div_pos hα htpos)] at hbound
    have hle_div : α ≤ α / t := (le_div_iff₀ htpos).mpr (mul_le_of_le_one_right hα.le ht.2)
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **P-matrix characterization of nonsingular M-matrices**: a real square matrix is a nonsingular
M-matrix if and only if it is both a Z-matrix and a P-matrix. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ A.IsPMatrix := by
  constructor
  · intro hA
    refine ⟨hA.isZMatrix, ?_⟩
    obtain ⟨α, N, _, hN, hρ, rfl⟩ := hA
    rw [isPMatrix_iff]; intro s _
    rw [principalMinor_def]
    let Ns : Matrix s s ℝ := submatrixClass N (s : Set ι)
    have hsub : (α • (1 : Matrix ι ι ℝ) - N).submatrix (Subtype.val : s → ι) Subtype.val =
        α • (1 : Matrix s s ℝ) - Ns := by
      ext r c; by_cases hrc : r = c
      · subst hrc; simp [Ns]
      · simp [Ns, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
    rw [hsub]
    exact det_smul_one_sub_pos_of_perronRoot_lt
      ((perronRoot_submatrixClass_le (fun i j ↦ hN.apply i j) (s : Set ι)).trans_lt hρ)
  · rintro ⟨hZ, hP⟩
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · exact ⟨1, 0, zero_le_one, isEntrywiseNonneg_zero,
        by rw [perronRoot_zero_of_isEmpty]; exact zero_lt_one, Subsingleton.elim _ _⟩
    · obtain ⟨α, hα_pos, _, hN⟩ := exists_shift_nonneg_of_isZMatrix hZ
      let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
      obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
        exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
      have hρeq : perronRoot N = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos hvne
      have hAv : A *ᵥ v = (α - r) • v := by
        have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
        rw [hAN, sub_mulVec, smul_mulVec, one_mulVec, hNv, sub_smul]
      rw [hAv, Pi.smul_apply, smul_eq_mul] at hi
      have hsub_pos : 0 < α - r :=
        pos_of_mul_pos_left (show 0 < (α - r) * (v i * v i) by linarith) (mul_self_nonneg (v i))
      exact ⟨α, N, hα_pos.le, hN, by linarith, by simp [N]⟩

/-- Every nonsingular M-matrix is a P-matrix. -/
theorem IsNonsingularMMatrix.isPMatrix {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    A.IsPMatrix := (isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mp hA).2

/-- Every nonsingular M-matrix has strictly positive determinant. -/
theorem IsNonsingularMMatrix.det_pos {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    0 < A.det := hA.isPMatrix.det_pos

/-- Every nonsingular M-matrix has nonzero determinant. -/
theorem IsNonsingularMMatrix.det_ne_zero {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    A.det ≠ 0 := hA.det_pos.ne'

/-- Every nonsingular M-matrix is invertible as a matrix unit. -/
theorem IsNonsingularMMatrix.isUnit {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    IsUnit A := hA.isPMatrix.isUnit

/-- Adding any nonnegative diagonal matrix to a nonsingular M-matrix preserves nonsingular
M-matrices. -/
theorem IsNonsingularMMatrix.add_diagonal {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    {d : ι → ℝ} (hd : 0 ≤ d) : (A + diagonal d).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hA.isZMatrix.add (isZMatrix_diagonal d), hA.isPMatrix.add_diagonal hd⟩

/-- Every nonsingular M-matrix is an almost non-singular M-matrix. -/
theorem IsNonsingularMMatrix.isAlmostNonsingularMMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : A.IsAlmostNonsingularMMatrix :=
  ⟨hA.isZMatrix, hA.det_pos.le, fun _ hs _ ↦ hA.isPMatrix.principalMinor_pos hs⟩

/-- A real square matrix is an M-matrix iff it is a Z-matrix such that `A + ε • 1` is a
nonsingular M-matrix for every `ε > 0`. -/
theorem isMMatrix_iff_isZMatrix_and_forall_add_smul_one {A : Matrix ι ι ℝ} :
    A.IsMMatrix ↔ A.IsZMatrix ∧ ∀ ε : ℝ, 0 < ε → (A + ε • 1).IsNonsingularMMatrix := by
  constructor
  · intro hA
    refine ⟨hA.isZMatrix, fun ε hε ↦ ?_⟩
    obtain ⟨α, N, hα, hN, hρ, rfl⟩ := hA
    exact ⟨α + ε, N, by linarith, hN, by linarith, by rw [add_smul]; abel⟩
  · rintro ⟨hZ, hshift⟩
    rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
    · exact ⟨0, 0, le_rfl, isEntrywiseNonneg_zero,
        by rw [perronRoot_zero_of_isEmpty], Subsingleton.elim _ _⟩
    · obtain ⟨α, hα_pos, _, hN⟩ := exists_shift_nonneg_of_isZMatrix hZ
      let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
      obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
        exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
      have hρeq : perronRoot N = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
      have hrle : r ≤ α := by
        by_contra hgt; push Not at hgt
        obtain ⟨i, hi⟩ := (hshift ((r - α) / 2) (by linarith)).isPMatrix.exists_mul_mulVec_pos hvne
        have hAv : (A + ((r - α) / 2) • (1 : Matrix ι ι ℝ)) *ᵥ v =
            (α + (r - α) / 2 - r) • v := by
          have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
          rw [hAN, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hNv]
          ext j; simp; ring
        rw [hAv, Pi.smul_apply, smul_eq_mul] at hi
        have hle0 : (α + (r - α) / 2 - r) * (v i * v i) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_self_nonneg (v i))
        linarith
      exact ⟨α, N, hα_pos.le, hN, hρeq ▸ hrle, by simp [N]⟩

/-- Every principal minor of an M-matrix is nonnegative. -/
theorem IsMMatrix.principalMinor_nonneg {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) (s : Finset ι) :
    0 ≤ A.principalMinor s := by
  have hshift := (isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hA).2
  have hcont : Continuous fun t : ℝ ↦ (A + t • (1 : Matrix ι ι ℝ)).principalMinor s := by
    simp_rw [principalMinor_def]
    exact (continuous_matrix fun _ _ ↦
      continuous_const.add (continuous_id.mul continuous_const)).matrix_det
  have hlim : Tendsto (fun t : ℝ ↦ (A + t • (1 : Matrix ι ι ℝ)).principalMinor s)
      (𝓝[>] (0 : ℝ)) (𝓝 (A.principalMinor s)) := by
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact ((hshift t ht).isPMatrix.principalMinor_pos hs).le

/-- Every M-matrix has nonnegative determinant. -/
theorem IsMMatrix.det_nonneg {A : Matrix ι ι ℝ} (hA : A.IsMMatrix) : 0 ≤ A.det := by
  simpa using hA.principalMinor_nonneg Finset.univ

end NonsingularMMatrix

/-! ### 5. Diagonal perturbation characterization of almost non-singular M-matrices -/

section AlmostNonsingularTFAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding any nonzero nonnegative diagonal matrix to an almost non-singular M-matrix yields a
nonsingular M-matrix. -/
theorem IsAlmostNonsingularMMatrix.add_diagonal_isNonsingularMMatrix {M : Matrix ι ι ℝ}
    (hM : M.IsAlmostNonsingularMMatrix) {d : ι → ℝ} (hd0 : 0 ≤ d) (hdne : d ≠ 0) :
    (M + diagonal d).IsNonsingularMMatrix := by
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨hM.isZMatrix.add (isZMatrix_diagonal d), ?_⟩
  rw [isPMatrix_iff]; intro s hs
  by_cases hs_univ : s = Finset.univ
  · subst hs_univ
    rw [principalMinor_univ, det_add_diagonal]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hdne
    have hdi₀ : 0 < d i₀ := lt_of_le_of_ne (hd0 i₀) hi₀.symm
    have hterm_nonneg : ∀ t : Finset ι, 0 ≤ (∏ i ∈ t, d i) * M.principalMinor tᶜ := fun t ↦ by
      have hprod : 0 ≤ ∏ i ∈ t, d i := Finset.prod_nonneg fun i _ ↦ hd0 i
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hM.det_nonneg
      · by_cases htu : t = Finset.univ
        · subst htu; simpa using hprod
        · obtain ⟨hcne, hcnu⟩ := compl_nonempty_and_ne_univ ht htu
          exact mul_nonneg hprod (hM.principalMinor_pos hcne hcnu).le
    have hterm_pos : 0 < (∏ i ∈ ({i₀} : Finset ι), d i) * M.principalMinor ({i₀}ᶜ) := by
      rw [Finset.prod_singleton]
      by_cases hcu : ({i₀} : Finset ι) = Finset.univ
      · rw [hcu, Finset.compl_univ, principalMinor_empty, mul_one]; exact hdi₀
      · obtain ⟨hcne, hcnu⟩ := compl_nonempty_and_ne_univ (Finset.singleton_nonempty i₀) hcu
        exact mul_pos hdi₀ (hM.principalMinor_pos hcne hcnu)
    exact Finset.sum_pos' (fun t _ ↦ hterm_nonneg t) ⟨{i₀}, Finset.mem_univ _, hterm_pos⟩
  · let emb : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    let Ms : Matrix s s ℝ := M.submatrix emb emb
    have hMsP : Ms.IsPMatrix := by
      rw [isPMatrix_iff]; intro u hu
      rw [principalMinor_submatrix]
      have hsub : u.map emb ⊆ s := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
      have hnu : u.map emb ≠ Finset.univ := fun huniv ↦
        hs_univ (Finset.eq_univ_of_forall fun x ↦ hsub (huniv ▸ Finset.mem_univ x))
      exact hM.principalMinor_pos hu.map hnu
    have hsub_eq : (M + diagonal d).submatrix (Subtype.val : s → ι) Subtype.val =
        Ms + diagonal (fun j : s ↦ d j.1) := by
      ext r c; by_cases hrc : r = c
      · subst hrc; simp [Ms, emb]
      · simp [Ms, emb, hrc, show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
    rw [principalMinor_def, hsub_eq]
    exact (hMsP.add_diagonal fun j ↦ hd0 j.1).det_pos

/-- Every almost non-singular M-matrix is an M-matrix. -/
theorem IsAlmostNonsingularMMatrix.isMMatrix {M : Matrix ι ι ℝ}
    (hM : M.IsAlmostNonsingularMMatrix) : M.IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hM.isZMatrix, fun ε hε ↦ ?_⟩
  have hdiag : M + ε • (1 : Matrix ι ι ℝ) = M + diagonal (fun _ ↦ ε) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hM.isZMatrix.add (isZMatrix_diagonal _), fun s ⟨x, _⟩ ↦ isEmptyElim x⟩
  · exact hM.add_diagonal_isNonsingularMMatrix (fun _ ↦ hε.le)
      (Function.ne_iff.mpr ⟨i₀, hε.ne'⟩)

/-- Adding any nonzero nonnegative diagonal matrix to an almost non-singular M-matrix yields a
strictly positive determinant. -/
theorem IsAlmostNonsingularMMatrix.det_add_diagonal_pos {M : Matrix ι ι ℝ}
    (hM : M.IsAlmostNonsingularMMatrix) {d : ι → ℝ} (hd0 : 0 ≤ d) (hdne : d ≠ 0) :
    0 < (M + diagonal d).det := (hM.add_diagonal_isNonsingularMMatrix hd0 hdne).det_pos

/-- Adding any nonzero nonnegative diagonal matrix to an almost non-singular M-matrix yields a
nonzero determinant. -/
theorem IsAlmostNonsingularMMatrix.det_add_diagonal_ne_zero {M : Matrix ι ι ℝ}
    (hM : M.IsAlmostNonsingularMMatrix) {d : ι → ℝ} (hd0 : 0 ≤ d) (hdne : d ≠ 0) :
    (M + diagonal d).det ≠ 0 := (hM.det_add_diagonal_pos hd0 hdne).ne'

/-- Incomparability corollary: if `M` is an almost non-singular M-matrix and `d ≥ 0` satisfies
`(M + diagonal d).det = 0`, then `d = 0`. -/
theorem IsAlmostNonsingularMMatrix.eq_zero_of_det_add_diagonal_eq_zero {M : Matrix ι ι ℝ}
    (hM : M.IsAlmostNonsingularMMatrix) {d : ι → ℝ} (hd0 : 0 ≤ d)
    (hdet : (M + diagonal d).det = 0) : d = 0 := by
  by_contra hdne; exact hM.det_add_diagonal_ne_zero hd0 hdne hdet

/-- Strict determinant monotonicity on nonzero nonnegative diagonal perturbations of an almost
non-singular M-matrix. -/
theorem IsAlmostNonsingularMMatrix.det_add_diagonal_lt_det_add_diagonal {M : Matrix ι ι ℝ}
    (hM : M.IsAlmostNonsingularMMatrix) {d d' : ι → ℝ} (hd'0 : 0 ≤ d') (hd'ne : d' ≠ 0)
    (hle : d' ≤ d) (hne : d' ≠ d) : (M + diagonal d').det < (M + diagonal d).det := by
  let A : Matrix ι ι ℝ := M + diagonal d'
  have hAP : A.IsPMatrix := (hM.add_diagonal_isNonsingularMMatrix hd'0 hd'ne).isPMatrix
  let e : ι → ℝ := d - d'
  have he0 : 0 ≤ e := fun i ↦ sub_nonneg.mpr (hle i)
  have hene : e ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsplit : M + diagonal d = A + diagonal e := by
    ext i j; by_cases hij : i = j <;> simp [A, e, hij]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hene
  have hei₀ : 0 < e i₀ := lt_of_le_of_ne (he0 i₀) hi₀.symm
  have hterm_nonneg : ∀ t ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
      0 ≤ (∏ i ∈ t, e i) * A.principalMinor tᶜ := fun t _ ↦ by
    have hprod : 0 ≤ ∏ i ∈ t, e i := Finset.prod_nonneg fun i _ ↦ he0 i
    rcases tᶜ.eq_empty_or_nonempty with htc | htc
    · rw [htc, principalMinor_empty, mul_one]; exact hprod
    · exact mul_nonneg hprod (hAP.principalMinor_pos htc).le
  have hterm_pos : 0 < (∏ i ∈ ({i₀} : Finset ι), e i) * A.principalMinor ({i₀}ᶜ) := by
    rw [Finset.prod_singleton]
    rcases ({i₀}ᶜ : Finset ι).eq_empty_or_nonempty with htc | htc
    · rw [htc, principalMinor_empty, mul_one]; exact hei₀
    · exact mul_pos hei₀ (hAP.principalMinor_pos htc)
  have hsum_pos : 0 < ∑ t ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
      (∏ i ∈ t, e i) * A.principalMinor tᶜ :=
    Finset.sum_pos' hterm_nonneg
      ⟨{i₀}, Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i₀, Finset.mem_univ _⟩, hterm_pos⟩
  calc (M + diagonal d').det = A.det := rfl
    _ < A.det + ∑ t ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
          (∏ i ∈ t, e i) * A.principalMinor tᶜ := lt_add_of_pos_right A.det hsum_pos
    _ = ∑ t : Finset ι, (∏ i ∈ t, e i) * A.principalMinor tᶜ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]; simp
    _ = (A + diagonal e).det := (det_add_diagonal A e).symm
    _ = (M + diagonal d).det := by rw [← hsplit]

/-- **Diagonal perturbation characterization of almost non-singular M-matrices**: for a real
Z-matrix `M`, the following three conditions are equivalent:
1. `M` is an almost non-singular M-matrix;
2. `M + diagonal d` is a nonsingular M-matrix for every nonzero `d ≥ 0`;
3. `0 ≤ M.det` and `0 < (M + diagonal d').det < (M + diagonal d).det` whenever
   `0 ≤ d'`, `d' ≠ 0`, `d' ≤ d`, and `d' ≠ d`. -/
theorem IsZMatrix.tfae_isAlmostNonsingularMMatrix {M : Matrix ι ι ℝ} (hM : M.IsZMatrix) :
    List.TFAE
      [ M.IsAlmostNonsingularMMatrix,
        ∀ d : ι → ℝ, 0 ≤ d → d ≠ 0 → (M + diagonal d).IsNonsingularMMatrix,
        0 ≤ M.det ∧ ∀ d d' : ι → ℝ, 0 ≤ d' → d' ≠ 0 → d' ≤ d → d' ≠ d →
          0 < (M + diagonal d').det ∧ (M + diagonal d').det < (M + diagonal d).det ] := by
  have h12 : M.IsAlmostNonsingularMMatrix →
      ∀ d : ι → ℝ, 0 ≤ d → d ≠ 0 → (M + diagonal d).IsNonsingularMMatrix :=
    fun h _ hd0 hdne ↦ h.add_diagonal_isNonsingularMMatrix hd0 hdne
  have h21 : (∀ d : ι → ℝ, 0 ≤ d → d ≠ 0 → (M + diagonal d).IsNonsingularMMatrix) →
      M.IsAlmostNonsingularMMatrix := by
    intro h2
    refine ⟨hM, ?_, fun s hs hs_ne ↦ ?_⟩
    · rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
      · simp
      · have hcont : Continuous fun t : ℝ ↦ (M + t • (1 : Matrix ι ι ℝ)).det :=
          (continuous_matrix fun _ _ ↦
            continuous_const.add (continuous_id.mul continuous_const)).matrix_det
        have hlim : Tendsto (fun t : ℝ ↦ (M + t • (1 : Matrix ι ι ℝ)).det)
            (𝓝[>] (0 : ℝ)) (𝓝 M.det) := by
          simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hdiag : M + t • (1 : Matrix ι ι ℝ) = M + diagonal (fun _ ↦ t) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag]
        exact (h2 (fun _ ↦ t) (fun _ ↦ ht.le) (Function.ne_iff.mpr ⟨i₀, ht.ne'⟩)).det_pos.le
    · obtain ⟨i₀, hi₀⟩ := exists_notMem_of_ne_univ hs_ne
      let d : ι → ℝ := Pi.single i₀ 1
      have hd0 : 0 ≤ d := fun j ↦ by by_cases hji : j = i₀ <;> simp [d, hji]
      have hdne : d ≠ 0 := Function.ne_iff.mpr ⟨i₀, by simp [d]⟩
      have hpos : 0 < (M + diagonal d).principalMinor s :=
        (h2 d hd0 hdne).isPMatrix.principalMinor_pos hs
      have hsub : (M + diagonal d).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) =
          M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) := by
        ext r c; by_cases hrc : r = c
        · subst hrc; simp [d, show (r : ι) ≠ i₀ from fun h ↦ hi₀ (h ▸ r.2)]
        · simp [show (r : ι) ≠ c from fun h ↦ hrc (Subtype.ext h)]
      rwa [principalMinor_def, hsub, ← principalMinor_def] at hpos
  have h13 : M.IsAlmostNonsingularMMatrix →
      0 ≤ M.det ∧ ∀ d d' : ι → ℝ, 0 ≤ d' → d' ≠ 0 → d' ≤ d → d' ≠ d →
        0 < (M + diagonal d').det ∧ (M + diagonal d').det < (M + diagonal d).det :=
    fun h ↦ ⟨h.det_nonneg, fun _ _ hd'0 hd'ne hle hne ↦
      ⟨h.det_add_diagonal_pos hd'0 hd'ne,
        h.det_add_diagonal_lt_det_add_diagonal hd'0 hd'ne hle hne⟩⟩
  have h32 : (0 ≤ M.det ∧ ∀ d d' : ι → ℝ, 0 ≤ d' → d' ≠ 0 → d' ≤ d → d' ≠ d →
        0 < (M + diagonal d').det ∧ (M + diagonal d').det < (M + diagonal d).det) →
      ∀ d : ι → ℝ, 0 ≤ d → d ≠ 0 → (M + diagonal d).IsNonsingularMMatrix := by
    rintro ⟨_, hmono⟩ d hd0 hdne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hdne
    have _ : Nonempty ι := ⟨i₀⟩
    have hdi₀ : 0 < d i₀ := lt_of_le_of_ne (hd0 i₀) hi₀.symm
    let A : Matrix ι ι ℝ := M + diagonal d
    have hAZ : A.IsZMatrix := hM.add (isZMatrix_diagonal d)
    have hdet_pos : ∀ t : ℝ, 0 ≤ t → 0 < (A + t • (1 : Matrix ι ι ℝ)).det := by
      intro t ht
      let d₁ : ι → ℝ := fun i ↦ d i + t
      have hd₁0 : 0 ≤ d₁ := fun i ↦ add_nonneg (hd0 i) ht
      have hd₁_pos : 0 < d₁ i₀ := by linarith
      have hd₁ne : d₁ ≠ 0 := Function.ne_iff.mpr ⟨i₀, hd₁_pos.ne'⟩
      have hle : d₁ ≤ (2 : ℝ) • d₁ := fun i ↦ by
        have hi : 0 ≤ d₁ i := hd₁0 i; simp only [Pi.smul_apply, smul_eq_mul]; linarith
      have hne : d₁ ≠ (2 : ℝ) • d₁ := fun heq ↦ by
        have := congrFun heq i₀; simp only [Pi.smul_apply, smul_eq_mul] at this; linarith
      have hEq : A + t • (1 : Matrix ι ι ℝ) = M + diagonal d₁ := by
        ext i j; by_cases hij : i = j <;> simp [A, d₁, hij, add_assoc]
      rw [hEq]; exact (hmono ((2 : ℝ) • d₁) d₁ hd₁0 hd₁ne hle hne).1
    obtain ⟨α, hα_pos, _, hN⟩ := exists_shift_nonneg_of_isZMatrix hAZ
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
    obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
    have hρeq : perronRoot N = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hlt : r < α := by
      by_contra hge; push Not at hge
      let t : ℝ := r - α
      have hker : (A + t • (1 : Matrix ι ι ℝ)) *ᵥ v = 0 := by
        have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
        rw [hAN, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hNv]
        ext j; simp [t]; ring
      exact (hdet_pos t (sub_nonneg.mpr hge)).ne' (exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hker⟩)
    exact ⟨α, N, hα_pos.le, hN, hρeq ▸ hlt, by simp [N, A]⟩
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_finish

/-- A real Z-matrix `M` is an almost non-singular M-matrix iff `M + diagonal d` is a nonsingular
M-matrix for every nonzero `d ≥ 0`. -/
theorem IsZMatrix.isAlmostNonsingularMMatrix_iff_forall_add_diagonal_isNonsingularMMatrix
    {M : Matrix ι ι ℝ} (hM : M.IsZMatrix) :
    M.IsAlmostNonsingularMMatrix ↔
      ∀ d : ι → ℝ, 0 ≤ d → d ≠ 0 → (M + diagonal d).IsNonsingularMMatrix :=
  hM.tfae_isAlmostNonsingularMMatrix.out 1 2

/-- A real Z-matrix `M` is an almost non-singular M-matrix iff `0 ≤ M.det` and
`d ↦ (M + diagonal d).det` is strictly positive and strictly monotone on nonzero `d ≥ 0`. -/
theorem IsZMatrix.isAlmostNonsingularMMatrix_iff_det_nonneg_and_strictMono {M : Matrix ι ι ℝ}
    (hM : M.IsZMatrix) :
    M.IsAlmostNonsingularMMatrix ↔
      0 ≤ M.det ∧ ∀ d d' : ι → ℝ, 0 ≤ d' → d' ≠ 0 → d' ≤ d → d' ≠ d →
        0 < (M + diagonal d').det ∧ (M + diagonal d').det < (M + diagonal d).det :=
  hM.tfae_isAlmostNonsingularMMatrix.out 1 3

end AlmostNonsingularTFAE

/-! ### 6. Positive nullvectors, irreducibility, kernel dimension, and rank -/

section PositiveNullvector

section OrderedFieldKernel

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For a block-irreducible Z-matrix `M` over a linearly ordered field with a strictly positive
nullvector `r`, the kernel of `M.mulVec` is spanned by `r`. -/
theorem IsZMatrix.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible {M : Matrix ι ι K}
    (hM : M.IsZMatrix) (hirr : M.IsBlockIrreducible) {r : ι → K} (hr : ∀ i, 0 < r i)
    (hMr : M *ᵥ r = 0) (x : ι → K) : M *ᵥ x = 0 ↔ ∃ c : K, x = c • r := by
  constructor
  · intro hMx
    have hnonneg : ∀ i j : ι, i ≠ j → 0 ≤ (-M) i j := fun i j hij ↦
      neg_nonneg.mpr (hM.offDiag_nonpos hij)
    have hconn := ((isBlockIrreducible_neg_iff M).mpr hirr).forall_reflTransGen_ne_and_pos hnonneg
    exact eq_smul_of_mulVec_eq_zero (-M) hnonneg hconn r x hr
      (by rw [neg_mulVec, hMr, neg_zero]) (by rw [neg_mulVec, hMx, neg_zero])
  · rintro ⟨c, rfl⟩; rw [mulVec_smul, hMr, smul_zero]

/-- For a block-irreducible Z-matrix `M` over a linearly ordered field with a strictly positive
nullvector `r`, `LinearMap.ker M.mulVecLin` has dimension `1`. -/
theorem IsZMatrix.finrank_ker_mulVecLin_of_isBlockIrreducible_of_mulVec_eq_zero {M : Matrix ι ι K}
    (hM : M.IsZMatrix) (hirr : M.IsBlockIrreducible) {r : ι → K} (hr : ∀ i, 0 < r i)
    (hMr : M *ᵥ r = 0) : Module.finrank K (LinearMap.ker M.mulVecLin) = 1 := by
  have hker : LinearMap.ker M.mulVecLin = Submodule.span K ({r} : Set (ι → K)) := by
    ext x
    rw [LinearMap.mem_ker, mulVecLin_apply,
      hM.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible hirr hr hMr,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  obtain ⟨i₀⟩ := hirr.nonempty
  rw [hker, finrank_span_singleton (Function.ne_iff.mpr ⟨i₀, (hr i₀).ne'⟩)]

/-- For a block-irreducible Z-matrix `M` over a linearly ordered field with a strictly positive
nullvector `r`, the matrix rank equals `Fintype.card ι - 1`. -/
theorem IsZMatrix.rank_of_isBlockIrreducible_of_mulVec_eq_zero {M : Matrix ι ι K}
    (hM : M.IsZMatrix) (hirr : M.IsBlockIrreducible) {r : ι → K} (hr : ∀ i, 0 < r i)
    (hMr : M *ᵥ r = 0) : M.rank = Fintype.card ι - 1 := by
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hdom : Module.finrank K (ι → K) = Fintype.card ι := Module.finrank_pi K
  have hker := hM.finrank_ker_mulVecLin_of_isBlockIrreducible_of_mulVec_eq_zero hirr hr hMr
  change M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = Module.finrank K (ι → K) at hnull
  omega

end OrderedFieldKernel

section RealCharacterization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a real Z-matrix `M` annihilates a strictly positive vector, then `M` is an M-matrix. -/
theorem IsZMatrix.isMMatrix_of_exists_pos_mulVec_eq_zero {M : Matrix ι ι ℝ} (hM : M.IsZMatrix)
    (hpos : ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ M *ᵥ r = 0) : M.IsMMatrix := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨0, 0, le_rfl, isEntrywiseNonneg_zero,
      by rw [perronRoot_zero_of_isEmpty], Subsingleton.elim _ _⟩
  · obtain ⟨r, hr, hMr⟩ := hpos
    obtain ⟨α, hα_pos, _, hN⟩ := exists_shift_nonneg_of_isZMatrix hM
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - M
    have hNr : N *ᵥ r = α • r := by simp [N, sub_mulVec, smul_mulVec, one_mulVec, hMr]
    have hspec := spectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ hN.apply i j) hr hNr
    have hρ : perronRoot N = α := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hα_pos.le]
    exact ⟨α, N, hα_pos.le, hN, hρ.le, by simp [N]⟩

/-- On a nonempty finite index type, if a real Z-matrix `M` annihilates a strictly positive vector,
then `M` is a singular M-matrix. -/
theorem IsZMatrix.isSingularMMatrix_of_exists_pos_mulVec_eq_zero [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsZMatrix) (hpos : ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ M *ᵥ r = 0) :
    M.IsSingularMMatrix := by
  refine ⟨hM.isMMatrix_of_exists_pos_mulVec_eq_zero hpos, ?_⟩
  obtain ⟨r, hr, hMr⟩ := hpos
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact exists_mulVec_eq_zero_iff.mp ⟨r, Function.ne_iff.mpr ⟨i₀, (hr i₀).ne'⟩, hMr⟩

/-- **Characterization of singular almost non-singular M-matrices**: a real Z-matrix `M` is an
almost non-singular M-matrix with `M.det = 0` if and only if `M` is block-irreducible and
annihilates a strictly positive vector. -/
theorem IsZMatrix.isAlmostNonsingularMMatrix_and_det_eq_zero_iff {M : Matrix ι ι ℝ}
    (hM : M.IsZMatrix) :
    M.IsAlmostNonsingularMMatrix ∧ M.det = 0 ↔
      M.IsBlockIrreducible ∧ ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ M *ᵥ r = 0 := by
  constructor
  · rintro ⟨hA, hdet⟩
    have hne : Nonempty ι := by
      by_contra hEmpty; have _ : IsEmpty ι := not_nonempty_iff.mp hEmpty; simp at hdet
    have hirr : M.IsBlockIrreducible := by
      refine ⟨hne, fun hred ↦ ?_⟩
      obtain ⟨s, hs, hs_ne, hfac⟩ :=
        hred.exists_det_eq_principalMinor_mul_principalMinor_compl
      obtain ⟨hcne, hcnu⟩ := compl_nonempty_and_ne_univ hs hs_ne
      have hpos := mul_pos (hA.principalMinor_pos hs hs_ne) (hA.principalMinor_pos hcne hcnu)
      linarith
    obtain ⟨α, hα_pos, hα_gt, _⟩ := exists_shift_nonneg_of_isZMatrix hM
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - M
    have hNirr : N.IsIrreducible := hirr.isIrreducible_smul_one_sub hM hα_gt
    have hN : N.IsEntrywiseNonneg := fun i j ↦ hNirr.nonneg i j
    obtain ⟨ρ, hρ_pos, r, hr, hNr⟩ := hNirr.exists_mulVec_eq_smul
    have hρeq : perronRoot N = ρ := perronRoot_eq_of_isIrreducible_mulVec hNirr hρ_pos.le hr hNr
    have hρ_le : ρ ≤ α := by
      by_contra hgt; push Not at hgt
      have hP : (M + ((ρ - α) / 2) • (1 : Matrix ι ι ℝ)).IsPMatrix :=
        ((isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hA.isMMatrix).2
          ((ρ - α) / 2) (by linarith)).isPMatrix
      obtain ⟨i₀⟩ := hne
      obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos (Function.ne_iff.mpr ⟨i₀, (hr i₀).ne'⟩)
      have hMr : (M + ((ρ - α) / 2) • (1 : Matrix ι ι ℝ)) *ᵥ r = (α + (ρ - α) / 2 - ρ) • r := by
        have hMN : M = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
        rw [hMN, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hNr]
        ext j; simp; ring
      rw [hMr, Pi.smul_apply, smul_eq_mul] at hi
      have hle0 : (α + (ρ - α) / 2 - ρ) * (r i * r i) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_self_nonneg (r i))
      linarith
    have hα_le : α ≤ ρ := by
      by_contra hlt; push Not at hlt
      exact (show M.IsNonsingularMMatrix from
        ⟨α, N, hα_pos.le, hN, hρeq.symm ▸ hlt, by simp [N]⟩).det_ne_zero hdet
    have hρα : ρ = α := le_antisymm hρ_le hα_le
    refine ⟨hirr, r, hr, ?_⟩
    have hMN : M = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
    rw [hMN, sub_mulVec, smul_mulVec, one_mulVec, hNr, hρα, sub_self]
  · rintro ⟨hirr, r, hr, hMr⟩
    have _ : Nonempty ι := hirr.nonempty
    obtain ⟨i₀⟩ := hirr.nonempty
    have hdet : M.det = 0 :=
      exists_mulVec_eq_zero_iff.mp ⟨r, Function.ne_iff.mpr ⟨i₀, (hr i₀).ne'⟩, hMr⟩
    refine ⟨⟨hM, hdet.ge, fun s hs hs_ne ↦ ?_⟩, hdet⟩
    obtain ⟨α, hα_pos, hα_gt, _⟩ := exists_shift_nonneg_of_isZMatrix hM
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - M
    have hNirr : N.IsIrreducible := hirr.isIrreducible_smul_one_sub hM hα_gt
    have hNr : N *ᵥ r = α • r := by simp [N, sub_mulVec, smul_mulVec, one_mulVec, hMr]
    have hρN : perronRoot N = α := perronRoot_eq_of_isIrreducible_mulVec hNirr hα_pos.le hr hNr
    let Ns : Matrix s s ℝ := submatrixClass N (s : Set ι)
    have hρs_lt : perronRoot Ns < α := by
      refine lt_of_le_of_ne
        ((perronRoot_submatrixClass_le hNirr.nonneg (s : Set ι)).trans_eq hρN) fun hEq ↦ ?_
      have _ : Nonempty s := hs.coe_sort
      obtain ⟨ρs, hρs0, hspec_s, v, hv0, hvne, hNsv⟩ :=
        exists_mulVec_eq_smul_of_nonneg (A := Ns) (fun a b ↦ hNirr.nonneg a.1 b.1)
      have hρs_eq_α : ρs = α := by
        have h1 : perronRoot Ns = ρs := by rw [perronRoot_def, hspec_s, ENNReal.toReal_ofReal hρs0]
        linarith
      let w : ι → ℝ := fun i ↦ if hi : i ∈ s then v ⟨i, hi⟩ else 0
      have hw0 : 0 ≤ w := fun i ↦ by
        by_cases hi : i ∈ s
        · simpa [w, hi] using hv0 ⟨i, hi⟩
        · simp [w, hi]
      have hwne : w ≠ 0 := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hvne
        exact Function.ne_iff.mpr ⟨j.1, by simpa [w, j.2] using hj⟩
      have hsubinv : α • w ≤ N *ᵥ w := fun i ↦ by
        by_cases hi : i ∈ s
        · have hsum_eq : (N *ᵥ w) i = (Ns *ᵥ v) ⟨i, hi⟩ := by
            simp only [mulVec, dotProduct, Ns, submatrixClass_apply]
            have hterm : ∀ j : s, N i j.1 * v j = N i j.1 * w j.1 := fun j ↦ by simp [w, j.2]
            simp_rw [hterm]
            rw [Finset.sum_coe_sort s (fun j ↦ N i j * w j)]
            exact (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [w, hj]).symm
          rw [hsum_eq, hNsv, hρs_eq_α]; simp [w, hi]
        · simp only [Pi.smul_apply, smul_eq_mul, w, hi, ↓reduceDIte, mul_zero]
          exact mulVec_nonneg hNirr.nonneg hw0 i
      have hwpos := hNirr.pos_of_mulVec_eq_smul hw0 hwne
        (hNirr.mulVec_eq_smul_of_smul_le_mulVec hr hNr hsubinv)
      obtain ⟨j₀, hj₀⟩ := exists_notMem_of_ne_univ hs_ne
      exact (hwpos j₀).ne' (by simp [w, hj₀])
    have hsub_eq : M.submatrix (Subtype.val : s → ι) Subtype.val =
        α • (1 : Matrix s s ℝ) - Ns := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [Ns, N]
      · simp [Ns, N, hab, show (a : ι) ≠ b from fun h ↦ hab (Subtype.ext h)]
    rw [principalMinor_def, hsub_eq]
    exact det_smul_one_sub_pos_of_perronRoot_lt hρs_lt

end RealCharacterization

end PositiveNullvector

/-! ### 7. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

private lemma fin_two_proper_nonempty_eq {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Non-vacuity and separation witness on `Matrix (Fin 2) (Fin 2) ℝ`: `![![2, -1], ![-1, 2]]` is
a block-irreducible nonsingular M-matrix (hence also an almost non-singular M-matrix, an M-matrix,
neither block-reducible nor a singular M-matrix). -/
theorem exists_isNonsingularMMatrix_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsNonsingularMMatrix ∧ A.IsAlmostNonsingularMMatrix ∧ A.IsMMatrix ∧
        A.IsBlockIrreducible ∧ ¬ A.IsBlockReducible ∧ ¬ A.IsSingularMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hdet : A.det = 3 := by rw [det_fin_two]; norm_num [A]
  have hP : A.IsPMatrix := by
    rw [isPMatrix_iff]; intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu; rw [principalMinor_univ, hdet]; norm_num
    · rcases fin_two_proper_nonempty_eq hs hsu with rfl | rfl <;>
        simp [principalMinor_singleton, A]
  have hns : A.IsNonsingularMMatrix := isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩
  have hbirr : A.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    rcases fin_two_proper_nonempty_eq hs hs_ne with rfl | rfl
    · have := hzero 1 (by decide) 0 (by decide); norm_num [A] at this
    · have := hzero 0 (by decide) 1 (by decide); norm_num [A] at this
  exact ⟨A, hns, hns.isAlmostNonsingularMMatrix, hns.isMMatrix, hbirr, hbirr.not_isBlockReducible,
    fun hs ↦ by linarith [hs.det_eq_zero]⟩

/-- Separation witness on `Matrix (Fin 2) (Fin 2) ℝ`: `![![1, -1], ![-1, 1]]` is a
block-irreducible singular almost non-singular M-matrix, separating `IsAlmostNonsingularMMatrix`
from `IsNonsingularMMatrix`. -/
theorem exists_isAlmostNonsingularMMatrix_isSingularMMatrix_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsAlmostNonsingularMMatrix ∧ A.IsSingularMMatrix ∧ A.IsBlockIrreducible ∧
        ¬ A.IsNonsingularMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hbirr : A.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    rcases fin_two_proper_nonempty_eq hs hs_ne with rfl | rfl
    · have := hzero 1 (by decide) 0 (by decide); norm_num [A] at this
    · have := hzero 0 (by decide) 1 (by decide); norm_num [A] at this
  have hker : A *ᵥ ![1, 1] = 0 := by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hpos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have ⟨hA, hdet⟩ := (hZ.isAlmostNonsingularMMatrix_and_det_eq_zero_iff).mpr
    ⟨hbirr, ![1, 1], hpos, hker⟩
  exact ⟨A, hA, ⟨hA.isMMatrix, hdet⟩, hbirr, fun hns ↦ hns.det_ne_zero hdet⟩

/-- Sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: `![![0, 0], ![0, 1]]` is a block-reducible
singular M-matrix that fails `IsAlmostNonsingularMMatrix` and `IsBlockIrreducible`. -/
theorem exists_isSingularMMatrix_not_isAlmostNonsingularMMatrix_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSingularMMatrix ∧ A.IsBlockReducible ∧ ¬ A.IsBlockIrreducible ∧
        ¬ A.IsAlmostNonsingularMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 1]]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hM : A.IsMMatrix := by
    rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
    refine ⟨hZ, fun ε hε ↦ isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨?_, ?_⟩⟩
    · rw [isZMatrix_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [A]
    · rw [isPMatrix_iff]; intro s hs
      have h00 : (A + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = ε := by simp [A]
      have h11 : (A + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 = 1 + ε := by simp [A]
      have h01 : (A + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = 0 := by simp [A]
      have h10 : (A + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 0 := by simp [A]
      by_cases hsu : s = Finset.univ
      · subst hsu; rw [principalMinor_univ, det_fin_two, h00, h11, h01, h10]; nlinarith
      · rcases fin_two_proper_nonempty_eq hs hsu with rfl | rfl
        · rw [principalMinor_singleton, h00]; exact hε
        · rw [principalMinor_singleton, h11]; linarith
  have hdet : A.det = 0 := by rw [det_fin_two]; norm_num [A]
  have hred : A.IsBlockReducible := by
    refine ⟨{0}, Finset.singleton_nonempty 0, by decide, fun i hi j hj ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hnotA : ¬ A.IsAlmostNonsingularMMatrix := fun hA ↦ by
    have h0 := hA.principalMinor_pos (Finset.singleton_nonempty (0 : Fin 2)) (by decide)
    simp [principalMinor_singleton, A] at h0
  exact ⟨A, ⟨hM, hdet⟩, hred, fun hirr ↦ hirr.not_isBlockReducible hred, hnotA⟩

/-- Negative witness on `Matrix (Fin 2) (Fin 2) ℝ`: `![![1, -2], ![-2, 1]]` is a Z-matrix with
negative determinant (`-3`), hence fails `IsMMatrix`. -/
theorem exists_isZMatrix_not_isMMatrix_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsZMatrix ∧ ¬ A.IsMMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -2], ![-2, 1]]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hdet : A.det = -3 := by rw [det_fin_two]; norm_num [A]
  exact ⟨A, hZ, fun hM ↦ by linarith [hM.det_nonneg]⟩

end Witnesses

end Matrix
