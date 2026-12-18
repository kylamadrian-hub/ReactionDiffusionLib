module

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import Mathlib.Topology.Instances.Matrix

/-!
# P-Matrices and the Fiedler–Pták Sign-Reversal Characterization

This module defines P-matrices (`Matrix.IsPMatrix`)—square matrices whose nonempty principal minors
are strictly positive—and develops their closure theory, sufficient criteria, and the Fiedler–Pták
sign-reversal theorem over `ℝ`:

1. **Definition, positivity, and nonsingularity**: `Matrix.IsPMatrix`, `Matrix.isPMatrix_def`,
   `Matrix.isPMatrix_iff`, positivity of diagonal entries (`Matrix.IsPMatrix.diag_pos`), full
   determinant positivity (`Matrix.IsPMatrix.det_pos`), injectivity of `Matrix.mulVec`, and unit
   invertibility over ordered fields (`Matrix.IsPMatrix.isUnit`).
2. **Closure properties and sufficient criteria**: invariance under injective principal submatrices
   and simultaneous permutations (`Matrix.IsPMatrix.submatrix_injective`,
   `Matrix.IsPMatrix.submatrix_equiv`), transposition (`Matrix.isPMatrix_transpose_iff`), positive
   left and right diagonal scaling (`Matrix.IsPMatrix.diagonal_mul`,
   `Matrix.IsPMatrix.mul_diagonal`, `Matrix.isPMatrix_diagonal_iff`), nonnegative diagonal addition
   (`Matrix.IsPMatrix.add_diagonal`), inclusion of positive-definite Hermitian matrices
   (`Matrix.isPMatrix_of_posDef`), and the homotopy-continuity inclusion of strictly row or column
   diagonally dominant real matrices with positive diagonal
   (`Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos`,
   `Matrix.isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos`).
3. **Fiedler–Pták sign-reversal theorem**: a real square matrix `A : Matrix ι ι ℝ` is a P-matrix
   if and only if every nonzero vector `x : ι → ℝ` has a coordinate where `0 < x i * (A *ᵥ x) i`
   (`Matrix.IsPMatrix.exists_mul_mulVec_pos`, `Matrix.isPMatrix_of_forall_exists_mul_mulVec_pos`,
   `Matrix.isPMatrix_iff_forall_exists_mul_mulVec_pos`).
4. **Nontrivial witnesses**: an explicit non-symmetric, non-diagonally-dominant `2 × 2` real
   P-matrix (`Matrix.of ![![1, 2], ![-2, 1]]`), a positive-diagonal `2 × 2` real matrix with
   nonpositive determinant failing `IsPMatrix` (`Matrix.of ![![1, 2], ![2, 1]]`), and generic
   `[Nontrivial]` witnesses.

## Main declarations

- `Matrix.IsPMatrix`, `Matrix.isPMatrix_def`, `Matrix.isPMatrix_iff`,
  `Matrix.IsPMatrix.principalMinor_pos`, `Matrix.IsPMatrix.diag_pos`, `Matrix.IsPMatrix.det_pos`,
  `Matrix.IsPMatrix.det_ne_zero`, `Matrix.IsPMatrix.mulVec_injective`, `Matrix.IsPMatrix.isUnit`.
- `Matrix.IsPMatrix.submatrix_injective`, `Matrix.IsPMatrix.submatrix_equiv`,
  `Matrix.isPMatrix_submatrix_equiv_iff`, `Matrix.IsPMatrix.transpose`,
  `Matrix.isPMatrix_transpose_iff`, `Matrix.isPMatrix_diagonal_iff`,
  `Matrix.IsPMatrix.diagonal_mul`, `Matrix.IsPMatrix.mul_diagonal`, `Matrix.IsPMatrix.add_diagonal`,
  `Matrix.isPMatrix_of_posDef`, `Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos`,
  `Matrix.isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos`.
- `Matrix.IsPMatrix.exists_mul_mulVec_pos`, `Matrix.isPMatrix_of_forall_exists_mul_mulVec_pos`,
  `Matrix.isPMatrix_iff_forall_exists_mul_mulVec_pos`.
- `Matrix.exists_isPMatrix_not_isSymm_twoByTwo`, `Matrix.exists_not_isPMatrix_diag_pos_twoByTwo`,
  `Matrix.isPMatrix_one`, `Matrix.exists_not_isPMatrix_diag_pos`.
-/

@[expose] public section

namespace Matrix

/-! ### Definition and basic positivity properties -/

section Definition

variable {ι R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- A square matrix `A : Matrix ι ι R` is a **P-matrix** if every nonempty finite principal minor
`A.principalMinor s` is strictly positive. -/
def IsPMatrix (A : Matrix ι ι R) : Prop :=
  ∀ s : Finset ι, s.Nonempty → 0 < A.principalMinor s

/-- Definitional expansion of `Matrix.IsPMatrix`. -/
theorem isPMatrix_def (A : Matrix ι ι R) :
    A.IsPMatrix ↔ ∀ s : Finset ι, s.Nonempty → 0 < A.principalMinor s :=
  Iff.rfl

/-- `A.IsPMatrix` holds if and only if every nonempty finite principal minor is positive. -/
@[simp, grind =]
theorem isPMatrix_iff {A : Matrix ι ι R} :
    A.IsPMatrix ↔ ∀ s : Finset ι, s.Nonempty → 0 < A.principalMinor s :=
  Iff.rfl

/-- Every nonempty finite principal minor of a P-matrix is strictly positive. -/
theorem IsPMatrix.principalMinor_pos {A : Matrix ι ι R} (hA : A.IsPMatrix) {s : Finset ι}
    (hs : s.Nonempty) : 0 < A.principalMinor s :=
  hA s hs

/-- Every diagonal entry of a P-matrix is strictly positive. -/
theorem IsPMatrix.diag_pos {A : Matrix ι ι R} (hA : A.IsPMatrix) (i : ι) : 0 < A i i := by
  simpa [principalMinor_singleton] using hA.principalMinor_pos (Finset.singleton_nonempty i)

end Definition

section DetAndUnit

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- Every finite P-matrix over an ordered ring with `0 < 1` has strictly positive determinant
(including empty index types). -/
theorem IsPMatrix.det_pos [ZeroLEOneClass R] [NeZero (1 : R)] {A : Matrix ι ι R}
    (hA : A.IsPMatrix) : 0 < A.det := by
  rw [← principalMinor_univ]
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h | h
  · rw [h, principalMinor_empty]
    exact zero_lt_one
  · exact hA.principalMinor_pos h

/-- Every finite P-matrix over a nontrivial ordered ring has nonzero determinant. -/
theorem IsPMatrix.det_ne_zero [ZeroLEOneClass R] [NeZero (1 : R)] {A : Matrix ι ι R}
    (hA : A.IsPMatrix) : A.det ≠ 0 :=
  hA.det_pos.ne'

/-- Every finite P-matrix over an ordered domain acts injectively via `Matrix.mulVec`. -/
theorem IsPMatrix.mulVec_injective [IsDomain R] [ZeroLEOneClass R] {A : Matrix ι ι R}
    (hA : A.IsPMatrix) : Function.Injective A.mulVec :=
  mulVec_injective_of_det_ne_zero hA.det_ne_zero

end DetAndUnit

section FieldUnit

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R] [PartialOrder R]
  [ZeroLEOneClass R]

/-- Every finite P-matrix over a partially ordered field is a unit. -/
theorem IsPMatrix.isUnit {A : Matrix ι ι R} (hA : A.IsPMatrix) : IsUnit A :=
  A.isUnit_iff_isUnit_det.mpr hA.det_ne_zero.isUnit

end FieldUnit

/-! ### Closure properties and positive-definite inclusion -/

section Closure

variable {ι κ R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]

/-- Any principal submatrix of a P-matrix along an injective index map is a P-matrix. -/
theorem IsPMatrix.submatrix_injective [DecidableEq κ] {A : Matrix ι ι R} (hA : A.IsPMatrix)
    {e : κ → ι} (he : Function.Injective e) : (A.submatrix e e).IsPMatrix := by
  intro s hs
  let emb : κ ↪ ι := ⟨e, he⟩
  change 0 < (A.submatrix emb emb).principalMinor s
  rw [principalMinor_submatrix A emb s]
  exact hA.principalMinor_pos (Finset.Nonempty.map hs)

/-- Simultaneous permutation of rows and columns preserves `Matrix.IsPMatrix`. -/
theorem IsPMatrix.submatrix_equiv [DecidableEq κ] {A : Matrix ι ι R} (hA : A.IsPMatrix)
    (e : κ ≃ ι) : (A.submatrix e e).IsPMatrix :=
  hA.submatrix_injective e.injective

/-- Simultaneous permutation of rows and columns preserves and reflects `Matrix.IsPMatrix`. -/
@[grind =]
theorem isPMatrix_submatrix_equiv_iff [DecidableEq κ] {A : Matrix ι ι R} (e : κ ≃ ι) :
    (A.submatrix e e).IsPMatrix ↔ A.IsPMatrix :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

/-- The transpose of a P-matrix is a P-matrix. -/
theorem IsPMatrix.transpose {A : Matrix ι ι R} (hA : A.IsPMatrix) : Aᵀ.IsPMatrix := by
  intro s hs; rw [principalMinor_transpose]; exact hA.principalMinor_pos hs

/-- A square matrix is a P-matrix if and only if its transpose is a P-matrix. -/
@[grind =]
theorem isPMatrix_transpose_iff {A : Matrix ι ι R} : Aᵀ.IsPMatrix ↔ A.IsPMatrix :=
  ⟨fun h ↦ by simpa using h.transpose, IsPMatrix.transpose⟩

/-- A diagonal matrix over a strict ordered commutative ring is a P-matrix if and only if all of
its diagonal entries are positive. -/
@[grind =]
theorem isPMatrix_diagonal_iff [IsStrictOrderedRing R] {d : ι → R} :
    (diagonal d).IsPMatrix ↔ ∀ i, 0 < d i := by
  refine ⟨fun h i ↦ by simpa using h.diag_pos i, fun hd s _ ↦ ?_⟩
  rw [principalMinor_def, det_submatrix_diagonal d Subtype.val_injective]
  exact Finset.prod_pos fun i _ ↦ hd i.1

/-- The identity matrix over a strict ordered commutative ring is a P-matrix. -/
theorem isPMatrix_one [IsStrictOrderedRing R] : (1 : Matrix ι ι R).IsPMatrix := by
  rw [← diagonal_one, isPMatrix_diagonal_iff]
  exact fun _ ↦ zero_lt_one

/-- Positive scalar multiplication preserves `Matrix.IsPMatrix`. -/
theorem IsPMatrix.smul [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsPMatrix) {c : R}
    (hc : 0 < c) : (c • A).IsPMatrix := by
  intro s hs; rw [principalMinor_smul]
  exact mul_pos (pow_pos hc s.card) (hA.principalMinor_pos hs)

/-- Positive scalar multiplication preserves and reflects `Matrix.IsPMatrix`. -/
theorem isPMatrix_smul_iff [IsStrictOrderedRing R] [PosMulReflectLT R] {A : Matrix ι ι R} {c : R}
    (hc : 0 < c) : (c • A).IsPMatrix ↔ A.IsPMatrix := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ h.smul hc⟩
  have hpos := h.principalMinor_pos hs
  rw [principalMinor_smul] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg hc.le s.card)

/-- Left multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsPMatrix`. -/
theorem isPMatrix_diagonal_mul_iff [Fintype ι] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} {d : ι → R} (hd : ∀ i, 0 < d i) :
    (diagonal d * A).IsPMatrix ↔ A.IsPMatrix := by
  have hmul : diagonal d * A = of fun i j ↦ d i * A i j := by ext i j; exact diagonal_mul d A i j
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have hpos := h.principalMinor_pos hs
    rw [hmul, principalMinor_mul_column] at hpos
    exact pos_of_mul_pos_right hpos (Finset.prod_nonneg fun i _ ↦ (hd i).le)
  · rw [hmul, principalMinor_mul_column]
    exact mul_pos (Finset.prod_pos fun i _ ↦ hd i) (h.principalMinor_pos hs)

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsPMatrix`. -/
theorem IsPMatrix.diagonal_mul [Fintype ι] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} (hA : A.IsPMatrix) {d : ι → R} (hd : ∀ i, 0 < d i) :
    (diagonal d * A).IsPMatrix :=
  (isPMatrix_diagonal_mul_iff hd).mpr hA

/-- Right multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsPMatrix`. -/
theorem isPMatrix_mul_diagonal_iff [Fintype ι] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} {d : ι → R} (hd : ∀ i, 0 < d i) :
    (A * diagonal d).IsPMatrix ↔ A.IsPMatrix := by
  rw [← isPMatrix_transpose_iff, transpose_mul, diagonal_transpose,
    isPMatrix_diagonal_mul_iff hd, isPMatrix_transpose_iff]

/-- Right multiplication by a positive diagonal matrix preserves `Matrix.IsPMatrix`. -/
theorem IsPMatrix.mul_diagonal [Fintype ι] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} (hA : A.IsPMatrix) {d : ι → R} (hd : ∀ i, 0 < d i) :
    (A * diagonal d).IsPMatrix :=
  (isPMatrix_mul_diagonal_iff hd).mpr hA

/-- Every positive-definite Hermitian matrix over an ordered strict star-ordered
commutative ring is a P-matrix. -/
theorem isPMatrix_of_posDef [IsStrictOrderedRing R] [PosMulReflectLT R] [StarRing R]
    {A : Matrix ι ι R} (hA : A.PosDef) : A.IsPMatrix := by
  intro s _; rw [principalMinor_def]; exact (hA.submatrix Subtype.val_injective).det_pos

end Closure

/-! ### Nonnegative diagonal perturbation closure -/

section AddDiagonal

private def eraseSumUnitEquiv {κ : Type*} [Fintype κ] [DecidableEq κ] (i₀ : κ) :
    ↥(Finset.univ.erase i₀) ⊕ Unit ≃ κ where
  toFun
    | Sum.inl x => x.1
    | Sum.inr () => i₀
  invFun x :=
    if hx : x = i₀ then Sum.inr ()
    else Sum.inl ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
  left_inv
    | Sum.inl x => by simp [Finset.ne_of_mem_erase x.2]
    | Sum.inr () => by simp
  right_inv x := by by_cases hx : x = i₀ <;> simp [hx]

private lemma det_updateCol_single_eq_principalMinor_erase {κ R : Type*} [Fintype κ]
    [DecidableEq κ] [CommRing R] (M : Matrix κ κ R) (i₀ : κ) :
    (M.updateCol i₀ (Pi.single i₀ 1)).det = M.principalMinor (Finset.univ.erase i₀) := by
  let e : ↥(Finset.univ.erase i₀) ⊕ Unit ≃ κ := eraseSumUnitEquiv i₀
  rw [← det_submatrix_equiv_self e]
  have hblocks :
      (M.updateCol i₀ (Pi.single i₀ 1)).submatrix e e =
        fromBlocks (M.submatrix (Subtype.val : ↥(Finset.univ.erase i₀) → κ) Subtype.val) 0
          (of fun (_ : Unit) (c : Finset.univ.erase i₀) ↦ M i₀ c.1) 1 := by
    ext (r | ⟨⟩) (c | ⟨⟩)
    · have hc : (c : κ) ≠ i₀ := Finset.ne_of_mem_erase c.2
      change (M.updateCol i₀ (Pi.single i₀ 1)) r.1 c.1 = M r.1 c.1; rw [updateCol_ne hc]
    · have hr : (r : κ) ≠ i₀ := Finset.ne_of_mem_erase r.2
      change (M.updateCol i₀ (Pi.single i₀ 1)) r.1 i₀ = 0
      rw [updateCol_self, Pi.single_eq_of_ne hr]
    · have hc : (c : κ) ≠ i₀ := Finset.ne_of_mem_erase c.2
      change (M.updateCol i₀ (Pi.single i₀ 1)) i₀ c.1 = M i₀ c.1; rw [updateCol_ne hc]
    · change (M.updateCol i₀ (Pi.single i₀ 1)) i₀ i₀ = 1; rw [updateCol_self, Pi.single_eq_same]
  rw [hblocks, det_fromBlocks_zero₁₂, det_one, mul_one, ← principalMinor_def]

private lemma det_add_diagonal_pos_aux {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] (k : ℕ) :
    ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] [DecidablePred (· ≠ (0 : R))]
      (M : Matrix κ κ R) (d : κ → R), M.IsPMatrix → (∀ i, 0 ≤ d i) →
      (Finset.univ.filter fun i ↦ d i ≠ 0).card ≤ k → 0 < (M + diagonal d).det := by
  induction k with
  | zero =>
    intro κ _ _ _ M d hM _ hk
    have hfilt : (Finset.univ.filter fun i ↦ d i ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    have hd0 : d = 0 := funext fun i ↦ by
      by_contra hne
      have : i ∈ Finset.univ.filter fun j ↦ d j ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hfilt] at this; exact Finset.notMem_empty i this
    subst hd0
    have hdz : diagonal (0 : κ → R) = 0 := by ext i j; by_cases h : i = j <;> simp [h]
    rw [hdz, add_zero]; exact hM.det_pos
  | succ k ih =>
    intro κ _ _ _ M d hM hd hk
    by_cases hne : (Finset.univ.filter fun i ↦ d i ≠ 0).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hdi₀_ne : d i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hdi₀_pos : 0 < d i₀ := lt_of_le_of_ne (hd i₀) hdi₀_ne.symm
      let d' : κ → R := Function.update d i₀ 0
      have hd' : ∀ i, 0 ≤ d' i := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [d']
        · simpa [d', hi] using hd i
      have hsub' : (Finset.univ.filter fun i ↦ d' i ≠ 0) ⊆
          (Finset.univ.filter fun i ↦ d i ≠ 0).erase i₀ := fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨_, hdi'⟩
        by_cases h : i = i₀
        · subst h; simp [d'] at hdi'
        · exact Finset.mem_erase.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
            simpa [d', h] using hdi'⟩⟩
      have hcard' : (Finset.univ.filter fun i ↦ d' i ≠ 0).card ≤ k :=
        Nat.le_of_lt_succ (((Finset.card_le_card hsub').trans_lt
          (Finset.card_erase_lt_of_mem hi₀)).trans_le hk)
      let s : Finset κ := Finset.univ.erase i₀
      let Ms : Matrix s s R := M.submatrix Subtype.val Subtype.val
      let ds : s → R := fun j ↦ d j.1
      have hMs : Ms.IsPMatrix := hM.submatrix_injective Subtype.val_injective
      have hds : ∀ j, 0 ≤ ds j := fun j ↦ hd j.1
      have hsub_s : ((Finset.univ.filter fun j : s ↦ ds j ≠ 0).map
          ⟨Subtype.val, Subtype.val_injective⟩ : Finset κ) ⊆
          (Finset.univ.filter fun i ↦ d i ≠ 0).erase i₀ := by
        intro i hi; rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase j.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, (Finset.mem_filter.mp hj).2⟩⟩
      have hcard_s : (Finset.univ.filter fun j : s ↦ ds j ≠ 0).card ≤ k := by
        have hlt : (Finset.univ.filter fun j : s ↦ ds j ≠ 0).card <
            (Finset.univ.filter fun i ↦ d i ≠ 0).card := by
          rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
          exact (Finset.card_le_card hsub_s).trans_lt (Finset.card_erase_lt_of_mem hi₀)
        exact Nat.le_of_lt_succ (hlt.trans_le hk)
      have hdet_split : (M + diagonal d).det =
          (M + diagonal d').det + d i₀ * (Ms + diagonal ds).det := by
        have hcol_split : M + diagonal d =
            (M + diagonal d').updateCol i₀
              ((fun r ↦ (M + diagonal d') r i₀) + d i₀ • Pi.single i₀ 1) := by
          ext r c
          by_cases hc : c = i₀
          · subst hc
            by_cases hr : r = c
            · subst hr; simp [d']
            · simp [d', hr]
          · simp only [updateCol_ne hc]
            by_cases hrc : r = c
            · subst hrc; simp [d', hc]
            · simp [hrc]
        have hself : (M + diagonal d').updateCol i₀ (fun r ↦ (M + diagonal d') r i₀) =
            M + diagonal d' := by
          ext r c; by_cases hc : c = i₀
          · subst hc; simp
          · simp [hc]
        have hsub_s_eq : Ms + diagonal ds =
            (M + diagonal d').submatrix (Subtype.val : s → κ) Subtype.val := by
          ext r c
          by_cases hrc : r = c
          · subst hrc; simp [Ms, ds, d', Finset.ne_of_mem_erase r.2]
          · simp [Ms, ds, hrc]
        rw [hcol_split, det_updateCol_add, hself, det_updateCol_smul,
          det_updateCol_single_eq_principalMinor_erase, principalMinor_def, ← hsub_s_eq]
      rw [hdet_split]
      exact add_pos (ih M d' hM hd' hcard') (mul_pos hdi₀_pos (ih Ms ds hMs hds hcard_s))
    · have hfilt : (Finset.univ.filter fun i ↦ d i ≠ 0) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hne
      have hcard0 : (Finset.univ.filter fun i ↦ d i ≠ 0).card ≤ k := by
        rw [hfilt, Finset.card_empty]; exact Nat.zero_le k
      exact ih M d hM hd hcard0

/-- Adding any nonnegative diagonal matrix to a P-matrix yields a P-matrix. -/
theorem IsPMatrix.add_diagonal {ι R : Type*} [DecidableEq ι] [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsPMatrix) {d : ι → R}
    (hd : ∀ i, 0 ≤ d i) : (A + diagonal d).IsPMatrix := by
  classical
  intro s _; rw [principalMinor_def]
  have hsub : (A + diagonal d).submatrix (Subtype.val : s → ι) Subtype.val =
      A.submatrix Subtype.val Subtype.val + diagonal (fun j : s ↦ d j.1) := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Subtype.coe_ne_coe.mpr hrc]
  rw [hsub]
  exact det_add_diagonal_pos_aux (Finset.univ.filter fun j : s ↦ d j.1 ≠ 0).card
    (A.submatrix (Subtype.val : s → ι) Subtype.val) (fun j : s ↦ d j.1)
    (hA.submatrix_injective Subtype.val_injective) (fun j ↦ hd j.1) le_rfl

end AddDiagonal

/-! ### Homotopy-IVT criterion and strict diagonal dominance over `ℝ` -/

section DiagDominant

private lemma det_pos_of_continuous_homotopy_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (M : ℝ → Matrix κ κ ℝ) (hcont : Continuous M) (h0 : M 0 = 1)
    (h1 : M 1 = B) (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0) : 0 < B.det := by
  by_contra hle
  push Not at hle
  have hdet : Continuous fun t ↦ (M t).det := hcont.matrix_det
  have hmem0 : (0 : ℝ) ∈ Set.Icc (M 1).det (M 0).det := by
    rw [h0, h1, det_one]
    exact ⟨hle, zero_le_one⟩
  obtain ⟨t, ht, ht0⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hdet.continuousOn hmem0
  exact hne t ht ht0

/-- Every strictly row diagonally dominant real matrix with positive diagonal is a P-matrix. -/
theorem isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdom : A.IsStrictlyRowDiagDominant) (hdiag : ∀ i, 0 < A i i) :
    A.IsPMatrix := by
  intro s _
  rw [principalMinor_def]
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hBdiag : ∀ i : s, 0 < B i i := fun i ↦ hdiag i.1
  have hBdom : B.IsStrictlyRowDiagDominant := by
    intro i
    have hsub : Finset.image (Subtype.val : s → ι) (Finset.univ.erase i) ⊆
        Finset.univ.erase i.1 := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr
        ⟨fun heq ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext heq), Finset.mem_univ j.1⟩
    calc
      B.offDiagRowSum i =
          ∑ k ∈ Finset.image (Subtype.val : s → ι) (Finset.univ.erase i), ‖A i.1 k‖ := by
        rw [offDiagRowSum_def, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]; rfl
      _ ≤ A.offDiagRowSum i.1 := by
        rw [offDiagRowSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ < ‖A i.1 i.1‖ := hdom i.1
      _ = ‖B i i‖ := rfl
  let M : ℝ → Matrix s s ℝ := fun t ↦ (1 - t) • (1 : Matrix s s ℝ) + t • B
  refine det_pos_of_continuous_homotopy_det_ne_zero (B := B) M ?_
    (by simp [M]) (by simp [M]) fun t ht ↦ ?_
  · exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  · have hMdom : (M t).IsStrictlyRowDiagDominant := by
      intro i
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hMii_eq : M t i i = (1 - t) + t * B i i := by
        change ((1 - t) * (1 : Matrix s s ℝ) i i + t * B i i) = (1 - t) + t * B i i
        rw [one_apply_eq, mul_one]
      have hMii_pos : 0 < M t i i := by
        rw [hMii_eq]
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · norm_num
        · linarith [mul_pos htpos (hBdiag i)]
      have hMij : ∀ j ≠ i, ‖M t i j‖ = t * ‖B i j‖ := fun j hji ↦ by
        change |((1 - t) * (1 : Matrix s s ℝ) i j + t * B i j)| = t * |B i j|
        rw [one_apply_ne hji.symm, mul_zero, zero_add, abs_mul, abs_of_nonneg ht0]
      have hsum : (M t).offDiagRowSum i = t * B.offDiagRowSum i := by
        rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ hMij j (Finset.mem_erase.mp hj).1
      rw [hsum, Real.norm_eq_abs, abs_of_pos hMii_pos, hMii_eq]
      have hBii_abs : ‖B i i‖ = B i i := by rw [Real.norm_eq_abs, abs_of_pos (hBdiag i)]
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · norm_num
      · have hlt := mul_lt_mul_of_pos_left (hBdom i) htpos
        rw [hBii_abs] at hlt; linarith
    exact hMdom.det_ne_zero

/-- Every strictly column diagonally dominant real matrix with positive diagonal is a P-matrix. -/
theorem isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdom : A.IsStrictlyColDiagDominant) (hdiag : ∀ i, 0 < A i i) :
    A.IsPMatrix :=
  isPMatrix_transpose_iff.mp <|
    isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos
      (isStrictlyColDiagDominant_iff_transpose.mp hdom) hdiag

end DiagDominant

/-! ### Fiedler–Pták sign-reversal characterization -/

section FiedlerPtak

/-- **Fiedler–Pták theorem (forward direction)**: for any P-matrix `A` over a linearly ordered
field and any nonzero vector `x`, there is a coordinate `i` with `0 < x i * (A *ᵥ x) i`. -/
theorem IsPMatrix.exists_mul_mulVec_pos {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} (hA : A.IsPMatrix) {x : ι → R}
    (hx : x ≠ 0) : ∃ i : ι, 0 < x i * (A *ᵥ x) i := by
  by_contra hno
  push Not at hno
  let s : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let y : s → R := fun j ↦ x j.1
  let B : Matrix s s R := A.submatrix Subtype.val Subtype.val
  have hy : y ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    intro h0
    exact (Finset.mem_filter.mp hi).2 (congrFun h0 ⟨i, hi⟩)
  have hBy : ∀ j : s, (B *ᵥ y) j = (A *ᵥ x) j.1 := fun j ↦ by
    simp only [mulVec, dotProduct, B, y, submatrix_apply]
    rw [Finset.sum_coe_sort s (fun k ↦ A j.1 k * x k)]
    exact Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by
      have hxk : x k = 0 := by
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      simp [hxk]
  let d : s → R := fun j ↦ -(B *ᵥ y) j / y j
  have hd : ∀ j : s, 0 ≤ d j := fun j ↦ by
    have hyj : y j ≠ 0 := (Finset.mem_filter.mp j.2).2
    have hle : y j * (B *ᵥ y) j ≤ 0 := by rw [hBy j]; exact hno j.1
    have hd_eq : d j = -(y j * (B *ᵥ y) j) / (y j * y j) := by simp only [d]; field_simp [hyj]
    rw [hd_eq]; exact div_nonneg (neg_nonneg.mpr hle) (mul_self_nonneg (y j))
  have hmul_zero : (B + diagonal d) *ᵥ y = 0 := by
    ext j
    have hyj : y j ≠ 0 := (Finset.mem_filter.mp j.2).2
    simp only [add_mulVec, mulVec_diagonal, Pi.add_apply, Pi.zero_apply, d]
    rw [div_mul_cancel₀ _ hyj, add_neg_cancel]
  have hBadd : (B + diagonal d).IsPMatrix :=
    (hA.submatrix_injective Subtype.val_injective).add_diagonal hd
  exact hy (hBadd.mulVec_injective (by simpa using hmul_zero))

/-- **Fiedler–Pták theorem (converse direction on `ℝ`)**: if every nonzero vector `x : ι → ℝ`
has a coordinate `i` with `0 < x i * (A *ᵥ x) i`, then `A` is a P-matrix. -/
theorem isPMatrix_of_forall_exists_mul_mulVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hfp : ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, 0 < x i * (A *ᵥ x) i) :
    A.IsPMatrix := by
  intro s _; rw [principalMinor_def]
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hBfp : ∀ y : s → ℝ, y ≠ 0 → ∃ i : s, 0 < y i * (B *ᵥ y) i := by
    intro y hy
    let x : ι → ℝ := fun k ↦ if hk : k ∈ s then y ⟨k, hk⟩ else 0
    have hx : x ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
      intro h0; exact hj (by simpa [x, j.2] using congrFun h0 j.1)
    obtain ⟨i, hi⟩ := hfp x hx
    have his : i ∈ s := by
      by_contra hni
      have hxi : x i = 0 := by simp [x, hni]
      rw [hxi, zero_mul] at hi; exact lt_irrefl 0 hi
    have hBx : (B *ᵥ y) ⟨i, his⟩ = (A *ᵥ x) i := by
      simp only [mulVec, dotProduct, B, submatrix_apply]
      have hterm : ∀ k : s, A i k.1 * y k = A i k.1 * x k.1 := fun k ↦ by simp [x, k.2]
      simp_rw [hterm]
      rw [Finset.sum_coe_sort s (fun k ↦ A i k * x k)]
      exact Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by simp [x, hk]
    refine ⟨⟨i, his⟩, ?_⟩
    rw [hBx]; simpa [x, his] using hi
  let M : ℝ → Matrix s s ℝ := fun t ↦ (1 - t) • (1 : Matrix s s ℝ) + t • B
  refine det_pos_of_continuous_homotopy_det_ne_zero (B := B) M ?_
    (by simp [M]) (by simp [M]) fun t ht ↦ ?_
  · exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  · intro hdet
    obtain ⟨y, hy_ne, hy_eq⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨i, hi⟩ := hBfp y hy_ne
    have hyi_ne : y i ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hi; exact lt_irrefl 0 hi
    have hcoord : y i * ((M t) *ᵥ y) i = 0 := by rw [hy_eq, Pi.zero_apply, mul_zero]
    have hMty : ((M t) *ᵥ y) i = (1 - t) * y i + t * (B *ᵥ y) i := by
      simp [M, add_mulVec, smul_mulVec, one_mulVec]
    rw [hMty, mul_add] at hcoord
    have hsq_pos : 0 < y i * (y i * (1 - t)) ∨ 0 < y i * (t * (B *ᵥ y) i) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · left; simpa using mul_self_pos.mpr hyi_ne
      · right
        rw [show y i * (t * (B *ᵥ y) i) = t * (y i * (B *ᵥ y) i) by ring]
        exact mul_pos ht_pos hi
    have hterm1 : 0 ≤ y i * ((1 - t) * y i) := by
      rw [show y i * ((1 - t) * y i) = (1 - t) * (y i * y i) by ring]
      exact mul_nonneg (sub_nonneg.mpr ht.2) (mul_self_nonneg _)
    have hterm2 : 0 ≤ y i * (t * (B *ᵥ y) i) := by
      rw [show y i * (t * (B *ᵥ y) i) = t * (y i * (B *ᵥ y) i) by ring]
      exact mul_nonneg ht.1 hi.le
    rcases hsq_pos with h1 | h2
    · rw [show y i * (y i * (1 - t)) = y i * ((1 - t) * y i) by ring] at h1; linarith
    · linarith

/-- **Fiedler–Pták sign-reversal theorem**: a real square matrix `A : Matrix ι ι ℝ` is a P-matrix
if and only if every nonzero vector `x : ι → ℝ` satisfies `0 < x i * (A *ᵥ x) i` at some `i`. -/
theorem isPMatrix_iff_forall_exists_mul_mulVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    A.IsPMatrix ↔ ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, 0 < x i * (A *ᵥ x) i :=
  ⟨fun hA _ hx ↦ hA.exists_mul_mulVec_pos hx, isPMatrix_of_forall_exists_mul_mulVec_pos⟩

end FiedlerPtak

/-! ### Concrete `[Nontrivial]` and `Fin 2` witnesses -/

section Witnesses

/-- Non-vacuity and separation witness on `Matrix (Fin 2) (Fin 2) ℝ`: the skew-perturbed matrix
`Matrix.of ![![1, 2], ![-2, 1]]` is a P-matrix that is neither symmetric nor weakly row diagonally
dominant. -/
theorem exists_isPMatrix_not_isSymm_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsPMatrix ∧ ¬ A.IsSymm ∧ ¬ A.IsRowDiagDominant := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![-2, 1]]
  have hP : A.IsPMatrix := by
    refine isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_
    have hsum : x 0 * (A *ᵥ x) 0 + x 1 * (A *ᵥ x) 1 = x 0 * x 0 + x 1 * x 1 := by
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hpos : 0 < x 0 * x 0 + x 1 * x 1 := by
      rcases ne_or_eq (x 0) 0 with h0 | h0
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
      · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
        exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)
    by_contra hno; push Not at hno; linarith [hno 0, hno 1]
  have hns : ¬ A.IsSymm := fun h ↦ by have h01 := congr_fun₂ h 0 1; norm_num [A] at h01
  have hnd : ¬ A.IsRowDiagDominant := fun h ↦ by
    have h0 := h 0; simp [A, offDiagRowSum_def, Fin.sum_univ_two] at h0
  exact ⟨A, hP, hns, hnd⟩

/-- Sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: `Matrix.of ![![1, 2], ![2, 1]]` has strictly
positive diagonal entries yet nonpositive determinant and is therefore not a P-matrix. -/
theorem exists_not_isPMatrix_diag_pos_twoByTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, (∀ i, 0 < B i i) ∧ B.det ≤ 0 ∧ ¬ B.IsPMatrix := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 1]]
  have hdiag : ∀ i : Fin 2, 0 < B i i := fun i ↦ by fin_cases i <;> norm_num [B]
  have hdet : B.det ≤ 0 := by rw [det_fin_two]; norm_num [B]
  exact ⟨B, hdiag, hdet, fun hP ↦ absurd hP.det_pos (not_lt_of_ge hdet)⟩

/-- Generic non-tautology witness on any nontrivial index type: every `[Nontrivial ι]` admits a
square real matrix with strictly positive diagonal entries that fails `Matrix.IsPMatrix`. -/
theorem exists_not_isPMatrix_diag_pos {ι : Type*} [DecidableEq ι] [Nontrivial ι] :
    ∃ B : Matrix ι ι ℝ, (∀ i, 0 < B i i) ∧ ¬ B.IsPMatrix := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let B : Matrix ι ι ℝ :=
    of fun i j ↦ if i = j then 1 else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 2 else 0
  have hdiag : ∀ i, 0 < B i i := fun i ↦ by simp [B]
  refine ⟨B, hdiag, fun hP ↦ ?_⟩
  let e : Fin 2 ↪ ι := ⟨![a, b], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hsub : (B.submatrix e e).IsPMatrix := hP.submatrix_injective e.injective
  have he0 : e 0 = a := rfl
  have he1 : e 1 = b := rfl
  have hdet : (B.submatrix e e).det = -3 := by
    rw [det_fin_two]; simp [B, he0, he1, hab, hab.symm]; norm_num
  linarith [hsub.det_pos]

end Witnesses

end Matrix
