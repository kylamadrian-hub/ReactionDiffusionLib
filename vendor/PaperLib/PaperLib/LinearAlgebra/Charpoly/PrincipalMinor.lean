module

public import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
public import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Principal Minor Sums, Column-Substituted Minors, and Faddeev–Le Verrier Column Action

For a finite square matrix `A : Matrix ι ι R` over a commutative ring `R`, this module develops
order-`k` principal minor sums, Gantmacher's characteristic-polynomial bridge and similarity
invariance, scalar and module-valued column-substituted principal minor sums, the principal minor
column recurrence, and the Faddeev–Le Verrier column action:

1. **Principal minor sums and Gantmacher bridge**: `Matrix.principalMinorSum` and
   `Matrix.principalMinorSumWith`, values at `0`, `1`, `Fintype.card ι`, and `> Fintype.card ι`,
   transpose / ring-map / reindexing invariance, Gantmacher's coefficient identities for
   `charpolyRev` and `charpoly`, and `GL`-conjugation invariance (`Matrix.charpolyRev_units_conj`,
   `Matrix.principalMinorSum_units_conj`, `Matrix.faddeevMatrix_units_conj`).
2. **Scalar and module-valued column-substituted principal minor sums**:
   `Matrix.principalMinorSumCol`, `Matrix.principalMinorVecCol`, `Matrix.principalMinorModuleCol`,
   `Matrix.principalMinorSumModuleCol`, and `Matrix.principalMinorVecModuleCol`, including
   multilinearity, boundary values at `0`, `1`, and `Fintype.card ι` (adjugate action), Leibniz
   permutation expansion, `M = R` compatibility, and `R`-linear equivariance.
3. **Principal minor column recurrence and Faddeev–Le Verrier column action**:
   column-expansion identities on arbitrary finite `[Fintype ι] [DecidableEq ι]` prove
   `A.principalMinorSumCol k i (A.mulVec v) + A.principalMinorSumCol (k + 1) i v =
   A.principalMinorSum k * v i` (scalar, vector, and module-valued forms), yielding
   `(A.faddeevMatrix k).mulVec v = (-1 : R) ^ k • A.principalMinorVecCol (k + 1) v`, its entrywise
   formula, module-valued action, and a concrete `2 × 2` integral witness.

## Main declarations

* `Matrix.principalMinorSum`, `Matrix.principalMinorSum_def`, `Matrix.principalMinorSumWith`,
  `Matrix.principalMinorSumWith_def`, `Matrix.principalMinorSum_zero`,
  `Matrix.principalMinorSum_one`, `Matrix.principalMinorSum_card`,
  `Matrix.principalMinorSum_eq_zero_of_card_lt`, `Matrix.principalMinorSum_transpose`,
  `Matrix.principalMinorSum_map`, `Matrix.principalMinorSum_reindex`
* `Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum`,
  `Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum`,
  `Matrix.charpolyRev_units_conj`, `Matrix.principalMinorSum_units_conj`,
  `Matrix.faddeevMatrix_units_conj`
* `Matrix.principalMinorSumCol`, `Matrix.principalMinorVecCol`, `Matrix.principalMinorModuleCol`,
  `Matrix.principalMinorSumModuleCol`, `Matrix.principalMinorVecModuleCol`,
  `Matrix.principalMinorSumModuleCol_eq_sum_principalMinorModuleCol`,
  `Matrix.principalMinorModuleCol_eq_sum_perm`, `Matrix.principalMinorSumModuleCol_card`,
  `Matrix.map_principalMinorSumModuleCol`
* `Matrix.principalMinorSumCol_mulVec_add_succ`, `Matrix.principalMinorVecCol_mulVec_add_succ`,
  `Matrix.principalMinorSumModuleCol_mulVec_add_succ`, `Matrix.faddeevMatrix_mulVec`,
  `Matrix.faddeevMatrix_apply_eq_neg_one_pow_mul_principalMinorSumCol`,
  `Matrix.faddeevMatrix_action_eq_neg_one_pow_smul_principalMinorSumModuleCol`,
  `Matrix.principalMinor_faddeevMatrix_fin_two_int_witness`
-/

@[expose] public section

namespace Matrix

/-! ### Principal minor sums and invariance properties -/

section MinorHelpers

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The `1 × 1` principal minor of `A` on `{i}` equals the diagonal entry `A i i`. -/
@[simp, grind =]
theorem principalMinor_singleton (A : Matrix ι ι R) (i : ι) :
    A.principalMinor {i} = A i i := by
  rw [principalMinor_def, det_eq_elem_of_subsingleton _ ⟨i, Finset.mem_singleton_self i⟩]
  rfl

end MinorHelpers

section PrincipalMinorSum

variable {ι κ R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The full-index principal minor `A.principalMinor Finset.univ` equals `A.det`. -/
@[simp, grind =]
theorem principalMinor_univ (A : Matrix ι ι R) :
    A.principalMinor Finset.univ = A.det := by
  rw [principalMinor_def]
  convert det_submatrix_equiv_self
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ A

/-- The order-`k` **principal minor sum** `∑ |s| = k, A.principalMinor s` of a square matrix
`A : Matrix ι ι R`. -/
def principalMinorSum (A : Matrix ι ι R) (k : ℕ) : R :=
  ∑ s ∈ Finset.univ.powersetCard k, A.principalMinor s

/-- Definitional expansion of `Matrix.principalMinorSum`. -/
theorem principalMinorSum_def (A : Matrix ι ι R) (k : ℕ) :
    A.principalMinorSum k = ∑ s ∈ Finset.univ.powersetCard k, A.principalMinor s :=
  rfl

/-- The order-`k` principal minor sum of `A` restricted to principal submatrices containing `i`. -/
def principalMinorSumWith (A : Matrix ι ι R) (k : ℕ) (i : ι) : R :=
  ∑ s ∈ Finset.univ.powersetCard k with i ∈ s, A.principalMinor s

/-- Definitional expansion of `Matrix.principalMinorSumWith`. -/
theorem principalMinorSumWith_def (A : Matrix ι ι R) (k : ℕ) (i : ι) :
    A.principalMinorSumWith k i =
      ∑ s ∈ Finset.univ.powersetCard k with i ∈ s, A.principalMinor s :=
  rfl

/-- At order `k = 0`, the principal minor sum of `A` equals `1`. -/
@[simp, grind =]
theorem principalMinorSum_zero (A : Matrix ι ι R) : A.principalMinorSum 0 = 1 := by
  simp [principalMinorSum_def]

/-- At order `k = 1`, the principal minor sum of `A` equals `A.trace`. -/
@[simp, grind =]
theorem principalMinorSum_one (A : Matrix ι ι R) : A.principalMinorSum 1 = A.trace := by
  simp only [principalMinorSum_def, Finset.powersetCard_one, Finset.sum_map,
    Function.Embedding.coeFn_mk, principalMinor_singleton]
  rfl

/-- At order `k = Fintype.card ι`, the principal minor sum of `A` equals `A.det`. -/
@[simp, grind =]
theorem principalMinorSum_card (A : Matrix ι ι R) :
    A.principalMinorSum (Fintype.card ι) = A.det := by
  rw [principalMinorSum_def, ← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton,
    principalMinor_univ]

/-- For `Fintype.card ι < k`, the order-`k` principal minor sum of `A` vanishes. -/
theorem principalMinorSum_eq_zero_of_card_lt (A : Matrix ι ι R) {k : ℕ}
    (hk : Fintype.card ι < k) : A.principalMinorSum k = 0 := by
  rw [principalMinorSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk),
    Finset.sum_empty]

/-- `Matrix.principalMinorSum` is invariant under matrix transposition. -/
@[simp, grind =]
theorem principalMinorSum_transpose (A : Matrix ι ι R) (k : ℕ) :
    Aᵀ.principalMinorSum k = A.principalMinorSum k := by
  simp [principalMinorSum_def]

/-- `Matrix.principalMinorSum` commutes with entrywise ring homomorphisms. -/
theorem principalMinorSum_map [CommRing S] (A : Matrix ι ι R) (φ : R →+* S) (k : ℕ) :
    (A.map φ).principalMinorSum k = φ (A.principalMinorSum k) := by
  simp [principalMinorSum_def, map_sum]

/-- `Matrix.principalMinorSum` is invariant under simultaneous row and column reindexing. -/
theorem principalMinorSum_reindex [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Matrix ι ι R) (k : ℕ) :
    (reindex e e A).principalMinorSum k = A.principalMinorSum k := by
  rw [principalMinorSum_def, principalMinorSum_def]
  refine Finset.sum_bij (fun s _ ↦ s.map e.symm.toEmbedding)
    (fun s hs ↦ by simpa using hs) (fun _ _ _ _ h ↦ Finset.map_inj.mp h)
    (fun t ht ↦ ⟨t.map e.toEmbedding, by simpa using ht, by ext x; simp⟩)
    (fun s _ ↦ by rw [reindex_apply]; exact principalMinor_submatrix A e.symm.toEmbedding s)

/-- At order `k = 0`, `A.principalMinorSumWith 0 i = 0`. -/
@[simp, grind =]
theorem principalMinorSumWith_zero (A : Matrix ι ι R) (i : ι) :
    A.principalMinorSumWith 0 i = 0 := by
  rw [principalMinorSumWith_def]
  refine Finset.sum_eq_zero fun s hs ↦ absurd ?_ (Finset.notMem_empty i)
  rcases Finset.mem_filter.mp hs with ⟨hc, hi⟩
  rwa [Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hc).2] at hi

/-- At order `k = 1`, `A.principalMinorSumWith 1 i = A i i`. -/
@[simp, grind =]
theorem principalMinorSumWith_one (A : Matrix ι ι R) (i : ι) :
    A.principalMinorSumWith 1 i = A i i := by
  have h : (Finset.univ.powersetCard 1).filter (i ∈ ·) = {{i}} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.card_eq_one, Finset.mem_singleton]
    exact ⟨fun ⟨⟨a, ha⟩, hi⟩ ↦ by subst ha; rw [Finset.mem_singleton.mp hi],
      fun ha ↦ by subst ha; exact ⟨⟨i, rfl⟩, Finset.mem_singleton_self i⟩⟩
  rw [principalMinorSumWith_def, h, Finset.sum_singleton, principalMinor_singleton]

/-- At order `k = Fintype.card ι`, `A.principalMinorSumWith (Fintype.card ι) i = A.det`. -/
@[simp, grind =]
theorem principalMinorSumWith_card (A : Matrix ι ι R) (i : ι) :
    A.principalMinorSumWith (Fintype.card ι) i = A.det := by
  have h : (Finset.univ.powersetCard (Fintype.card ι)).filter (i ∈ ·) = {Finset.univ} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨hc, _⟩ ↦ Finset.eq_univ_of_card s (by simpa using hc), fun hs ↦ by subst hs; simp⟩
  rw [principalMinorSumWith_def, h, Finset.sum_singleton, principalMinor_univ]

/-- For `Fintype.card ι < k`, `A.principalMinorSumWith k i = 0`. -/
theorem principalMinorSumWith_eq_zero_of_card_lt (A : Matrix ι ι R) {k : ℕ}
    (hk : Fintype.card ι < k) (i : ι) : A.principalMinorSumWith k i = 0 := by
  rw [principalMinorSumWith_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk),
    Finset.filter_empty, Finset.sum_empty]

end PrincipalMinorSum

/-! ### Gantmacher bridge and similarity invariance -/

section GantmacherAndConjugation

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Gantmacher reversed-charpoly identity**: the `k`-th coefficient of `det (1 - X A)` equals
`(-1) ^ k * A.principalMinorSum k`. -/
theorem coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum (A : Matrix ι ι R) (k : ℕ) :
    A.charpolyRev.coeff k = (-1) ^ k * A.principalMinorSum k := by
  rw [coeff_charpolyRev, principalMinorSum_def]
  simp_rw [principalMinor_def]

/-- Recovering `A.principalMinorSum k` unconditionally from `A.charpolyRev.coeff k`. -/
theorem principalMinorSum_eq_neg_one_pow_mul_coeff_charpolyRev (A : Matrix ι ι R) (k : ℕ) :
    A.principalMinorSum k = (-1) ^ k * A.charpolyRev.coeff k := by
  rw [coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul]

/-- **Gantmacher characteristic-polynomial identity**: for `k ≤ Fintype.card ι`, the
`(Fintype.card ι - k)`-th coefficient of `A.charpoly` equals `(-1) ^ k * A.principalMinorSum k`. -/
theorem coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (A : Matrix ι ι R) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    A.charpoly.coeff (Fintype.card ι - k) = (-1) ^ k * A.principalMinorSum k := by
  nontriviality R
  have hrev : A.charpoly.coeff (Fintype.card ι - k) = A.charpolyRev.coeff k := by
    rw [charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le hk]
  rw [hrev, coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]

/-- Similarity invariance of `Matrix.charpolyRev` under conjugation by matrix units. -/
theorem charpolyRev_units_conj (P : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    ((P : Matrix ι ι R) * A * (P⁻¹ : (Matrix ι ι R)ˣ)).charpolyRev = A.charpolyRev := by
  rw [charpolyRev_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

/-- Similarity invariance of `Matrix.principalMinorSum` under conjugation by matrix units. -/
theorem principalMinorSum_units_conj (P : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) (k : ℕ) :
    ((P : Matrix ι ι R) * A * (P⁻¹ : (Matrix ι ι R)ˣ)).principalMinorSum k =
      A.principalMinorSum k := by
  rw [principalMinorSum_eq_neg_one_pow_mul_coeff_charpolyRev, charpolyRev_units_conj,
    ← principalMinorSum_eq_neg_one_pow_mul_coeff_charpolyRev]

/-- Equivariance of `Matrix.faddeevMatrix` under conjugation by matrix units. -/
theorem faddeevMatrix_units_conj (P : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) (m : ℕ) :
    ((P : Matrix ι ι R) * A * (P⁻¹ : (Matrix ι ι R)ˣ)).faddeevMatrix m =
      (P : Matrix ι ι R) * A.faddeevMatrix m * (P⁻¹ : (Matrix ι ι R)ˣ) := by
  have hpow (j : ℕ) : ((P : Matrix ι ι R) * A * (P⁻¹ : (Matrix ι ι R)ˣ)) ^ j =
      (P : Matrix ι ι R) * A ^ j * (P⁻¹ : (Matrix ι ι R)ˣ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [faddeevMatrix_def, faddeevMatrix_def, charpolyRev_units_conj, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpow (m - k), Matrix.mul_smul, Matrix.smul_mul]

end GantmacherAndConjugation

/-! ### Column-replaced principal minors and minor sums -/

section MinorUpdateCol

variable {ι κ R : Type*} [DecidableEq ι] [CommRing R]

omit [CommRing R] in
private lemma submatrix_updateCol_of_mem (A : Matrix ι ι R) {s : Finset ι} {i : ι}
    (hi : i ∈ s) (v : ι → R) :
    (A.updateCol i v).submatrix (Subtype.val : s → ι) Subtype.val =
      (A.submatrix (Subtype.val : s → ι) Subtype.val).updateCol ⟨i, hi⟩ (fun x : s ↦ v x.1) := by
  ext r c
  by_cases hc : c = ⟨i, hi⟩
  · subst hc; simp
  · simp [hc, show (c : ι) ≠ i from fun h ↦ hc (Subtype.ext h)]

private lemma principalMinor_updateCol_eq_det_updateCol (A : Matrix ι ι R) {s : Finset ι}
    {i : ι} (hi : i ∈ s) (v : ι → R) :
    (A.updateCol i v).principalMinor s =
      ((A.submatrix (Subtype.val : s → ι) Subtype.val).updateCol
        ⟨i, hi⟩ (fun x : s ↦ v x.1)).det := by
  rw [principalMinor_def, submatrix_updateCol_of_mem A hi v]

/-- Replacing column `i` by `0` makes every principal minor on `s ∋ i` vanish. -/
theorem principalMinor_updateCol_zero (A : Matrix ι ι R) {s : Finset ι} {i : ι}
    (hi : i ∈ s) : (A.updateCol i 0).principalMinor s = 0 := by
  rw [principalMinor_updateCol_eq_det_updateCol A hi 0]
  exact det_eq_zero_of_column_eq_zero ⟨i, hi⟩ fun _ ↦ by simp

/-- Additivity of `s`-principal minors in a replaced column `i ∈ s`. -/
theorem principalMinor_updateCol_add (A : Matrix ι ι R) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (u v : ι → R) :
    (A.updateCol i (u + v)).principalMinor s =
      (A.updateCol i u).principalMinor s + (A.updateCol i v).principalMinor s := by
  rw [principalMinor_updateCol_eq_det_updateCol A hi (u + v),
    principalMinor_updateCol_eq_det_updateCol A hi u,
    principalMinor_updateCol_eq_det_updateCol A hi v]
  exact det_updateCol_add _ ⟨i, hi⟩ (fun x : s ↦ u x.1) (fun x : s ↦ v x.1)

/-- Scalar homogeneity of `s`-principal minors in a replaced column `i ∈ s`. -/
theorem principalMinor_updateCol_smul (A : Matrix ι ι R) {s : Finset ι} {i : ι} (hi : i ∈ s)
    (c : R) (v : ι → R) :
    (A.updateCol i (c • v)).principalMinor s = c * (A.updateCol i v).principalMinor s := by
  rw [principalMinor_updateCol_eq_det_updateCol A hi (c • v),
    principalMinor_updateCol_eq_det_updateCol A hi v]
  exact det_updateCol_smul _ ⟨i, hi⟩ c (fun x : s ↦ v x.1)

private lemma principalMinor_updateCol_sum_mem (A : Matrix ι ι R) {s : Finset ι} {i : ι}
    (hi : i ∈ s) (t : Finset κ) (u : κ → ι → R) :
    (A.updateCol i (∑ r ∈ t, u r)).principalMinor s =
      ∑ r ∈ t, (A.updateCol i (u r)).principalMinor s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [principalMinor_updateCol_zero A hi]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, A.principalMinor_updateCol_add hi, ih, Finset.sum_insert hat]

/-- Replacing column `i` by `Pi.single j 1` with `j ∉ s` and `i ∈ s` gives minor `0` on `s`. -/
theorem principalMinor_updateCol_single_eq_zero_of_notMem (A : Matrix ι ι R) {s : Finset ι}
    {i j : ι} (hi : i ∈ s) (hj : j ∉ s) :
    (A.updateCol i (Pi.single j 1)).principalMinor s = 0 := by
  rw [principalMinor_updateCol_eq_det_updateCol A hi (Pi.single j 1)]
  refine det_eq_zero_of_column_eq_zero ⟨i, hi⟩ fun r ↦ ?_
  simp [Pi.single_eq_of_ne (show (r : ι) ≠ j from fun h ↦ hj (h ▸ r.2))]

/-- Standard-basis expansion of `(A.updateCol i v).principalMinor s` over `j ∈ s` when `i ∈ s`. -/
theorem principalMinor_updateCol_eq_sum_single_mem (A : Matrix ι ι R) {s : Finset ι} {i : ι}
    (hi : i ∈ s) (v : ι → R) :
    (A.updateCol i v).principalMinor s =
      ∑ j ∈ s, v j * (A.updateCol i (Pi.single j 1)).principalMinor s := by
  have heq : (A.updateCol i v).principalMinor s =
      (A.updateCol i (∑ j ∈ s, v j • Pi.single j (1 : R))).principalMinor s := by
    rw [principalMinor_updateCol_eq_det_updateCol A hi,
      principalMinor_updateCol_eq_det_updateCol A hi]
    congr 2; ext x; simp [Finset.sum_apply, Pi.single_apply, x.2]
  rw [heq, A.principalMinor_updateCol_sum_mem hi]
  exact Finset.sum_congr rfl fun j _ ↦ A.principalMinor_updateCol_smul hi (v j) (Pi.single j 1)

omit [CommRing R] in
private def insertSumUnitEquiv (s : Finset ι) {a : ι} (ha : a ∉ s) :
    s ⊕ Unit ≃ ↥(insert a s) where
  toFun
    | Sum.inl x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
    | Sum.inr () => ⟨a, Finset.mem_insert_self a s⟩
  invFun x :=
    if hx : x.1 = a then Sum.inr ()
    else Sum.inl ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩
  left_inv
    | Sum.inl x => by simp [show (x : ι) ≠ a from fun h ↦ ha (h ▸ x.2)]
    | Sum.inr () => by simp
  right_inv x := by
    by_cases hx : x.1 = a
    · simp only [hx]; exact Subtype.ext hx.symm
    · simp [hx]

private lemma principalMinor_updateCol_single_insert_self (A : Matrix ι ι R) {s : Finset ι}
    {i : ι} (hi : i ∉ s) :
    (A.updateCol i (Pi.single i 1)).principalMinor (insert i s) = A.principalMinor s := by
  let e := insertSumUnitEquiv s hi
  rw [principalMinor_def, ← det_submatrix_equiv_self e]
  have hblocks :
      ((A.updateCol i (Pi.single i 1)).submatrix
          (Subtype.val : ↥(insert i s) → ι) Subtype.val).submatrix e e =
        fromBlocks (A.submatrix (Subtype.val : ↥s → ι) Subtype.val) 0
          (of fun (_ : Unit) (c : s) ↦ A i c.1) 1 := by
    ext (r | ⟨⟩) (c | ⟨⟩)
    · simp [e, insertSumUnitEquiv, show (c : ι) ≠ i from fun h ↦ hi (h ▸ c.2)]
    · simp [e, insertSumUnitEquiv, show (r : ι) ≠ i from fun h ↦ hi (h ▸ r.2)]
    · simp [e, insertSumUnitEquiv, show (c : ι) ≠ i from fun h ↦ hi (h ▸ c.2)]
    · simp [e, insertSumUnitEquiv]
  rw [hblocks, det_fromBlocks_zero₁₂, det_one, mul_one, ← principalMinor_def]

private lemma principalMinor_updateCol_single_insert_eq_neg (A : Matrix ι ι R) {s : Finset ι}
    {i j : ι} (hi : i ∈ s) (hj : j ∉ s) :
    (A.updateCol i (Pi.single j 1)).principalMinor (insert j s) =
      -(A.updateCol i (fun r ↦ A r j)).principalMinor s := by
  have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
  let e := insertSumUnitEquiv s hj
  let σ : Equiv.Perm (s ⊕ Unit) := Equiv.swap (Sum.inl ⟨i, hi⟩) (Sum.inr ())
  let M := ((A.updateCol i (Pi.single j 1)).submatrix
    (Subtype.val : ↥(insert j s) → ι) Subtype.val).submatrix e e
  have hperm := det_permute' σ M
  rw [Equiv.Perm.sign_swap Sum.inl_ne_inr] at hperm
  let B := A.updateCol i (fun r ↦ A r j)
  have hblocks : M.submatrix id σ =
      fromBlocks (B.submatrix (Subtype.val : ↥s → ι) Subtype.val) 0
        (of fun (_ : Unit) (c : s) ↦ B j c.1) 1 := by
    ext r c
    rcases c with c | ⟨⟩
    · by_cases hci : c = ⟨i, hi⟩
      · subst hci; rcases r with r | ⟨⟩ <;> simp [M, B, e, σ, insertSumUnitEquiv, hji]
      · have hci' : (Sum.inl c : s ⊕ Unit) ≠ Sum.inl ⟨i, hi⟩ := fun h ↦ hci (Sum.inl.inj h)
        rcases r with r | ⟨⟩ <;>
          simp [M, B, e, σ, insertSumUnitEquiv, Equiv.swap_apply_of_ne_of_ne hci' Sum.inl_ne_inr,
            show (c : ι) ≠ i from fun h ↦ hci (Subtype.ext h)]
    · rcases r with r | ⟨⟩
      · simp [M, e, σ, insertSumUnitEquiv, show (r : ι) ≠ j from fun h ↦ hj (h ▸ r.2)]
      · simp [M, e, σ, insertSumUnitEquiv]
  have hdet := congrArg Matrix.det hblocks
  rw [hperm, det_fromBlocks_zero₁₂, det_one, mul_one, det_submatrix_equiv_self e,
    ← principalMinor_def, ← principalMinor_def] at hdet
  simpa [neg_eq_iff_eq_neg] using hdet

private lemma principalMinor_updateCol_col_eq_zero_of_mem (A : Matrix ι ι R) {s : Finset ι}
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hji : j ≠ i) :
    (A.updateCol i (fun r ↦ A r j)).principalMinor s = 0 := by
  rw [principalMinor_def]
  refine det_zero_of_column_eq (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    (fun h ↦ hji (Subtype.ext_iff.mp h).symm) fun r ↦ ?_
  simp [updateCol_self, updateCol_ne hji]

end MinorUpdateCol

section PrincipalMinorSumCol

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The order-`k` **column-substituted principal minor sum**
`A.principalMinorSumCol k i v = (A.updateCol i v).principalMinorSumWith k i`. -/
def principalMinorSumCol (A : Matrix ι ι R) (k : ℕ) (i : ι) (v : ι → R) : R :=
  (A.updateCol i v).principalMinorSumWith k i

/-- Definitional expansion of `Matrix.principalMinorSumCol`. -/
theorem principalMinorSumCol_def (A : Matrix ι ι R) (k : ℕ) (i : ι) (v : ι → R) :
    A.principalMinorSumCol k i v = (A.updateCol i v).principalMinorSumWith k i :=
  rfl

/-- The vector of column-substituted order-`k` principal minor sums
`i ↦ A.principalMinorSumCol k i v`. -/
def principalMinorVecCol (A : Matrix ι ι R) (k : ℕ) (v : ι → R) : ι → R :=
  fun i ↦ A.principalMinorSumCol k i v

/-- Definitional expansion of `Matrix.principalMinorVecCol`. -/
theorem principalMinorVecCol_def (A : Matrix ι ι R) (k : ℕ) (v : ι → R) :
    A.principalMinorVecCol k v = fun i ↦ A.principalMinorSumCol k i v :=
  rfl

/-- Componentwise evaluation of `Matrix.principalMinorVecCol`. -/
@[simp, grind =]
theorem principalMinorVecCol_apply (A : Matrix ι ι R) (k : ℕ) (v : ι → R) (i : ι) :
    A.principalMinorVecCol k v i = A.principalMinorSumCol k i v :=
  rfl

/-- At order `k = 0`, `A.principalMinorSumCol 0 i v = 0`. -/
@[simp, grind =]
theorem principalMinorSumCol_zero_order (A : Matrix ι ι R) (i : ι) (v : ι → R) :
    A.principalMinorSumCol 0 i v = 0 := by
  simp [principalMinorSumCol_def]

/-- At order `k = 1`, `A.principalMinorSumCol 1 i v = v i`. -/
@[simp, grind =]
theorem principalMinorSumCol_one (A : Matrix ι ι R) (i : ι) (v : ι → R) :
    A.principalMinorSumCol 1 i v = v i := by
  simp [principalMinorSumCol_def]

/-- At order `k = Fintype.card ι`, `A.principalMinorSumCol (Fintype.card ι) i v =
(A.updateCol i v).det`. -/
@[simp, grind =]
theorem principalMinorSumCol_card (A : Matrix ι ι R) (i : ι) (v : ι → R) :
    A.principalMinorSumCol (Fintype.card ι) i v = (A.updateCol i v).det := by
  rw [principalMinorSumCol_def, principalMinorSumWith_card]

/-- For `Fintype.card ι < k`, `A.principalMinorSumCol k i v = 0`. -/
theorem principalMinorSumCol_eq_zero_of_card_lt (A : Matrix ι ι R) {k : ℕ}
    (hk : Fintype.card ι < k) (i : ι) (v : ι → R) :
    A.principalMinorSumCol k i v = 0 :=
  principalMinorSumWith_eq_zero_of_card_lt _ hk i

/-- Substituting the `i`-th column of `A` back into position `i` recovers
`A.principalMinorSumWith k i`. -/
theorem principalMinorSumCol_self_col (A : Matrix ι ι R) (k : ℕ) (i : ι) :
    A.principalMinorSumCol k i (fun r ↦ A r i) = A.principalMinorSumWith k i := by
  rw [principalMinorSumCol_def, updateCol_eq_self]

/-- At the zero column vector, `A.principalMinorSumCol k i 0 = 0`. -/
@[simp, grind =]
theorem principalMinorSumCol_zero (A : Matrix ι ι R) (k : ℕ) (i : ι) :
    A.principalMinorSumCol k i 0 = 0 := by
  rw [principalMinorSumCol_def, principalMinorSumWith_def]
  exact Finset.sum_eq_zero fun s hs ↦
    A.principalMinor_updateCol_zero (Finset.mem_filter.mp hs).2

/-- Additivity of `A.principalMinorSumCol k i` in the substituted column. -/
theorem principalMinorSumCol_add (A : Matrix ι ι R) (k : ℕ) (i : ι) (u v : ι → R) :
    A.principalMinorSumCol k i (u + v) =
      A.principalMinorSumCol k i u + A.principalMinorSumCol k i v := by
  simp only [principalMinorSumCol_def, principalMinorSumWith_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s hs ↦
    A.principalMinor_updateCol_add (Finset.mem_filter.mp hs).2 u v

/-- Scalar homogeneity of `A.principalMinorSumCol k i` in the substituted column. -/
theorem principalMinorSumCol_smul (A : Matrix ι ι R) (k : ℕ) (i : ι) (c : R) (v : ι → R) :
    A.principalMinorSumCol k i (c • v) = c * A.principalMinorSumCol k i v := by
  simp only [principalMinorSumCol_def, principalMinorSumWith_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦
    A.principalMinor_updateCol_smul (Finset.mem_filter.mp hs).2 c v

/-- Negation in the substituted column negates `A.principalMinorSumCol k i`. -/
theorem principalMinorSumCol_neg (A : Matrix ι ι R) (k : ℕ) (i : ι) (v : ι → R) :
    A.principalMinorSumCol k i (-v) = -A.principalMinorSumCol k i v := by
  simpa using A.principalMinorSumCol_smul k i (-1 : R) v

/-- Commutativity of `A.principalMinorSumCol k i` with finite sums of columns. -/
theorem principalMinorSumCol_sum (A : Matrix ι ι R) (k : ℕ) (i : ι) (t : Finset κ)
    (u : κ → ι → R) :
    A.principalMinorSumCol k i (∑ r ∈ t, u r) =
      ∑ r ∈ t, A.principalMinorSumCol k i (u r) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, A.principalMinorSumCol_add, ih, Finset.sum_insert hat]

/-- Linear combination expansion for `A.principalMinorSumCol k i`. -/
theorem principalMinorSumCol_sum_smul (A : Matrix ι ι R) (k : ℕ) (i : ι) (t : Finset κ)
    (c : κ → R) (u : κ → ι → R) :
    A.principalMinorSumCol k i (∑ r ∈ t, c r • u r) =
      ∑ r ∈ t, c r * A.principalMinorSumCol k i (u r) := by
  rw [A.principalMinorSumCol_sum]
  exact Finset.sum_congr rfl fun r _ ↦ A.principalMinorSumCol_smul k i (c r) (u r)

/-- Standard-basis expansion of `A.principalMinorSumCol k i v`. -/
theorem principalMinorSumCol_eq_sum_single (A : Matrix ι ι R) (k : ℕ) (i : ι) (v : ι → R) :
    A.principalMinorSumCol k i v =
      ∑ j : ι, v j * A.principalMinorSumCol k i (Pi.single j 1) := by
  have hv : v = ∑ j : ι, v j • (Pi.single j (1 : R)) := by ext r; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  exact A.principalMinorSumCol_sum_smul k i Finset.univ v (fun j ↦ Pi.single j 1)

/-- At order `k = 0`, `A.principalMinorVecCol 0 v = 0`. -/
@[simp, grind =]
theorem principalMinorVecCol_zero_order (A : Matrix ι ι R) (v : ι → R) :
    A.principalMinorVecCol 0 v = 0 := by ext i; simp

/-- At order `k = 1`, `A.principalMinorVecCol 1 v = v`. -/
@[simp, grind =]
theorem principalMinorVecCol_one (A : Matrix ι ι R) (v : ι → R) :
    A.principalMinorVecCol 1 v = v := by ext i; simp

/-- At the zero column vector, `A.principalMinorVecCol k 0 = 0`. -/
@[simp, grind =]
theorem principalMinorVecCol_zero (A : Matrix ι ι R) (k : ℕ) :
    A.principalMinorVecCol k 0 = 0 := by ext i; simp

/-- Additivity of `A.principalMinorVecCol k` in the substituted column. -/
theorem principalMinorVecCol_add (A : Matrix ι ι R) (k : ℕ) (u v : ι → R) :
    A.principalMinorVecCol k (u + v) =
      A.principalMinorVecCol k u + A.principalMinorVecCol k v := by
  ext i; exact A.principalMinorSumCol_add k i u v

/-- Negation in the substituted column negates `A.principalMinorVecCol k`. -/
theorem principalMinorVecCol_neg (A : Matrix ι ι R) (k : ℕ) (v : ι → R) :
    A.principalMinorVecCol k (-v) = -A.principalMinorVecCol k v := by
  ext i; exact A.principalMinorSumCol_neg k i v

/-- Scalar homogeneity of `A.principalMinorVecCol k` in the substituted column. -/
theorem principalMinorVecCol_smul (A : Matrix ι ι R) (k : ℕ) (c : R) (v : ι → R) :
    A.principalMinorVecCol k (c • v) = c • A.principalMinorVecCol k v := by
  ext i; exact A.principalMinorSumCol_smul k i c v

/-- For `Fintype.card ι < k`, `A.principalMinorVecCol k v = 0`. -/
theorem principalMinorVecCol_eq_zero_of_card_lt (A : Matrix ι ι R) {k : ℕ}
    (hk : Fintype.card ι < k) (v : ι → R) :
    A.principalMinorVecCol k v = 0 := by
  ext i; exact A.principalMinorSumCol_eq_zero_of_card_lt hk i v

end PrincipalMinorSumCol

/-! ### Module-valued column-substituted principal minors -/

section ModuleMinorCol

variable {ι R M : Type*} [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- The **module-valued column-substituted principal minor** of `A` on `s : Finset ι` obtained by
replacing column `i` with `w : ι → M` via standard-basis weights. -/
def principalMinorModuleCol (A : Matrix ι ι R) (s : Finset ι) (i : ι) (w : ι → M) : M :=
  ∑ j ∈ s, (A.updateCol i (Pi.single j 1)).principalMinor s • w j

/-- Definitional expansion of `Matrix.principalMinorModuleCol`. -/
theorem principalMinorModuleCol_def (A : Matrix ι ι R) (s : Finset ι) (i : ι) (w : ι → M) :
    A.principalMinorModuleCol s i w =
      ∑ j ∈ s, (A.updateCol i (Pi.single j 1)).principalMinor s • w j :=
  rfl

/-- **Leibniz permutation expansion** of `Matrix.principalMinorModuleCol` when `i ∈ s`. -/
theorem principalMinorModuleCol_eq_sum_perm (A : Matrix ι ι R) {s : Finset ι} {i : ι}
    (hi : i ∈ s) (w : ι → M) :
    A.principalMinorModuleCol s i w =
      ∑ σ : Equiv.Perm s,
        (Equiv.Perm.sign σ : ℤ) • (∏ r ∈ Finset.univ.erase ⟨i, hi⟩, A (σ r) r) • w (σ ⟨i, hi⟩) := by
  rw [principalMinorModuleCol_def]
  simp_rw [principalMinor_def, det_apply, submatrix_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod (j : ι) :
      (∏ r : s, (A.updateCol i (Pi.single j (1 : R))) (σ r) r) =
        (Pi.single j (1 : R) : ι → R) (σ ⟨i, hi⟩ : ι) *
          ∏ r ∈ (Finset.univ : Finset s).erase ⟨i, hi⟩, A (σ r) r := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨i, hi⟩ : s))]
    congr 1
    · simp [updateCol_self]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp [updateCol_ne (show (r : ι) ≠ i from fun h ↦ (Finset.mem_erase.mp hr).1 (Subtype.ext h))]
  rw [Finset.sum_eq_single (σ ⟨i, hi⟩ : ι)]
  · rw [hprod (σ ⟨i, hi⟩ : ι), Pi.single_eq_same, one_mul, Units.smul_def, smul_assoc]
  · intro j _ hne
    rw [hprod j, Pi.single_eq_of_ne hne.symm, zero_mul, smul_zero, zero_smul]
  · intro hmem; exact (hmem (σ ⟨i, hi⟩).2).elim

end ModuleMinorCol

section PrincipalMinorSumModuleCol

variable {ι κ R M N : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N]

/-- The order-`k` **module-valued column-substituted principal minor sum**
`∑ j, A.principalMinorSumCol k i (Pi.single j 1) • w j`. -/
def principalMinorSumModuleCol (A : Matrix ι ι R) (k : ℕ) (i : ι) (w : ι → M) : M :=
  ∑ j : ι, A.principalMinorSumCol k i (Pi.single j 1) • w j

/-- Definitional expansion of `Matrix.principalMinorSumModuleCol`. -/
theorem principalMinorSumModuleCol_def (A : Matrix ι ι R) (k : ℕ) (i : ι) (w : ι → M) :
    A.principalMinorSumModuleCol k i w =
      ∑ j : ι, A.principalMinorSumCol k i (Pi.single j 1) • w j :=
  rfl

/-- The vector of module-valued order-`k` column-substituted principal minor sums
`i ↦ A.principalMinorSumModuleCol k i w`. -/
def principalMinorVecModuleCol (A : Matrix ι ι R) (k : ℕ) (w : ι → M) : ι → M :=
  fun i ↦ A.principalMinorSumModuleCol k i w

/-- Definitional expansion of `Matrix.principalMinorVecModuleCol`. -/
theorem principalMinorVecModuleCol_def (A : Matrix ι ι R) (k : ℕ) (w : ι → M) :
    A.principalMinorVecModuleCol k w = fun i ↦ A.principalMinorSumModuleCol k i w :=
  rfl

/-- Componentwise evaluation of `Matrix.principalMinorVecModuleCol`. -/
@[simp, grind =]
theorem principalMinorVecModuleCol_apply (A : Matrix ι ι R) (k : ℕ) (w : ι → M) (i : ι) :
    A.principalMinorVecModuleCol k w i = A.principalMinorSumModuleCol k i w :=
  rfl

/-- Subset-sum expansion of `Matrix.principalMinorSumModuleCol` in terms of
`Matrix.principalMinorModuleCol`. -/
theorem principalMinorSumModuleCol_eq_sum_principalMinorModuleCol (A : Matrix ι ι R) (k : ℕ)
    (i : ι) (w : ι → M) :
    A.principalMinorSumModuleCol k i w =
      ∑ s ∈ Finset.univ.powersetCard k with i ∈ s, A.principalMinorModuleCol s i w := by
  rw [principalMinorSumModuleCol_def]
  simp_rw [principalMinorSumCol_def, principalMinorSumWith_def, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hi : i ∈ s := (Finset.mem_filter.mp hs).2
  rw [principalMinorModuleCol_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s)]
  have hzero :
      ∑ j ∈ Finset.univ with j ∉ s, (A.updateCol i (Pi.single j 1)).principalMinor s • w j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [A.principalMinor_updateCol_single_eq_zero_of_notMem hi (Finset.mem_filter.mp hj).2,
        zero_smul]
  rw [hzero, add_zero]
  congr 1; ext j; simp

/-- Scalar compatibility of `Matrix.principalMinorSumModuleCol` with
`Matrix.principalMinorSumCol` when `M = R`. -/
@[simp, grind =]
theorem principalMinorSumModuleCol_eq_principalMinorSumCol (A : Matrix ι ι R) (k : ℕ)
    (i : ι) (v : ι → R) :
    A.principalMinorSumModuleCol k i v = A.principalMinorSumCol k i v := by
  rw [principalMinorSumModuleCol_def, A.principalMinorSumCol_eq_sum_single k i v]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ (v j)

/-- Scalar compatibility of `Matrix.principalMinorVecModuleCol` with
`Matrix.principalMinorVecCol` when `M = R`. -/
@[simp, grind =]
theorem principalMinorVecModuleCol_eq_principalMinorVecCol (A : Matrix ι ι R) (k : ℕ)
    (v : ι → R) :
    A.principalMinorVecModuleCol k v = A.principalMinorVecCol k v := by
  ext i; exact A.principalMinorSumModuleCol_eq_principalMinorSumCol k i v

/-- At `w = 0`, `A.principalMinorSumModuleCol k i 0 = 0`. -/
@[simp, grind =]
theorem principalMinorSumModuleCol_zero (A : Matrix ι ι R) (k : ℕ) (i : ι) :
    A.principalMinorSumModuleCol k i (0 : ι → M) = 0 := by
  simp [principalMinorSumModuleCol_def]

/-- Additivity of `A.principalMinorSumModuleCol k i` in `w`. -/
theorem principalMinorSumModuleCol_add (A : Matrix ι ι R) (k : ℕ) (i : ι) (u w : ι → M) :
    A.principalMinorSumModuleCol k i (u + w) =
      A.principalMinorSumModuleCol k i u + A.principalMinorSumModuleCol k i w := by
  simp [principalMinorSumModuleCol_def, smul_add, Finset.sum_add_distrib]

/-- Negation in `w` negates `A.principalMinorSumModuleCol k i`. -/
theorem principalMinorSumModuleCol_neg (A : Matrix ι ι R) (k : ℕ) (i : ι) (w : ι → M) :
    A.principalMinorSumModuleCol k i (-w) = -A.principalMinorSumModuleCol k i w := by
  simp [principalMinorSumModuleCol_def]

/-- Scalar homogeneity of `A.principalMinorSumModuleCol k i` in `w`. -/
theorem principalMinorSumModuleCol_smul (A : Matrix ι ι R) (k : ℕ) (i : ι) (c : R)
    (w : ι → M) :
    A.principalMinorSumModuleCol k i (c • w) = c • A.principalMinorSumModuleCol k i w := by
  simp [principalMinorSumModuleCol_def, Finset.smul_sum, smul_comm c]

/-- Commutativity of `A.principalMinorSumModuleCol k i` with finite sums. -/
theorem principalMinorSumModuleCol_sum (A : Matrix ι ι R) (k : ℕ) (i : ι) (t : Finset κ)
    (u : κ → ι → M) :
    A.principalMinorSumModuleCol k i (∑ r ∈ t, u r) =
      ∑ r ∈ t, A.principalMinorSumModuleCol k i (u r) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, A.principalMinorSumModuleCol_add, ih, Finset.sum_insert hat]

/-- At order `k = 0`, `A.principalMinorSumModuleCol 0 i w = 0`. -/
@[simp, grind =]
theorem principalMinorSumModuleCol_zero_order (A : Matrix ι ι R) (i : ι) (w : ι → M) :
    A.principalMinorSumModuleCol 0 i w = 0 := by
  simp [principalMinorSumModuleCol_def]

/-- At order `k = 1`, `A.principalMinorSumModuleCol 1 i w = w i`. -/
@[simp, grind =]
theorem principalMinorSumModuleCol_one (A : Matrix ι ι R) (i : ι) (w : ι → M) :
    A.principalMinorSumModuleCol 1 i w = w i := by
  simp [principalMinorSumModuleCol_def, Pi.single_apply]

/-- At top order `k = Fintype.card ι`, `A.principalMinorSumModuleCol` is the adjugate action
`∑ j : ι, A.adjugate i j • w j`. -/
theorem principalMinorSumModuleCol_card (A : Matrix ι ι R) (i : ι) (w : ι → M) :
    A.principalMinorSumModuleCol (Fintype.card ι) i w = ∑ j : ι, A.adjugate i j • w j := by
  rw [principalMinorSumModuleCol_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [principalMinorSumCol_card, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one,
    col_apply]

/-- For `Fintype.card ι < k`, `A.principalMinorSumModuleCol k i w = 0`. -/
theorem principalMinorSumModuleCol_eq_zero_of_card_lt (A : Matrix ι ι R) {k : ℕ}
    (hk : Fintype.card ι < k) (i : ι) (w : ι → M) :
    A.principalMinorSumModuleCol k i w = 0 := by
  rw [principalMinorSumModuleCol_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [A.principalMinorSumCol_eq_zero_of_card_lt hk, zero_smul]

/-- Equivariance of `Matrix.principalMinorSumModuleCol` under `R`-linear maps. -/
theorem map_principalMinorSumModuleCol (f : M →ₗ[R] N) (A : Matrix ι ι R) (k : ℕ) (i : ι)
    (w : ι → M) :
    f (A.principalMinorSumModuleCol k i w) = A.principalMinorSumModuleCol k i (f ∘ w) := by
  simp [principalMinorSumModuleCol_def]

end PrincipalMinorSumModuleCol

/-! ### Principal minor column recurrence and Faddeev–Le Verrier column action -/

section RecurrenceAndFaddeevAction

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Diagonal standard-basis recurrence:
`A.principalMinorSumCol k i (fun r ↦ A r i) + A.principalMinorSumCol (k + 1) i (Pi.single i 1) =
A.principalMinorSum k`. -/
theorem principalMinorSumCol_self_col_add_single_self (A : Matrix ι ι R) (k : ℕ) (i : ι) :
    A.principalMinorSumCol k i (fun r ↦ A r i) +
        A.principalMinorSumCol (k + 1) i (Pi.single i 1) =
      A.principalMinorSum k := by
  rw [A.principalMinorSumCol_self_col k i, principalMinorSumWith_def, principalMinorSumCol_def,
    principalMinorSumWith_def]
  have hbij :
      (∑ t ∈ Finset.univ.powersetCard (k + 1) with i ∈ t,
          (A.updateCol i (Pi.single i 1)).principalMinor t) =
        ∑ u ∈ Finset.univ.powersetCard k with i ∉ u, A.principalMinor u := by
    refine Finset.sum_bij (fun t _ ↦ t.erase i) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ h ↦ ?_) (fun u hu ↦ ?_) (fun t ht ↦ ?_)
    · rcases Finset.mem_filter.mp ht with ⟨htc, hit⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem hit, (Finset.mem_powersetCard.mp htc).2]; omega⟩,
        Finset.notMem_erase i t⟩
    · rw [← Finset.insert_erase (Finset.mem_filter.mp ht₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp ht₂).2, h]
    · rcases Finset.mem_filter.mp hu with ⟨huc, hiu⟩
      refine ⟨insert i u, ?_, Finset.erase_insert hiu⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem hiu, (Finset.mem_powersetCard.mp huc).2]⟩,
        Finset.mem_insert_self i u⟩
    · conv_lhs => rw [← Finset.insert_erase (Finset.mem_filter.mp ht).2]
      exact A.principalMinor_updateCol_single_insert_self (Finset.notMem_erase i t)
  rw [hbij, Finset.sum_filter_add_sum_filter_not, principalMinorSum_def]

/-- Off-diagonal standard-basis cancellation for `j ≠ i`:
`A.principalMinorSumCol k i (fun r ↦ A r j) + A.principalMinorSumCol (k + 1) i (Pi.single j 1) = 0`.
-/
theorem principalMinorSumCol_col_add_single_of_ne (A : Matrix ι ι R) (k : ℕ) {i j : ι}
    (hji : j ≠ i) :
    A.principalMinorSumCol k i (fun r ↦ A r j) +
        A.principalMinorSumCol (k + 1) i (Pi.single j 1) = 0 := by
  let U := (Finset.univ.powersetCard k).filter (i ∈ ·)
  let T := (Finset.univ.powersetCard (k + 1)).filter (i ∈ ·)
  rw [principalMinorSumCol_def, principalMinorSumWith_def, principalMinorSumCol_def,
    principalMinorSumWith_def]
  change ∑ u ∈ U, (A.updateCol i (fun r ↦ A r j)).principalMinor u +
      ∑ t ∈ T, (A.updateCol i (Pi.single j 1)).principalMinor t = 0
  rw [← Finset.sum_filter_add_sum_filter_not U (j ∉ ·),
    ← Finset.sum_filter_add_sum_filter_not T (j ∈ ·)]
  have hz₁ : ∑ u ∈ U.filter (fun u ↦ ¬ j ∉ u),
      (A.updateCol i (fun r ↦ A r j)).principalMinor u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hui, hju⟩
      exact A.principalMinor_updateCol_col_eq_zero_of_mem (Finset.mem_filter.mp hui).2
        (not_not.mp hju) hji
  have hz₂ : ∑ t ∈ T.filter (j ∉ ·), (A.updateCol i (Pi.single j 1)).principalMinor t = 0 :=
    Finset.sum_eq_zero fun t ht ↦
      A.principalMinor_updateCol_single_eq_zero_of_notMem
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2 (Finset.mem_filter.mp ht).2
  rw [hz₁, add_zero, hz₂, add_zero]
  have hbij : ∑ t ∈ T.filter (j ∈ ·), (A.updateCol i (Pi.single j 1)).principalMinor t =
      -∑ u ∈ U.filter (j ∉ ·), (A.updateCol i (fun r ↦ A r j)).principalMinor u := by
    rw [← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij (fun u _ ↦ insert j u) (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun t ht ↦ ?_) (fun u hu ↦ ?_)
    · rcases Finset.mem_filter.mp hu with ⟨hui, hju⟩
      rcases Finset.mem_filter.mp hui with ⟨huc, hiu⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem hju, (Finset.mem_powersetCard.mp huc).2]⟩,
        Finset.mem_insert_of_mem hiu⟩, Finset.mem_insert_self j u⟩
    · simpa [Finset.erase_insert (Finset.mem_filter.mp hu₁).2,
        Finset.erase_insert (Finset.mem_filter.mp hu₂).2] using congrArg (·.erase j) h
    · rcases Finset.mem_filter.mp ht with ⟨hti, hjt⟩
      rcases Finset.mem_filter.mp hti with ⟨htc, hit⟩
      refine ⟨t.erase j, ?_, Finset.insert_erase hjt⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem hjt, (Finset.mem_powersetCard.mp htc).2]; omega⟩,
        Finset.mem_erase.mpr ⟨hji.symm, hit⟩⟩, Finset.notMem_erase j t⟩
    · exact (A.principalMinor_updateCol_single_insert_eq_neg
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 (Finset.mem_filter.mp hu).2).symm
  rw [hbij, add_neg_cancel]

/-- **Principal minor column recurrence** (scalar form):
`A.principalMinorSumCol k i (A.mulVec v) + A.principalMinorSumCol (k + 1) i v =
A.principalMinorSum k * v i`. -/
theorem principalMinorSumCol_mulVec_add_succ (A : Matrix ι ι R) (k : ℕ) (i : ι) (v : ι → R) :
    A.principalMinorSumCol k i (A.mulVec v) + A.principalMinorSumCol (k + 1) i v =
      A.principalMinorSum k * v i := by
  have hAv : A.mulVec v = ∑ j : ι, v j • (fun r ↦ A r j) := by
    ext r; simp [mulVec, dotProduct, mul_comm (A r _)]
  rw [hAv, A.principalMinorSumCol_sum_smul, A.principalMinorSumCol_eq_sum_single (k + 1) i v,
    ← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  rw [Finset.sum_eq_single i]
  · rw [A.principalMinorSumCol_self_col_add_single_self k i, mul_comm]
  · intro j _ hji; rw [A.principalMinorSumCol_col_add_single_of_ne k hji, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Principal minor column recurrence** (vector form):
`A.principalMinorVecCol k (A.mulVec v) + A.principalMinorVecCol (k + 1) v =
A.principalMinorSum k • v`. -/
theorem principalMinorVecCol_mulVec_add_succ (A : Matrix ι ι R) (k : ℕ) (v : ι → R) :
    A.principalMinorVecCol k (A.mulVec v) + A.principalMinorVecCol (k + 1) v =
      A.principalMinorSum k • v := by
  ext i; exact A.principalMinorSumCol_mulVec_add_succ k i v

/-- **Principal minor column recurrence** (module-valued form):
`A.principalMinorSumModuleCol k i (fun r ↦ ∑ j : ι, A r j • w j) +
A.principalMinorSumModuleCol (k + 1) i w = A.principalMinorSum k • w i`. -/
theorem principalMinorSumModuleCol_mulVec_add_succ [AddCommGroup M] [Module R M]
    (A : Matrix ι ι R) (k : ℕ) (i : ι) (w : ι → M) :
    A.principalMinorSumModuleCol k i (fun r ↦ ∑ j : ι, A r j • w j) +
        A.principalMinorSumModuleCol (k + 1) i w =
      A.principalMinorSum k • w i := by
  have h1 :
      A.principalMinorSumModuleCol k i (fun r ↦ ∑ j : ι, A r j • w j) =
        ∑ j : ι, A.principalMinorSumCol k i (fun r ↦ A r j) • w j := by
    rw [principalMinorSumModuleCol_def]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, A.principalMinorSumCol_eq_sum_single k i (fun r ↦ A r j)]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ (A r j)
  rw [h1, principalMinorSumModuleCol_def, ← Finset.sum_add_distrib]
  have hterm (j : ι) :
      A.principalMinorSumCol k i (fun r ↦ A r j) • w j +
          A.principalMinorSumCol (k + 1) i (Pi.single j 1) • w j =
        (A.principalMinorSum k * (Pi.single j (1 : R) : ι → R) i) • w j := by
    rw [← add_smul]
    congr 1
    have h := A.principalMinorSumCol_mulVec_add_succ k i (Pi.single j 1)
    rw [mulVec_single_one] at h
    exact h
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Faddeev–Le Verrier column action**:
`(A.faddeevMatrix k).mulVec v = (-1 : R) ^ k • A.principalMinorVecCol (k + 1) v`. -/
theorem faddeevMatrix_mulVec (A : Matrix ι ι R) (k : ℕ) (v : ι → R) :
    (A.faddeevMatrix k).mulVec v = (-1 : R) ^ k • A.principalMinorVecCol (k + 1) v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [faddeevMatrix_succ_right, add_mulVec, ← mulVec_mulVec, ih (A.mulVec v), smul_mulVec,
      one_mulVec, coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]
    ext i
    have hrec := A.principalMinorSumCol_mulVec_add_succ (k + 1) i v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, principalMinorVecCol_apply, pow_succ]
    linear_combination (-1 : R) ^ k * hrec

/-- **Entrywise Faddeev–Le Verrier minor formula**:
`A.faddeevMatrix k i j = (-1 : R) ^ k * A.principalMinorSumCol (k + 1) i (Pi.single j 1)`. -/
theorem faddeevMatrix_apply_eq_neg_one_pow_mul_principalMinorSumCol (A : Matrix ι ι R)
    (k : ℕ) (i j : ι) :
    A.faddeevMatrix k i j =
      (-1 : R) ^ k * A.principalMinorSumCol (k + 1) i (Pi.single j 1) := by
  simpa [mulVec_single_one] using congrFun (A.faddeevMatrix_mulVec k (Pi.single j 1)) i

/-- **Module-valued Faddeev–Le Verrier column action**:
`∑ j : ι, A.faddeevMatrix k i j • w j = (-1 : R) ^ k • A.principalMinorSumModuleCol (k + 1) i w`.
-/
theorem faddeevMatrix_action_eq_neg_one_pow_smul_principalMinorSumModuleCol
    [AddCommGroup M] [Module R M] (A : Matrix ι ι R) (k : ℕ) (i : ι) (w : ι → M) :
    ∑ j : ι, A.faddeevMatrix k i j • w j =
      (-1 : R) ^ k • A.principalMinorSumModuleCol (k + 1) i w := by
  rw [principalMinorSumModuleCol_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [A.faddeevMatrix_apply_eq_neg_one_pow_mul_principalMinorSumCol k i j, mul_smul]

end RecurrenceAndFaddeevAction

/-! ### Non-vacuity `2 × 2` integral witness -/

section Witness

/-- Non-vacuity `2 × 2` integer witness on `A = ![![1, 2], ![3, 4]]` and `v = ![5, 7]`, explicitly
verifying nonzero `principalMinorSum`, `principalMinorVecCol`, and `faddeevMatrix_mulVec`. -/
theorem principalMinor_faddeevMatrix_fin_two_int_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 2], ![3, 4]]
    let v : Fin 2 → ℤ := ![5, 7]
    A.principalMinorSum 0 = 1 ∧
    A.principalMinorSum 1 = 5 ∧
    A.principalMinorSum 2 = -2 ∧
    A.principalMinorVecCol 1 v = ![5, 7] ∧
    A.principalMinorVecCol 2 v = ![6, -8] ∧
    A.faddeevMatrix 0 *ᵥ v = ![5, 7] ∧
    A.faddeevMatrix 1 *ᵥ v = ![-6, 8] ∧
    A.faddeevMatrix 1 *ᵥ v = (-1 : ℤ) ^ 1 • A.principalMinorVecCol 2 v := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 2], ![3, 4]]
  let v : Fin 2 → ℤ := ![5, 7]
  have hp0 : A.principalMinorSum 0 = 1 := principalMinorSum_zero A
  have hp1 : A.principalMinorSum 1 = 5 := by rw [principalMinorSum_one, trace_fin_two]; norm_num [A]
  have hp2 : A.principalMinorSum 2 = -2 := by
    have hcard := A.principalMinorSum_card
    rw [Fintype.card_fin, det_fin_two] at hcard; norm_num [A] at hcard; exact hcard
  have hv1 : A.principalMinorVecCol 1 v = ![5, 7] := principalMinorVecCol_one A v
  have hv2 : A.principalMinorVecCol 2 v = ![6, -8] := by
    ext i
    fin_cases i
    · have hc := A.principalMinorSumCol_card 0 v
      rw [Fintype.card_fin, det_fin_two] at hc
      rw [principalMinorVecCol_apply]; dsimp; rw [hc]; norm_num [A, v]
    · have hc := A.principalMinorSumCol_card 1 v
      rw [Fintype.card_fin, det_fin_two] at hc
      rw [principalMinorVecCol_apply]; dsimp; rw [hc]; norm_num [A, v]
  have hf0 : A.faddeevMatrix 0 *ᵥ v = ![5, 7] := by rw [faddeevMatrix_zero, one_mulVec]
  have hf1 : A.faddeevMatrix 1 *ᵥ v = ![-6, 8] := by
    rw [A.faddeevMatrix_mulVec 1 v, hv2]; ext i; fin_cases i <;> norm_num
  exact ⟨hp0, hp1, hp2, hv1, hv2, hf0, hf1, A.faddeevMatrix_mulVec 1 v⟩

end Witness

end Matrix
