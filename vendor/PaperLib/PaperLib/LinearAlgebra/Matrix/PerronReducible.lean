module

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Reducible Nonnegative Matrices: Communicating Classes, Basic Chains, Heights, and Decay

Graph decomposition and Perron–Frobenius theory for reducible nonnegative real matrices:
communicating classes and their irreducible principal submatrices, the real Perron root
`Matrix.perronRoot`, basic classes and class accessibility, acyclic basic chains, class and state
heights, state period least common multiples, Cesàro boundedness, unconditional subcritical
geometric decay via Gelfand's formula, and concrete `Fin 2` upper-triangular witnesses.

## Main declarations

* `Matrix.IsCommunicatingClass`, `Matrix.communicatingClass`, `Matrix.submatrixClass`,
  `Matrix.pow_submatrixClass_eq_of_isCommunicatingClass`, `Matrix.isIrreducible_submatrixClass`,
  `Matrix.matrixPeriod_submatrixClass_eq_statePeriod`.
* `Matrix.perronRoot`, `Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot`,
  `Matrix.perronRoot_eq_gelfandRadius`, `Matrix.perronRoot_eq_of_isIrreducible_mulVec`,
  `Matrix.perronRoot_submatrixClass_le`, `Matrix.perronRoot_lt_of_pow_rowSum_lt`,
  `Matrix.le_perronRoot_of_le_rowSum`.
* `Matrix.IsBasicClass`, `Matrix.ClassAccess`, `Matrix.HasBasicClassAccess`,
  `Matrix.hasBasicClassAccess_of_perronRoot_eq_one`, `Matrix.IsBasicChain`,
  `Matrix.IsBasicChain.nodup`, `Matrix.IsBasicChain.length_le_card`,
  `Matrix.basicClassHeight`, `Matrix.stateHeight`, `Matrix.statePeriodLcm`.
* `Matrix.IsCesaroBoundedMatrix`, `Matrix.IsIrreducible.isCesaroBoundedMatrix_of_perronRoot_eq_one`,
  `Matrix.exists_norm_pow_le_of_perronRoot_lt`.
* Concrete `Fin 2` witnesses: `Matrix.stateHeight_fin_two_jordan`,
  `Matrix.not_isCesaroBoundedMatrix_fin_two_jordan`, `Matrix.stateHeight_fin_two_id`,
  `Matrix.isCesaroBoundedMatrix_fin_two_id`, `Matrix.not_hasBasicClassAccess_fin_two_nilpotent`.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Topology
open Filter

namespace Matrix

/-! ### 1. Communicating classes and irreducible principal submatrices -/

section CommunicatingClasses

section Submatrix
variable {ι R : Type*}

/-- Principal submatrix of `A` restricted to the index subset `J`. -/
def submatrixClass (A : Matrix ι ι R) (J : Set ι) : Matrix J J R :=
  A.submatrix Subtype.val Subtype.val

theorem submatrixClass_def (A : Matrix ι ι R) (J : Set ι) :
    submatrixClass A J = A.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem submatrixClass_apply (A : Matrix ι ι R) (J : Set ι) (i j : J) :
    submatrixClass A J i j = A i.1 j.1 := rfl

end Submatrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

section Defs
variable [Semiring R] [PartialOrder R]

/-- A subset `J ⊆ ι` is a communicating class of `A` if it is nonempty, every pair of states in `J`
communicates, and no state in `J` communicates with a state outside `J`. -/
def IsCommunicatingClass (A : Matrix ι ι R) (J : Set ι) : Prop :=
  J.Nonempty ∧ (∀ i ∈ J, ∀ j ∈ J, Communicates A i j) ∧
    (∀ i ∈ J, ∀ k, k ∉ J → ¬ Communicates A i k)

theorem isCommunicatingClass_def (A : Matrix ι ι R) (J : Set ι) :
    IsCommunicatingClass A J ↔
      J.Nonempty ∧ (∀ i ∈ J, ∀ j ∈ J, Communicates A i j) ∧
        (∀ i ∈ J, ∀ k, k ∉ J → ¬ Communicates A i k) := Iff.rfl

/-- The set of all states communicating with `i` in `A`. -/
def communicatingClass (A : Matrix ι ι R) (i : ι) : Set ι :=
  {j : ι | Communicates A i j}

theorem communicatingClass_def (A : Matrix ι ι R) (i : ι) :
    communicatingClass A i = {j : ι | Communicates A i j} := rfl

@[simp, grind =]
theorem mem_communicatingClass_iff (A : Matrix ι ι R) (i j : ι) :
    j ∈ communicatingClass A i ↔ Communicates A i j := Iff.rfl

/-- Two communicating classes sharing a state are equal. -/
theorem IsCommunicatingClass.eq_of_mem_of_mem {A : Matrix ι ι R} {I J : Set ι}
    (hI : IsCommunicatingClass A I) (hJ : IsCommunicatingClass A J)
    {x : ι} (hxI : x ∈ I) (hxJ : x ∈ J) : I = J := by
  ext y
  constructor
  · intro hyI
    by_contra hyJ
    exact hJ.2.2 x hxJ y hyJ (hI.2.1 x hxI y hyI)
  · intro hyJ
    by_contra hyI
    exact hI.2.2 x hxI y hyI (hJ.2.1 x hxJ y hyJ)

/-- Distinct communicating classes are disjoint. -/
theorem IsCommunicatingClass.disjoint_of_ne {A : Matrix ι ι R} {I J : Set ι}
    (hI : IsCommunicatingClass A I) (hJ : IsCommunicatingClass A J)
    (hne : I ≠ J) : Disjoint I J := by
  rw [Set.disjoint_left]
  intro x hxI hxJ
  exact hne (hI.eq_of_mem_of_mem hJ hxI hxJ)

end Defs

section OrderedSemiring
variable [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- If `i` has positive-length self-access, then `communicatingClass A i` is a communicating
class. -/
theorem isCommunicatingClass_communicatingClass {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j)
    {i : ι} (hi : HasAccess A i i) : IsCommunicatingClass A (communicatingClass A i) := by
  refine ⟨⟨i, ⟨hi, hi⟩⟩, fun a ha b hb ↦ ha.symm.trans hA hb, fun a ha k hk hak ↦ ?_⟩
  exact hk (ha.trans hA hak)

/-- Any communicating class containing `i` equals `communicatingClass A i`. -/
theorem IsCommunicatingClass.eq_communicatingClass {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} (hJ : IsCommunicatingClass A J) {i : ι} (hi : i ∈ J) :
    J = communicatingClass A i :=
  hJ.eq_of_mem_of_mem (isCommunicatingClass_communicatingClass hA (hJ.2.1 i hi i hi).1)
    hi (hJ.2.1 i hi i hi)

/-- Powers of any principal submatrix of a nonnegative matrix are entrywise bounded by the powers
of the ambient matrix. -/
theorem pow_submatrixClass_le_of_nonneg {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) (J : Set ι)
    [Fintype J] (k : ℕ) (i j : J) : ((submatrixClass A J) ^ k) i j ≤ (A ^ k) i.1 j.1 := by
  induction k generalizing i j with
  | zero =>
    by_cases h : i = j
    · subst h; simp
    · have h' : i.1 ≠ j.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, h']
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hnn : ∀ l : ι, 0 ≤ (A ^ k) i.1 l * A l j.1 := fun l ↦
      mul_nonneg (pow_apply_nonneg hA k i.1 l) (hA l j.1)
    calc ∑ l : J, ((submatrixClass A J) ^ k) i l * submatrixClass A J l j
        ≤ ∑ l : J, (A ^ k) i.1 l.1 * A l.1 j.1 :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (ih i l) (hA l.1 j.1)
      _ = ∑ l ∈ Finset.univ.map ⟨Subtype.val, Subtype.coe_injective⟩, (A ^ k) i.1 l * A l j.1 := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ l : ι, (A ^ k) i.1 l * A l j.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ ↦ hnn l)

/-- Powers of the principal submatrix on a communicating class agree entrywise with the ambient
matrix powers. -/
theorem pow_submatrixClass_eq_of_isCommunicatingClass {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} (hJ : IsCommunicatingClass A J) [Fintype J] (k : ℕ) (i j : J) :
    ((submatrixClass A J) ^ k) i j = (A ^ k) i.1 j.1 := by
  induction k generalizing i j with
  | zero =>
    by_cases h : i = j
    · subst h; simp
    · have h' : i.1 ≠ j.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, h']
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hzero : ∀ l : ι, l ∉ J → (A ^ k) i.1 l * A l j.1 = 0 := fun l hl ↦ by
      have hnn1 : 0 ≤ (A ^ k) i.1 l := pow_apply_nonneg hA k i.1 l
      have hnn2 : 0 ≤ A l j.1 := hA l j.1
      by_contra hne
      have hpos1 : 0 < (A ^ k) i.1 l := lt_of_le_of_ne hnn1 fun h0 ↦ hne (by rw [← h0, zero_mul])
      have hpos2 : 0 < A l j.1 := lt_of_le_of_ne hnn2 fun h0 ↦ hne (by rw [← h0, mul_zero])
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · by_cases heq : i.1 = l
        · exact hl (heq ▸ i.2)
        · simp [heq] at hpos1
      · have hil : HasAccess A i.1 l := ⟨k, hk, hpos1⟩
        have hlj : HasAccess A l j.1 := hasAccess_of_pos hpos2
        have hli : HasAccess A l i.1 := hlj.trans hA (hJ.2.1 j.1 j.2 i.1 i.2).1
        exact hJ.2.2 i.1 i.2 l hl ⟨hil, hli⟩
    have hmap : ∑ l : J, ((submatrixClass A J) ^ k) i l * submatrixClass A J l j =
        ∑ l ∈ (Finset.univ : Finset J).map ⟨Subtype.val, Subtype.coe_injective⟩,
          (A ^ k) i.1 l * A l j.1 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [ih i l, submatrixClass_apply]; rfl
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    refine hzero l fun hlJ ↦ hl ?_
    exact Finset.mem_map.mpr ⟨(⟨l, hlJ⟩ : J), Finset.mem_univ _, rfl⟩

end OrderedSemiring

section OrderedRing
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The principal submatrix on a communicating class of a nonnegative matrix is irreducible. -/
theorem isIrreducible_submatrixClass {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} (hJ : IsCommunicatingClass A J) :
    (submatrixClass A J).IsIrreducible := by
  classical
  have _ : Fintype J := Fintype.ofFinite J
  have hnn : ∀ i j : J, 0 ≤ submatrixClass A J i j := fun i j ↦ hA i.1 j.1
  rw [isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  obtain ⟨m, hm1, hm⟩ := (hJ.2.1 i.1 i.2 j.1 j.2).1
  refine ⟨m, hm1, ?_⟩
  rwa [pow_submatrixClass_eq_of_isCommunicatingClass hA hJ m i j]

/-- The matrix period of the principal submatrix on a communicating class `J` equals the state
period of every member of `J`. -/
theorem matrixPeriod_submatrixClass_eq_statePeriod {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} (hJ : IsCommunicatingClass A J) [Fintype J] {i : ι} (hi : i ∈ J) :
    matrixPeriod (submatrixClass A J) = statePeriod A i := by
  have hirr := isIrreducible_submatrixClass hA hJ
  rw [matrixPeriod_eq_statePeriod hirr ⟨i, hi⟩, statePeriod_def, statePeriod_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq,
    pow_submatrixClass_eq_of_isCommunicatingClass hA hJ k ⟨i, hi⟩ ⟨i, hi⟩]

end OrderedRing

end CommunicatingClasses

/-! ### 2. The real Perron root, Gelfand radius, and row-sum bounds -/

section PerronRoot

variable {ι : Type*} [Fintype ι]

/-- The real Perron root (spectral radius) of a real square matrix `A`, defined as the real value
of the complex spectral radius `spectralRadius ℂ (A.map Complex.ofReal)`. -/
noncomputable def perronRoot (A : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofReal)).toReal

theorem perronRoot_def (A : Matrix ι ι ℝ) :
    perronRoot A = (spectralRadius ℂ (A.map Complex.ofReal)).toReal := rfl

/-- The real Perron root of any real square matrix is nonnegative. -/
theorem perronRoot_nonneg (A : Matrix ι ι ℝ) : 0 ≤ perronRoot A :=
  ENNReal.toReal_nonneg

private theorem map_ofReal_pow [DecidableEq ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

/-- The complex spectral radius of a real matrix is finite and equals
`ENNReal.ofReal (perronRoot A)`. -/
theorem spectralRadius_map_ofReal_eq_ofReal_perronRoot (A : Matrix ι ι ℝ) :
    ENNReal.ofReal (perronRoot A) = spectralRadius ℂ (A.map Complex.ofReal) := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec := spectrum.spectralRadius_eq_gelfandRadius (A.map Complex.ofReal)
  rw [perronRoot_def, hspec, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]

/-- Under the `L^∞` operator norm on `Matrix ι ι ℂ`, `perronRoot A` coincides with the Gelfand
radius of `A.map Complex.ofReal`. -/
theorem perronRoot_eq_gelfandRadius [DecidableEq ι] (A : Matrix ι ι ℝ) :
    let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    perronRoot A = gelfandRadius (A.map Complex.ofReal) := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_def, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]

/-- For an irreducible real matrix with a strictly positive eigenvector `u` for `r ≥ 0`, the Perron
root equals `r`. -/
theorem perronRoot_eq_of_isIrreducible_mulVec [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {r : ℝ} (hr : 0 ≤ r) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hAu : A *ᵥ u = r • u) : perronRoot A = r := by
  rw [perronRoot_def, spectralRadius_eq_perronRoot hA hu hAu, ENNReal.toReal_ofReal hr]

/-- Every irreducible real matrix on a nonempty index type has strictly positive Perron root. -/
theorem perronRoot_pos_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < perronRoot A := by
  obtain ⟨r, hr, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
  rwa [perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu]

/-- The Perron root of any principal submatrix of a nonnegative matrix is bounded above by the
Perron root of the ambient matrix. -/
theorem perronRoot_submatrixClass_le {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (J : Set ι) [Fintype J] : perronRoot (submatrixClass A J) ≤ perronRoot A := by
  classical
  let _ : NormedRing (Matrix J J ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  refine gelfandRadius_le_of_norm_pow_le 1 fun k ↦ ?_
  rw [one_mul, map_ofReal_pow, map_ofReal_pow, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def,
    NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun x : ι ↦
    ∑ j : ι, ‖((A ^ k).map Complex.ofReal) x j‖₊) (Finset.mem_univ i.1))
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum]
  have hnnA (l : ι) : 0 ≤ (A ^ k) i.1 l := pow_apply_nonneg hA k i.1 l
  have hnnJ (l : J) : 0 ≤ ((submatrixClass A J) ^ k) i l :=
    pow_apply_nonneg (A := submatrixClass A J) (fun a b ↦ hA a.1 b.1) k i l
  calc ∑ j : J, (‖(((submatrixClass A J) ^ k).map Complex.ofReal) i j‖₊ : ℝ)
      = ∑ j : J, ((submatrixClass A J) ^ k) i j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hnnJ j)]
    _ ≤ ∑ j : J, (A ^ k) i.1 j.1 :=
        Finset.sum_le_sum fun j _ ↦ pow_submatrixClass_le_of_nonneg hA J k i j
    _ = ∑ j ∈ Finset.univ.map ⟨Subtype.val, Subtype.coe_injective⟩, (A ^ k) i.1 j := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ j : ι, (A ^ k) i.1 j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ ↦ hnnA l)
    _ = ∑ j : ι, (‖((A ^ k).map Complex.ofReal) i.1 j‖₊ : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hnnA j)]

/-- If all row sums of `A ^ n` (`n > 0`) are strictly less than `M`, then `(perronRoot A) ^ n < M`.
-/
theorem perronRoot_lt_of_pow_rowSum_lt [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {n : ℕ} (hn : 0 < n) {M : ℝ} (hrow : ∀ i, ∑ j, (A ^ n) i j < M) :
    perronRoot A ^ n < M := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  have hle : gelfandRadius (A.map Complex.ofReal) ^ n ≤ ‖(A.map Complex.ofReal) ^ n‖ :=
    gelfandRadius_pow_le_norm_pow _ hn.ne'
  refine hle.trans_lt ?_
  rw [map_ofReal_pow, Matrix.linfty_opNorm_def]
  have hM : 0 < M := lt_of_le_of_lt
    (Finset.sum_nonneg fun j _ ↦ pow_apply_nonneg hA n (Classical.arbitrary ι) j)
    (hrow (Classical.arbitrary ι))
  let Mnn : ℝ≥0 := ⟨M, hM.le⟩
  have hMpos : (0 : ℝ≥0) < Mnn := NNReal.coe_pos.mp hM
  change ((Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖((A ^ n).map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ) <
    (Mnn : ℝ)
  rw [NNReal.coe_lt_coe, Finset.sup_lt_iff hMpos]
  intro i _
  rw [← NNReal.coe_lt_coe, NNReal.coe_sum]
  have heq : ∑ j, (‖((A ^ n).map Complex.ofReal) i j‖₊ : ℝ) = ∑ j, (A ^ n) i j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
        Real.norm_of_nonneg (pow_apply_nonneg hA n i j)]
  rw [heq]
  exact hrow i

/-- If every row sum of a nonnegative matrix `A` is at least `c ≥ 0`, then `c ≤ perronRoot A`. -/
theorem le_perronRoot_of_le_rowSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {c : ℝ} (hc : 0 ≤ c) (hrow : ∀ i, c ≤ ∑ j, A i j) : c ≤ perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius]
  have hpow : ∀ k : ℕ, ∀ i : ι, c ^ k ≤ ∑ j, (A ^ k) i j := by
    intro k
    induction k with
    | zero => intro i; simp [Matrix.one_apply]
    | succ k ih =>
      intro i
      rw [pow_succ']
      calc c * c ^ k ≤ (∑ l, A i l) * c ^ k := mul_le_mul_of_nonneg_right (hrow i) (by positivity)
        _ = ∑ l, A i l * c ^ k := Finset.sum_mul _ _ _
        _ ≤ ∑ l, A i l * ∑ j, (A ^ k) l j :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih l) (hA i l)
        _ = ∑ l, ∑ j, A i l * (A ^ k) l j :=
            Finset.sum_congr rfl fun l _ ↦ Finset.mul_sum _ _ _
        _ = ∑ j, ∑ l, A i l * (A ^ k) l j := Finset.sum_comm
        _ = ∑ j, (A ^ (k + 1)) i j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', Matrix.mul_apply]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnorm (k : ℕ) : c ^ k ≤ ‖(A.map Complex.ofReal) ^ k‖ := by
    rw [map_ofReal_pow, Matrix.linfty_opNorm_def]
    have hsum : ∑ j, (‖((A ^ k).map Complex.ofReal) i₀ j‖₊ : ℝ) = ∑ j, (A ^ k) i₀ j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
          Real.norm_of_nonneg (pow_apply_nonneg hA k i₀ j)]
    have hle_sup : (∑ j, ‖((A ^ k).map Complex.ofReal) i₀ j‖₊) ≤
        Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖((A ^ k).map Complex.ofReal) i j‖₊ :=
      Finset.le_sup (f := fun i : ι ↦ ∑ j : ι, ‖((A ^ k).map Complex.ofReal) i j‖₊)
        (Finset.mem_univ i₀)
    calc c ^ k ≤ ∑ j, (A ^ k) i₀ j := hpow k i₀
      _ = ((∑ j, ‖((A ^ k).map Complex.ofReal) i₀ j‖₊ : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sum, hsum]
      _ ≤ _ := NNReal.coe_le_coe.mpr hle_sup
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_gelfandRadius (A.map Complex.ofReal)) ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  calc c = (c ^ k) ^ (k : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hc hk).symm
    _ ≤ ‖(A.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) (hnorm k) (by positivity)

end PerronRoot

/-! ### 3. Basic classes, class access, basic chains, heights, and period LCM -/

section BasicClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subset `J ⊆ ι` is a basic class of `A` if it is a communicating class whose principal
submatrix has Perron root equal to `perronRoot A`. -/
def IsBasicClass (A : Matrix ι ι ℝ) (J : Set ι) : Prop :=
  IsCommunicatingClass A J ∧ ∀ [Fintype J], perronRoot (submatrixClass A J) = perronRoot A

theorem isBasicClass_def (A : Matrix ι ι ℝ) (J : Set ι) :
    IsBasicClass A J ↔
      IsCommunicatingClass A J ∧
        ∀ [Fintype J], perronRoot (submatrixClass A J) = perronRoot A := Iff.rfl

/-- Given a `[Fintype J]` instance, `J` is a basic class of `A` iff it is a communicating class
whose principal submatrix has Perron root equal to `perronRoot A`. -/
theorem isBasicClass_iff_of_fintype (A : Matrix ι ι ℝ) (J : Set ι) [Fintype J] :
    IsBasicClass A J ↔
      IsCommunicatingClass A J ∧ perronRoot (submatrixClass A J) = perronRoot A := by
  constructor
  · exact fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro inst
    convert h2

/-- Class `I` accesses class `J` in `A` if some state in `I` has positive-length access to some
state in `J`. -/
def ClassAccess (A : Matrix ι ι ℝ) (I J : Set ι) : Prop :=
  ∃ i ∈ I, ∃ j ∈ J, HasAccess A i j

theorem classAccess_def (A : Matrix ι ι ℝ) (I J : Set ι) :
    ClassAccess A I J ↔ ∃ i ∈ I, ∃ j ∈ J, HasAccess A i j := Iff.rfl

/-- Between communicating classes of a nonnegative matrix, class access holds iff every state in
`I` accesses every state in `J`. -/
theorem classAccess_iff_forall_of_isCommunicatingClass {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {I J : Set ι} (hI : IsCommunicatingClass A I)
    (hJ : IsCommunicatingClass A J) :
    ClassAccess A I J ↔ ∀ i ∈ I, ∀ j ∈ J, HasAccess A i j := by
  constructor
  · rintro ⟨i₀, hi₀, j₀, hj₀, hacc⟩ i hi j hj
    exact ((hI.2.1 i hi i₀ hi₀).1.trans hA hacc).trans hA (hJ.2.1 j₀ hj₀ j hj).1
  · intro h
    obtain ⟨i₀, hi₀⟩ := hI.1
    obtain ⟨j₀, hj₀⟩ := hJ.1
    exact ⟨i₀, hi₀, j₀, hj₀, h i₀ hi₀ j₀ hj₀⟩

/-- Class access is transitive through a communicating class. -/
theorem ClassAccess.trans_of_isCommunicatingClass {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {I K J : Set ι} (hK : IsCommunicatingClass A K)
    (hIK : ClassAccess A I K) (hKJ : ClassAccess A K J) : ClassAccess A I J := by
  obtain ⟨i, hi, k₁, hk₁, hik⟩ := hIK
  obtain ⟨k₂, hk₂, j, hj, hkj⟩ := hKJ
  exact ⟨i, hi, j, hj, (hik.trans hA (hK.2.1 k₁ hk₁ k₂ hk₂).1).trans hA hkj⟩

/-- Class access is antisymmetric on communicating classes of a nonnegative matrix. -/
theorem ClassAccess.eq_of_isCommunicatingClass {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {I J : Set ι} (hI : IsCommunicatingClass A I) (hJ : IsCommunicatingClass A J)
    (hIJ : ClassAccess A I J) (hJI : ClassAccess A J I) : I = J := by
  obtain ⟨i, hi, j, hj, hij⟩ := hIJ
  have hji : HasAccess A j i :=
    (classAccess_iff_forall_of_isCommunicatingClass hA hJ hI).mp hJI j hj i hi
  by_contra hne
  have hnotmem : j ∉ I := fun hjI ↦ hne (hI.eq_of_mem_of_mem hJ hjI hj)
  exact hI.2.2 i hi j hnotmem ⟨hij, hji⟩

/-- State `j` has basic-class access in `A` if it accesses some state of some basic class. -/
def HasBasicClassAccess (A : Matrix ι ι ℝ) (j : ι) : Prop :=
  ∃ J : Set ι, IsBasicClass A J ∧ ∃ i ∈ J, HasAccess A j i

theorem hasBasicClassAccess_def (A : Matrix ι ι ℝ) (j : ι) :
    HasBasicClassAccess A j ↔ ∃ J : Set ι, IsBasicClass A J ∧ ∃ i ∈ J, HasAccess A j i := Iff.rfl

private theorem exists_terminal_communicatingClass {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (j : ι) :
    ∃ x : ι, HasAccess A j x ∧ HasAccess A x x ∧ ∀ z : ι, HasAccess A x z → HasAccess A z x := by
  classical
  let reach : ι → Finset ι := fun k ↦ Finset.univ.filter fun l ↦ l = k ∨ HasAccess A k l
  have hmem (k l : ι) : l ∈ reach k ↔ l = k ∨ HasAccess A k l := by simp [reach]
  obtain ⟨x, hx, hmin⟩ :=
    Finset.exists_min_image (reach j) (fun k ↦ (reach k).card) ⟨j, (hmem j j).mpr (Or.inl rfl)⟩
  have hret : ∀ z : ι, HasAccess A x z → HasAccess A z x := fun z hxz ↦ by
    have hzS : z ∈ reach j := (hmem j z).mpr <| by
      rcases (hmem j x).mp hx with rfl | hjx
      · exact Or.inr hxz
      · exact Or.inr (hjx.trans hA hxz)
    have hsub : reach z ⊆ reach x := fun w hw ↦ (hmem x w).mpr <| by
      rcases (hmem z w).mp hw with rfl | hzw
      · exact Or.inr hxz
      · exact Or.inr (hxz.trans hA hzw)
    have heq : reach z = reach x := Finset.eq_of_subset_of_card_le hsub (hmin z hzS)
    have hback : x ∈ reach z := by rw [heq]; exact (hmem x x).mpr (Or.inl rfl)
    rcases (hmem z x).mp hback with rfl | hzx
    · exact hxz
    · exact hzx
  obtain ⟨z₀, hz₀⟩ := hrow x
  have hxx : HasAccess A x x := (hasAccess_of_pos hz₀).trans hA (hret z₀ (hasAccess_of_pos hz₀))
  have hjx : HasAccess A j x := by
    rcases (hmem j x).mp hx with rfl | hjx'
    · exact hxx
    · exact hjx'
  exact ⟨x, hjx, hxx, hret⟩

private theorem isBasicClass_of_rowSum_ge_one {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : perronRoot A = 1) {J : Set ι} [Fintype J] [Nonempty J]
    (hJ : IsCommunicatingClass A J)
    (hrowJ : ∀ a : J, 1 ≤ ∑ b : J, submatrixClass A J a b) : IsBasicClass A J := by
  have hge1 : 1 ≤ perronRoot (submatrixClass A J) :=
    le_perronRoot_of_le_rowSum (A := submatrixClass A J) (fun a b ↦ hA a.1 b.1) zero_le_one hrowJ
  have hle1 : perronRoot (submatrixClass A J) ≤ 1 :=
    (perronRoot_submatrixClass_le hA J).trans_eq hρ
  exact (isBasicClass_iff_of_fintype A J).mpr ⟨hJ, (le_antisymm hle1 hge1).trans hρ.symm⟩

/-- If `A` is nonnegative with Perron root `1`, entries in `{0} ∪ [1, ∞)`, and no zero rows, then
every state accesses a basic class (namely a terminal closed communicating class). -/
theorem hasBasicClassAccess_of_perronRoot_eq_one {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : perronRoot A = 1) (hrow : ∀ i, ∃ j, 0 < A i j)
    (h01 : ∀ i j, A i j = 0 ∨ 1 ≤ A i j) (j : ι) : HasBasicClassAccess A j := by
  obtain ⟨x, hjx, hxx, hret⟩ := exists_terminal_communicatingClass hA hrow j
  have hJ : IsCommunicatingClass A (communicatingClass A x) :=
    isCommunicatingClass_communicatingClass hA hxx
  have hxJ : x ∈ communicatingClass A x := ⟨hxx, hxx⟩
  have hclosed : ∀ a ∈ communicatingClass A x, ∀ b : ι, 0 < A a b →
      b ∈ communicatingClass A x := fun a ha b hab ↦ by
    have hxb : HasAccess A x b := ha.1.trans hA (hasAccess_of_pos hab)
    exact ⟨hxb, hret b hxb⟩
  have _ : Nonempty (communicatingClass A x) := ⟨⟨x, hxJ⟩⟩
  have _ : Fintype (communicatingClass A x) := Fintype.ofFinite _
  have hrowJ : ∀ a : communicatingClass A x,
      1 ≤ ∑ b : communicatingClass A x, submatrixClass A (communicatingClass A x) a b := fun a ↦ by
    obtain ⟨b, hab⟩ := hrow a.1
    have hbJ : b ∈ communicatingClass A x := hclosed a.1 a.2 b hab
    have h1 : 1 ≤ submatrixClass A (communicatingClass A x) a ⟨b, hbJ⟩ :=
      (h01 a.1 b).resolve_left hab.ne'
    exact h1.trans (Finset.single_le_sum (fun c _ ↦ hA a.1 c.1)
      (Finset.mem_univ (⟨b, hbJ⟩ : communicatingClass A x)))
  exact ⟨communicatingClass A x, isBasicClass_of_rowSum_ge_one hA hρ hJ hrowJ, x, hxJ, hjx⟩

/-- A strictly acyclic chain of basic classes: a nonempty list of basic classes such that each
consecutive pair `(I, J)` satisfies `I ≠ J` and `ClassAccess A I J`. -/
def IsBasicChain (A : Matrix ι ι ℝ) (L : List (Set ι)) : Prop :=
  L ≠ [] ∧ (∀ J ∈ L, IsBasicClass A J) ∧ L.IsChain (fun I J ↦ I ≠ J ∧ ClassAccess A I J)

theorem isBasicChain_def (A : Matrix ι ι ℝ) (L : List (Set ι)) :
    IsBasicChain A L ↔
      L ≠ [] ∧ (∀ J ∈ L, IsBasicClass A J) ∧
        L.IsChain (fun I J ↦ I ≠ J ∧ ClassAccess A I J) := Iff.rfl

private theorem classAccess_of_isBasicChain_lt {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {L : List (Set ι)} (hL : IsBasicChain A L) {a b : ℕ} (hab : a < b) (hb : b < L.length) :
    ClassAccess A L[a] L[b] := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hrel : L[b] ≠ L[b + 1] ∧ ClassAccess A L[b] L[b + 1] :=
      (List.isChain_iff_getElem.mp hL.2.2) b (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact (ih hlt (by omega)).trans_of_isCommunicatingClass hA
        (hL.2.1 L[b] (List.getElem_mem (by omega))).1 hrel.2
    · exact hrel.2

/-- Every basic chain of a nonnegative matrix has no repeated classes. -/
theorem IsBasicChain.nodup {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {L : List (Set ι)} (hL : IsBasicChain A L) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  apply Fin.ext
  change a = b
  change L[a] = L[b] at heq
  by_contra hne
  wlog hab : a < b generalizing a b ha hb
  · exact this b hb a ha heq.symm (Ne.symm hne) (by omega)
  have h1 : ClassAccess A L[a] L[a + 1] :=
    ((List.isChain_iff_getElem.mp hL.2.2) a (by omega)).2
  have hne1 : L[a] ≠ L[a + 1] :=
    ((List.isChain_iff_getElem.mp hL.2.2) a (by omega)).1
  have h2 : ClassAccess A L[a + 1] L[a] := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hab) with hlt | heq'
    · rw [heq]; exact classAccess_of_isBasicChain_lt hA hL hlt hb
    · exact absurd (heq'.symm ▸ heq) hne1
  exact hne1 (h1.eq_of_isCommunicatingClass hA
    (hL.2.1 L[a] (List.getElem_mem ha)).1 (hL.2.1 L[a + 1] (List.getElem_mem (by omega))).1 h2)

/-- Every basic chain of a nonnegative matrix has length at most `Fintype.card ι`. -/
theorem IsBasicChain.length_le_card {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {L : List (Set ι)} (hL : IsBasicChain A L) : L.length ≤ Fintype.card ι := by
  have hrep : ∀ k : Fin L.length, ∃ x : ι, x ∈ L[k.1] := fun k ↦
    (hL.2.1 L[k.1] (List.getElem_mem k.2)).1.1
  choose f hf using hrep
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hnodup := List.nodup_iff_injective_getElem.mp (hL.nodup hA)
    have hcl : L[a.1] = L[b.1] :=
      (hL.2.1 L[a.1] (List.getElem_mem a.2)).1.eq_of_mem_of_mem
        (hL.2.1 L[b.1] (List.getElem_mem b.2)).1 (hf a) (hab ▸ hf b)
    exact hnodup hcl
  simpa using Fintype.card_le_of_injective f hinj

/-- The height of a basic class `J`: the maximum number of strict transitions (`L.length - 1`) in a
basic chain starting at `J`. -/
noncomputable def basicClassHeight (A : Matrix ι ι ℝ) (J : Set ι) : ℕ :=
  sSup {m : ℕ | ∃ L : List (Set ι), IsBasicChain A L ∧ L.head? = some J ∧ L.length = m + 1}

theorem basicClassHeight_def (A : Matrix ι ι ℝ) (J : Set ι) :
    basicClassHeight A J =
      sSup {m : ℕ | ∃ L : List (Set ι), IsBasicChain A L ∧ L.head? = some J ∧ L.length = m + 1} :=
  rfl

private theorem bddAbove_basicClassHeight_set {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (J : Set ι) :
    BddAbove
      {m : ℕ | ∃ L : List (Set ι), IsBasicChain A L ∧ L.head? = some J ∧ L.length = m + 1} :=
  ⟨Fintype.card ι, fun _ ⟨L, hL, _, hlen⟩ ↦ by
    have := hL.length_le_card hA; omega⟩

/-- Every basic chain starting at `J` gives a lower bound `L.length - 1 ≤ basicClassHeight A J`. -/
theorem le_basicClassHeight_of_isBasicChain {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} {L : List (Set ι)} (hL : IsBasicChain A L) (hhead : L.head? = some J) :
    L.length - 1 ≤ basicClassHeight A J := by
  have hpos : 1 ≤ L.length := List.length_pos_iff.mpr hL.1
  exact le_csSup (bddAbove_basicClassHeight_set hA J) ⟨L, hL, hhead, by omega⟩

/-- Every basic class attains its height on some basic chain starting at it. -/
theorem exists_isBasicChain_basicClassHeight {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} (hJ : IsBasicClass A J) :
    ∃ L : List (Set ι), IsBasicChain A L ∧ L.head? = some J ∧
      L.length = basicClassHeight A J + 1 := by
  set S := {m : ℕ | ∃ L : List (Set ι), IsBasicChain A L ∧ L.head? = some J ∧ L.length = m + 1}
  have hne : S.Nonempty := ⟨0, [J], ⟨List.cons_ne_nil _ _, by simpa using hJ,
    List.isChain_singleton J⟩, rfl, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_basicClassHeight_set hA J)

/-- Strict class access between basic classes strictly decreases `basicClassHeight`. -/
theorem basicClassHeight_lt_of_classAccess {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {I J : Set ι} (hI : IsBasicClass A I) (hJ : IsBasicClass A J) (hne : I ≠ J)
    (hacc : ClassAccess A I J) : basicClassHeight A J < basicClassHeight A I := by
  obtain ⟨L, hL, hhead, hlen⟩ := exists_isBasicChain_basicClassHeight hA hJ
  have hcons : IsBasicChain A (I :: L) := by
    refine ⟨List.cons_ne_nil _ _, fun K hK ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hK with rfl | hKL
      · exact hI
      · exact hL.2.1 K hKL
    · cases L with
      | nil => exact absurd rfl hL.1
      | cons K L' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact List.isChain_cons_cons.mpr ⟨⟨hne, hacc⟩, hL.2.2⟩
  have hle := le_basicClassHeight_of_isBasicChain hA hcons rfl
  simp only [List.length_cons] at hle
  omega

/-- The height of a state `j`: the maximum height of a basic class accessible from `j` (and `0` if
`j` accesses no basic class). -/
noncomputable def stateHeight (A : Matrix ι ι ℝ) (j : ι) : ℕ :=
  sSup {m : ℕ | ∃ J : Set ι, IsBasicClass A J ∧ (∃ i ∈ J, HasAccess A j i) ∧
    basicClassHeight A J = m}

theorem stateHeight_def (A : Matrix ι ι ℝ) (j : ι) :
    stateHeight A j =
      sSup {m : ℕ | ∃ J : Set ι, IsBasicClass A J ∧ (∃ i ∈ J, HasAccess A j i) ∧
        basicClassHeight A J = m} := rfl

private theorem bddAbove_stateHeight_set {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (j : ι) :
    BddAbove {m : ℕ | ∃ J : Set ι, IsBasicClass A J ∧ (∃ i ∈ J, HasAccess A j i) ∧
      basicClassHeight A J = m} :=
  ⟨Fintype.card ι, fun m ⟨J, hJ, _, hm⟩ ↦ by
    obtain ⟨L, hL, _, hlen⟩ := exists_isBasicChain_basicClassHeight hA hJ
    have := hL.length_le_card hA; omega⟩

/-- If state `j` accesses a state `i` in a basic class `J`, then `basicClassHeight A J` is at
most `stateHeight A j`. -/
theorem basicClassHeight_le_stateHeight {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} (hJ : IsBasicClass A J) {j i : ι} (hi : i ∈ J) (hacc : HasAccess A j i) :
    basicClassHeight A J ≤ stateHeight A j :=
  le_csSup (bddAbove_stateHeight_set hA j) ⟨J, hJ, ⟨i, hi, hacc⟩, rfl⟩

/-- The state height of any member of a basic class `J` equals `basicClassHeight A J`. -/
theorem stateHeight_eq_basicClassHeight_of_mem {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} (hJ : IsBasicClass A J) {j : ι} (hj : j ∈ J) :
    stateHeight A j = basicClassHeight A J := by
  refine le_antisymm ?_ (basicClassHeight_le_stateHeight hA hJ hj (hJ.1.2.1 j hj j hj).1)
  refine csSup_le ⟨basicClassHeight A J, J, hJ, ⟨j, hj, (hJ.1.2.1 j hj j hj).1⟩, rfl⟩ ?_
  rintro m ⟨K, hK, ⟨k, hk, hjk⟩, rfl⟩
  by_cases hEq : J = K
  · subst hEq; exact le_rfl
  · exact (basicClassHeight_lt_of_classAccess hA hJ hK hEq ⟨j, hj, k, hk, hjk⟩).le

/-- The state height of any state in a nonempty nonnegative matrix is strictly less than
`Fintype.card ι`. -/
theorem stateHeight_lt_card [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (j : ι) :
    stateHeight A j < Fintype.card ι := by
  by_cases hne : {m : ℕ | ∃ J : Set ι, IsBasicClass A J ∧ (∃ i ∈ J, HasAccess A j i) ∧
      basicClassHeight A J = m}.Nonempty
  · obtain ⟨J, hJ, _, hm⟩ := Nat.sSup_mem hne (bddAbove_stateHeight_set hA j)
    obtain ⟨L, hL, _, hlen⟩ := exists_isBasicChain_basicClassHeight hA hJ
    have hcard := hL.length_le_card hA
    rw [stateHeight_def, ← hm]
    omega
  · rw [stateHeight_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Fintype.card_pos

/-- The least common multiple of the periods of all basic classes accessible from state `j`. -/
noncomputable def statePeriodLcm (A : Matrix ι ι ℝ) (j : ι) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : ι ↦
    HasAccess A j x ∧ IsBasicClass A (communicatingClass A x)).lcm (fun x ↦ statePeriod A x)

theorem statePeriodLcm_def (A : Matrix ι ι ℝ) (j : ι) :
    statePeriodLcm A j = by
      classical
      exact (Finset.univ.filter fun x : ι ↦
        HasAccess A j x ∧ IsBasicClass A (communicatingClass A x)).lcm
          (fun x ↦ statePeriod A x) := rfl

/-- The period of any basic class accessible from `j` divides `statePeriodLcm A j`. -/
theorem matrixPeriod_dvd_statePeriodLcm {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {J : Set ι} (hJ : IsBasicClass A J) [Fintype J] {j x : ι} (hx : x ∈ J)
    (hacc : HasAccess A j x) : matrixPeriod (submatrixClass A J) ∣ statePeriodLcm A j := by
  classical
  rw [matrixPeriod_submatrixClass_eq_statePeriod hA hJ.1 hx, statePeriodLcm_def]
  refine Finset.dvd_lcm ?_
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ x, hacc, hJ.1.eq_communicatingClass hA hx ▸ hJ⟩

/-- Characterization of `statePeriodLcm A j` as the least common multiple of the periods of all
basic classes accessible from `j`. -/
theorem statePeriodLcm_dvd_iff {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (j : ι) (d : ℕ) :
    statePeriodLcm A j ∣ d ↔
      ∀ J : Set ι, IsBasicClass A J → (∃ x ∈ J, HasAccess A j x) →
        ∀ [Fintype J], matrixPeriod (submatrixClass A J) ∣ d := by
  classical
  constructor
  · intro hd J hJ ⟨x, hx, hacc⟩ _
    exact (matrixPeriod_dvd_statePeriodLcm hA hJ hx hacc).trans hd
  · intro h
    rw [statePeriodLcm_def, Finset.lcm_dvd_iff]
    intro x hx
    rw [Finset.mem_filter] at hx
    have hcl := hx.2.2
    have hxmem : x ∈ communicatingClass A x := by
      obtain ⟨y, hy⟩ := hcl.1.1
      exact hy.trans hA hy.symm
    have hper := matrixPeriod_submatrixClass_eq_statePeriod hA hcl.1 hxmem
    rw [← hper]
    exact h (communicatingClass A x) hcl ⟨x, hxmem, hx.2.1⟩

/-- For any nonnegative matrix `A` and state `j`, `1 ≤ statePeriodLcm A j`. -/
theorem one_le_statePeriodLcm {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (j : ι) :
    1 ≤ statePeriodLcm A j := by
  classical
  rw [statePeriodLcm_def, Nat.one_le_iff_ne_zero]
  intro h0
  set S : Finset ι := Finset.univ.filter fun x : ι ↦
    HasAccess A j x ∧ IsBasicClass A (communicatingClass A x)
  have hmem0 : ∃ x ∈ S, statePeriod A x = 0 := by
    by_contra hno
    push Not at hno
    have hprod_ne : (∏ x ∈ S, statePeriod A x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hno
    have hdvd : S.lcm (fun x ↦ statePeriod A x) ∣ ∏ x ∈ S, statePeriod A x :=
      Finset.lcm_dvd fun x hx ↦ Finset.dvd_prod_of_mem _ hx
    rw [h0, zero_dvd_iff] at hdvd
    exact hprod_ne hdvd
  obtain ⟨x, hx, hx0⟩ := hmem0
  rw [Finset.mem_filter] at hx
  obtain ⟨y, hy⟩ := hx.2.2.1.1
  have hxx : HasAccess A x x := (hy.trans hA hy.symm).1
  have h1 := one_le_statePeriod_of_hasAccess hxx
  omega

end BasicClasses

/-! ### 4. Cesàro boundedness and unconditional subcritical geometric decay -/

section CesaroAndDecay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A` is Cesàro bounded if its Cesàro averages
`(1 / (N + 1)) * ∑ k < N + 1, (A ^ k) i j` are uniformly bounded in `N`, `i`, and `j`. -/
def IsCesaroBoundedMatrix (A : Matrix ι ι ℝ) : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) (i j : ι),
    |(1 / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), (A ^ k) i j| ≤ C

theorem isCesaroBoundedMatrix_def (A : Matrix ι ι ℝ) :
    IsCesaroBoundedMatrix A ↔
      ∃ C : ℝ, ∀ (N : ℕ) (i j : ι),
        |(1 / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), (A ^ k) i j| ≤ C := Iff.rfl

/-- Every irreducible real matrix with Perron root `1` is Cesàro bounded. -/
theorem IsIrreducible.isCesaroBoundedMatrix_of_perronRoot_eq_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hρ : perronRoot A = 1) : IsCesaroBoundedMatrix A := by
  obtain ⟨r, u, v, hr, hu, hv, hAu, hvA, hvu⟩ := exists_left_right_perron_eigenvectors hA
  have hr1 : r = 1 := by
    have := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu
    linarith
  subst hr1
  have hpair (p : ι × ι) : ∃ C : ℝ, ∀ N : ℕ,
      |(1 / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), (A ^ k) p.1 p.2| ≤ C := by
    have hlim := tendsto_cesaro_pow_of_isIrreducible hA hr hu hv hAu hvA hvu p.1 p.2
    simp only [inv_one, one_pow, one_mul] at hlim
    obtain ⟨C, hC⟩ := (hlim.norm.isBoundedUnder_le).bddAbove_range
    refine ⟨C, fun N ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using hC ⟨N, rfl⟩
  choose C hC using hpair
  refine ⟨Finset.univ.sup' Finset.univ_nonempty C, fun N i j ↦ ?_⟩
  exact (hC (i, j) N).trans (Finset.le_sup' C (Finset.mem_univ (i, j)))

/-- **Unconditional subcritical geometric decay**: if `perronRoot B < θ`, then there exist `C > 0`
and `ρ ∈ (0, θ)` such that `|(B ^ k) i j| ≤ C * ρ ^ k` for all `k`, `i`, and `j`. -/
theorem exists_norm_pow_le_of_perronRoot_lt {B : Matrix ι ι ℝ} {θ : ℝ}
    (hθ : perronRoot B < θ) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) θ, ∀ (k : ℕ) (i j : ι), |(B ^ k) i j| ≤ C * ρ ^ k := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  set ρ : ℝ := (perronRoot B + θ) / 2 with hρ_def
  have hBnn : 0 ≤ perronRoot B := perronRoot_nonneg B
  have hρ_pos : 0 < ρ := by linarith [hρ_def]
  have hρ_lt : ρ < θ := by linarith [hρ_def]
  have hg_lt : gelfandRadius (B.map Complex.ofReal) < ρ := by
    rw [← perronRoot_eq_gelfandRadius B]; linarith [hρ_def]
  obtain ⟨C, hC, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B.map Complex.ofReal) hg_lt
  refine ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, fun k i j ↦ ?_⟩
  calc |(B ^ k) i j| = ‖(((B ^ k) i j : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖((B.map Complex.ofReal) ^ k) i j‖ := by rw [map_ofReal_pow, Matrix.map_apply]
    _ ≤ ‖(B.map Complex.ofReal) ^ k‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
    _ ≤ C * ρ ^ k := hbound k

end CesaroAndDecay

/-! ### 5. Concrete `Fin 2` upper-triangular witnesses -/

section Witnesses

private theorem pow_fin_two_jordan (k : ℕ) :
    (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) ^ k = Matrix.of ![![(1 : ℝ), (k : ℝ)], ![0, 1]] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem perronRoot_singleton_one (A : Matrix (Fin 2) (Fin 2) ℝ) {x : Fin 2}
    (hxx : A x x = 1) : perronRoot (submatrixClass A {x}) = 1 := by
  have hirr : (submatrixClass A {x}).IsIrreducible := by
    have hnn : ∀ a b : ({x} : Set (Fin 2)), 0 ≤ submatrixClass A {x} a b := fun a b ↦ by
      rw [submatrixClass_apply, a.2, b.2, hxx]; exact zero_le_one
    rw [isIrreducible_iff_forall_hasAccess hnn]
    intro a b
    refine ⟨1, le_rfl, ?_⟩
    rw [pow_one, submatrixClass_apply, a.2, b.2, hxx]
    exact zero_lt_one
  refine perronRoot_eq_of_isIrreducible_mulVec hirr zero_le_one (u := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) ?_
  ext a
  have huniv : (Finset.univ : Finset ({x} : Set (Fin 2))) = {⟨x, rfl⟩} := by
    ext b; simp [Subtype.ext_iff]
  simp only [mulVec, dotProduct, huniv, Finset.sum_singleton, submatrixClass_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  rw [a.2, hxx]

/-- The Jordan block `[[1, 1], [0, 1]]` has Perron root `1`. -/
theorem perronRoot_fin_two_jordan :
    perronRoot (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) = 1 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
    have hpow_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / θ ^ n) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hθ
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / θ ^ n) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hθ
      simpa [add_div] using h1.add h2
    obtain ⟨N, hN⟩ := (hpow_lim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
    have hn : 0 < N + 1 := Nat.succ_pos N
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (A ^ (N + 1)) i j < θ ^ (N + 1) := fun i ↦ by
      have hlt : ((N : ℝ) + 1) + 1 < θ ^ (N + 1) := by
        have h := hN (N + 1) (Nat.le_succ N)
        rw [div_lt_one (pow_pos hθ_pos _)] at h
        push_cast at h
        exact h
      rw [pow_fin_two_jordan, Fin.sum_univ_two]
      fin_cases i
      · simpa [add_comm] using hlt
      · simpa using one_lt_pow₀ hθ hn.ne'
    have hlt := perronRoot_lt_of_pow_rowSum_lt hnn hn hrow
    exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg A) hθ_pos.le hn.ne').mp hlt)
  · refine le_perronRoot_of_le_rowSum hnn zero_le_one fun i ↦ ?_
    fin_cases i <;> simp [A, Fin.sum_univ_two]

/-- In the Jordan block `[[1, 1], [0, 1]]`, state `0` has height `1` and state `1` has height `0`,
and state `0` accesses a basic class. -/
theorem stateHeight_fin_two_jordan :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    HasBasicClassAccess A 0 ∧ stateHeight A 0 = 1 ∧ stateHeight A 1 = 0 := by
  intro A
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hno10 : ¬ HasAccess A 1 0 := by
    rintro ⟨m, _, hm⟩
    rw [pow_fin_two_jordan] at hm
    simp at hm
  have hacc00 : HasAccess A 0 0 := hasAccess_of_pos (by simp [A])
  have hacc01 : HasAccess A 0 1 := hasAccess_of_pos (by simp [A])
  have hacc11 : HasAccess A 1 1 := hasAccess_of_pos (by simp [A])
  have hJ0 : IsCommunicatingClass A ({0} : Set (Fin 2)) := by
    refine ⟨⟨0, rfl⟩, fun a ha b hb ↦ ?_, fun a ha k hk hcomm ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact ⟨hacc00, hacc00⟩
    · rw [Set.mem_singleton_iff] at ha; subst ha
      fin_cases k
      · exact hk rfl
      · exact hno10 hcomm.2
  have hJ1 : IsCommunicatingClass A ({1} : Set (Fin 2)) := by
    refine ⟨⟨1, rfl⟩, fun a ha b hb ↦ ?_, fun a ha k hk hcomm ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact ⟨hacc11, hacc11⟩
    · rw [Set.mem_singleton_iff] at ha; subst ha
      fin_cases k
      · exact hno10 hcomm.1
      · exact hk rfl
  have hB0 : IsBasicClass A ({0} : Set (Fin 2)) :=
    (isBasicClass_iff_of_fintype A {0}).mpr
      ⟨hJ0, (perronRoot_singleton_one A (by simp [A])).trans perronRoot_fin_two_jordan.symm⟩
  have hB1 : IsBasicClass A ({1} : Set (Fin 2)) :=
    (isBasicClass_iff_of_fintype A {1}).mpr
      ⟨hJ1, (perronRoot_singleton_one A (by simp [A])).trans perronRoot_fin_two_jordan.symm⟩
  have hne01 : ({0} : Set (Fin 2)) ≠ {1} := by
    intro h
    have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ Set.mem_singleton 0
    simp at this
  have hca : ClassAccess A ({0} : Set (Fin 2)) {1} := ⟨0, rfl, 1, rfl, hacc01⟩
  have hh0_lt : stateHeight A 0 < 2 := by simpa using stateHeight_lt_card hnn 0
  have hh1_le : basicClassHeight A {1} < basicClassHeight A {0} :=
    basicClassHeight_lt_of_classAccess hnn hB0 hB1 hne01 hca
  have hh0_eq : stateHeight A 0 = basicClassHeight A {0} :=
    stateHeight_eq_basicClassHeight_of_mem hnn hB0 rfl
  have hh1_eq : stateHeight A 1 = basicClassHeight A {1} :=
    stateHeight_eq_basicClassHeight_of_mem hnn hB1 rfl
  exact ⟨⟨{0}, hB0, 0, rfl, hacc00⟩, by omega, by omega⟩

/-- Negative witness: the Jordan block `[[1, 1], [0, 1]]` is not Cesàro bounded. -/
theorem not_isCesaroBoundedMatrix_fin_two_jordan :
    ¬ IsCesaroBoundedMatrix (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) := by
  have hsum_nat : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) / 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [isCesaroBoundedMatrix_def]
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * max C 0)
  have hbound := hC N 0 1
  have hsum : ∑ k ∈ Finset.range (N + 1),
      ((Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) ^ k) 0 1 =
      (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    have hterm : ∀ k ∈ Finset.range (N + 1),
        ((Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) ^ k) 0 1 = (k : ℝ) := fun k _ ↦ by
      rw [pow_fin_two_jordan]; simp
    rw [Finset.sum_congr rfl hterm, hsum_nat N]
  rw [hsum] at hbound
  have hval : (1 / ((N : ℝ) + 1)) * ((N : ℝ) * ((N : ℝ) + 1) / 2) = (N : ℝ) / 2 := by
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hN1]
  rw [hval, abs_of_nonneg (by positivity)] at hbound
  have hmax : C ≤ max C 0 := le_max_left C 0
  linarith

/-- In the `2 × 2` identity matrix `[[1, 0], [0, 1]]`, both states have height `0`. -/
theorem stateHeight_fin_two_id :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1]]
    stateHeight A 0 = 0 ∧ stateHeight A 1 = 0 := by
  intro A
  have hA1 : A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hnn : ∀ i j, 0 ≤ A i j := fun i j ↦ by rw [hA1]; fin_cases i <;> fin_cases j <;> simp
  have hno : ∀ i j : Fin 2, i ≠ j → ¬ HasAccess A i j := fun i j hij ⟨m, _, hm⟩ ↦ by
    rw [hA1, one_pow] at hm
    simp [hij] at hm
  have hheight (x : Fin 2) : stateHeight A x = 0 := by
    rw [stateHeight_def]
    refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
    rintro m ⟨J, hJ, ⟨i, hiJ, hxi⟩, rfl⟩
    have hix : i = x := by
      by_contra hne
      exact hno x i (Ne.symm hne) hxi
    subst hix
    obtain ⟨L, hL, hhead, hlen⟩ := exists_isBasicChain_basicClassHeight hnn hJ
    cases L with
    | nil => exact absurd rfl hL.1
    | cons K L' =>
      cases L' with
      | nil => simp at hlen; omega
      | cons K' L'' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        obtain ⟨hne, ⟨a, haJ, b, hbK', hab⟩⟩ := (List.isChain_cons_cons.mp hL.2.2).1
        have hax : a = b := by
          by_contra hneab
          exact hno a b hneab hab
        subst hax
        exact absurd (hJ.1.eq_of_mem_of_mem
          (hL.2.1 K' (List.mem_cons_of_mem _ List.mem_cons_self)).1 haJ hbK') hne
  exact ⟨hheight 0, hheight 1⟩

/-- Positive witness: the `2 × 2` identity matrix `[[1, 0], [0, 1]]` is Cesàro bounded. -/
theorem isCesaroBoundedMatrix_fin_two_id :
    IsCesaroBoundedMatrix (Matrix.of ![![(1 : ℝ), 0], ![0, 1]]) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1]]
  have hA1 : A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨1, fun N i j ↦ ?_⟩
  rw [hA1]
  simp only [one_pow]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    rw [one_div, inv_mul_cancel₀ hN1, abs_one]
  · simp [hij]

/-- The strictly upper-triangular nilpotent matrix `[[0, 1], [0, 0]]` has Perron root `0`. -/
theorem perronRoot_fin_two_nilpotent :
    perronRoot (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) = 0 := by
  set N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  have hsq : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hnn : ∀ i j, 0 ≤ N i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [N]
  refine le_antisymm ?_ (perronRoot_nonneg N)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (N ^ 2) i j < ε ^ 2 := fun i ↦ by
    rw [hsq]; simp [pow_pos hε 2]
  have hlt := perronRoot_lt_of_pow_rowSum_lt hnn (by omega : 0 < 2) hrow
  exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg N) hε.le (by omega)).mp hlt)

/-- Negative witness: no state in the nilpotent matrix `[[0, 1], [0, 0]]` accesses a basic class. -/
theorem not_hasBasicClassAccess_fin_two_nilpotent (j : Fin 2) :
    ¬ HasBasicClassAccess (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) j := by
  set N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  have hsq : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow0 : ∀ k : ℕ, 2 ≤ k → N ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hsq, zero_mul]
  rintro ⟨J, hJ, i, hiJ, _⟩
  obtain ⟨m, hm1, hm⟩ := (hJ.1.2.1 i hiJ i hiJ).1
  rcases Nat.eq_or_lt_of_le hm1 with rfl | hm2
  · fin_cases i <;> simp [N] at hm
  · rw [hpow0 m hm2] at hm; simp at hm

end Witnesses

end Matrix
