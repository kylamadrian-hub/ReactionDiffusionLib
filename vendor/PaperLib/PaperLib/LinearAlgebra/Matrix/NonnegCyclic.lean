module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.FrobeniusNumber
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Cyclic Perron–Frobenius Theory for Irreducible Nonnegative Matrices

Graph reachability, communication, left and right Perron eigenvectors, first-passage times,
return-time subgroups, state and matrix periods, a permutation-matrix criterion for irreducible
matrices with entries in `{0} ∪ [1, ∞)`, and the unconditional cyclic and Cesàro Perron–Frobenius
limit theorems for irreducible real matrices.

## Main declarations

* `Matrix.HasPositivePath`, `Matrix.HasAccess`, `Matrix.Communicates`,
  `Matrix.isIrreducible_iff_forall_hasAccess`, `Matrix.isIrreducible_iff_forall_communicates`.
* `Matrix.exists_left_right_perron_eigenvectors`, `Matrix.spectralRadius_eq_perronRoot`.
* `Matrix.firstPassageTime`, `Matrix.returnTimeSubgroup`, `Matrix.statePeriod`,
  `Matrix.returnTimeSubgroup_eq_zmultiples_statePeriod`, `Matrix.matrixPeriod`,
  `Matrix.matrixPeriod_eq_statePeriod`.
* `Matrix.IsPermutationMatrix`, `Matrix.isPermutationMatrix_iff_unique_one`,
  `Matrix.IsPermutationMatrix.exists_pow_eq_one`,
  `Matrix.isPermutationMatrix_of_isIrreducible_of_pos_eigenvector`.
* `Matrix.exists_pow_cyclic_pos_iff_modEq`, `Matrix.pow_cyclic_eq_zero_of_not_modEq`,
  `Matrix.tendsto_pow_cyclic_of_isIrreducible`, `Matrix.tendsto_cesaro_pow_of_isIrreducible`.
* Concrete `Fin 2` witnesses: `Matrix.matrixPeriod_fin_two_primitive`,
  `Matrix.matrixPeriod_fin_two_cyclic`, `Matrix.isPermutationMatrix_fin_two_swap`,
  `Matrix.not_isPermutationMatrix_fin_two_cyclic`.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Matrix

/-! ### 1. Graph reachability, communication, and irreducibility -/

section Reachability

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

section SemiringOrder
variable [Semiring R] [PartialOrder R]

/-- There is a positive-weight path of length `m ≥ 1` from `i` to `j` in `A`. -/
def HasPositivePath (A : Matrix ι ι R) (i j : ι) (m : ℕ) : Prop :=
  1 ≤ m ∧ 0 < (A ^ m) i j

theorem hasPositivePath_def (A : Matrix ι ι R) (i j : ι) (m : ℕ) :
    HasPositivePath A i j m ↔ 1 ≤ m ∧ 0 < (A ^ m) i j := Iff.rfl

@[simp, grind =]
theorem hasPositivePath_iff (A : Matrix ι ι R) (i j : ι) (m : ℕ) :
    HasPositivePath A i j m ↔ 1 ≤ m ∧ 0 < (A ^ m) i j := Iff.rfl

/-- State `i` has positive-length access to state `j` in `A` if `(A ^ m) i j > 0` for some
`m ≥ 1`. -/
def HasAccess (A : Matrix ι ι R) (i j : ι) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ 0 < (A ^ m) i j

theorem hasAccess_def (A : Matrix ι ι R) (i j : ι) :
    HasAccess A i j ↔ ∃ m : ℕ, 1 ≤ m ∧ 0 < (A ^ m) i j := Iff.rfl

/-- Positive-length access from `i` to `j` is equivalent to `(A ^ m) i j > 0` for some `m > 0`. -/
theorem hasAccess_iff_exists_pos (A : Matrix ι ι R) (i j : ι) :
    HasAccess A i j ↔ ∃ m > 0, 0 < (A ^ m) i j := Iff.rfl

/-- A strictly positive direct entry yields access in one step. -/
theorem hasAccess_of_pos {A : Matrix ι ι R} {i j : ι} (h : 0 < A i j) : HasAccess A i j :=
  ⟨1, le_rfl, by simpa using h⟩

/-- Two states communicate in `A` if each has positive-length access to the other. -/
def Communicates (A : Matrix ι ι R) (i j : ι) : Prop :=
  HasAccess A i j ∧ HasAccess A j i

theorem communicates_def (A : Matrix ι ι R) (i j : ι) :
    Communicates A i j ↔ HasAccess A i j ∧ HasAccess A j i := Iff.rfl

/-- Communication between states is symmetric. -/
theorem Communicates.symm {A : Matrix ι ι R} {i j : ι} (h : Communicates A i j) :
    Communicates A j i := ⟨h.2, h.1⟩

/-- Communication between two states is symmetric in its arguments. -/
theorem communicates_comm (A : Matrix ι ι R) (i j : ι) :
    Communicates A i j ↔ Communicates A j i :=
  ⟨Communicates.symm, Communicates.symm⟩

end SemiringOrder

section CommSemiringOrder
variable [CommSemiring R] [PartialOrder R]

/-- Transpose reverses the direction of access. -/
@[simp, grind =]
theorem hasAccess_transpose_iff (A : Matrix ι ι R) (i j : ι) :
    HasAccess Aᵀ i j ↔ HasAccess A j i := by
  simp only [hasAccess_def, ← transpose_pow, transpose_apply]

/-- Transpose preserves communication. -/
@[simp, grind =]
theorem communicates_transpose_iff (A : Matrix ι ι R) (i j : ι) :
    Communicates Aᵀ i j ↔ Communicates A i j := by
  simp only [communicates_def, hasAccess_transpose_iff, and_comm]

end CommSemiringOrder

section OrderedSemiring
variable [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- Product of strictly positive entries in powers of a nonnegative matrix gives a strictly
positive entry in the combined power. -/
theorem pow_apply_add_pos_of_pos {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j)
    {m n : ℕ} {i k j : ι} (hm : 0 < (A ^ m) i k) (hn : 0 < (A ^ n) k j) :
    0 < (A ^ (m + n)) i j := by
  rw [pow_add, Matrix.mul_apply]
  refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (pow_apply_nonneg hA m i l)
    (pow_apply_nonneg hA n l j)) ⟨k, Finset.mem_univ k, mul_pos hm hn⟩

/-- Access is transitive for entrywise nonnegative matrices. -/
theorem HasAccess.trans {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) {i k j : ι}
    (hik : HasAccess A i k) (hkj : HasAccess A k j) : HasAccess A i j := by
  obtain ⟨m, hm1, hm⟩ := hik
  obtain ⟨n, hn1, hn⟩ := hkj
  exact ⟨m + n, by omega, pow_apply_add_pos_of_pos hA hm hn⟩

/-- Communication is transitive for entrywise nonnegative matrices. -/
theorem Communicates.trans {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) {i k j : ι}
    (hik : Communicates A i k) (hkj : Communicates A k j) : Communicates A i j :=
  ⟨hik.1.trans hA hkj.1, hkj.2.trans hA hik.2⟩

end OrderedSemiring

section OrderedRingBridge
variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Irreducibility of a nonnegative matrix is equivalent to universal positive-length access. -/
theorem isIrreducible_iff_forall_hasAccess {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ ∀ i j, HasAccess A i j :=
  isIrreducible_iff_exists_pow_pos hA

/-- Irreducibility of a nonnegative matrix is equivalent to universal mutual communication. -/
theorem isIrreducible_iff_forall_communicates {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ ∀ i j, Communicates A i j := by
  rw [isIrreducible_iff_forall_hasAccess hA]
  exact ⟨fun h i j ↦ ⟨h i j, h j i⟩, fun h i j ↦ (h i j).1⟩

/-- Every pair of states has positive-length access in an irreducible matrix. -/
theorem IsIrreducible.hasAccess {A : Matrix ι ι R} (hA : A.IsIrreducible) (i j : ι) :
    HasAccess A i j :=
  (isIrreducible_iff_forall_hasAccess hA.nonneg).mp hA i j

/-- Every pair of states communicates in an irreducible matrix. -/
theorem IsIrreducible.communicates {A : Matrix ι ι R} (hA : A.IsIrreducible) (i j : ι) :
    Communicates A i j :=
  (isIrreducible_iff_forall_communicates hA.nonneg).mp hA i j

end OrderedRingBridge

end Reachability

/-! ### 2. Left and right Perron eigenvectors -/

section PerronEigenvectors

variable {ι : Type*} [Fintype ι]

/-- Every irreducible real matrix on a nonempty finite index type admits a strictly positive Perron
root `r` together with strictly positive right and left eigenvectors `u` and `v` normalized so that
`v ⬝ᵥ u = 1`. -/
theorem exists_left_right_perron_eigenvectors [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) :
    ∃ (r : ℝ) (u v : ι → ℝ),
      0 < r ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
        A *ᵥ u = r • u ∧ v ᵥ* A = r • v ∧ v ⬝ᵥ u = 1 := by
  obtain ⟨r, hr, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
  obtain ⟨s, _, v₀, hv₀, hAv₀⟩ := hA.transpose.exists_mulVec_eq_smul
  rw [mulVec_transpose] at hAv₀
  have hpair : s * (v₀ ⬝ᵥ u) = r * (v₀ ⬝ᵥ u) := by
    have h := dotProduct_mulVec v₀ A u
    rw [hAv₀, hAu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    exact h.symm
  have hv₀u : 0 < v₀ ⬝ᵥ u :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv₀ i) (hu i)) Finset.univ_nonempty
  have hsr : s = r := mul_right_cancel₀ hv₀u.ne' hpair
  rw [hsr] at hAv₀
  set v : ι → ℝ := (v₀ ⬝ᵥ u)⁻¹ • v₀
  refine ⟨r, u, v, hr, hu, fun i ↦ mul_pos (inv_pos.mpr hv₀u) (hv₀ i), hAu, ?_, ?_⟩
  · rw [smul_vecMul, hAv₀, smul_comm]
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hv₀u.ne']

/-- The Perron root of an irreducible real matrix equals its complex spectral radius. -/
theorem spectralRadius_eq_perronRoot [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {r : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hAu : A *ᵥ u = r • u) :
    spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r :=
  spectralRadius_eq_of_mulVec_eq_smul hA.nonneg hu hAu

end PerronEigenvectors

/-! ### 3. First-passage times, return-time subgroups, and cyclic periods -/

section Periods

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

section Defs
variable [Semiring R] [PartialOrder R]

/-- The least positive integer `k` with `(A ^ k) i j > 0`, or `0` if `i` has no access to `j`. -/
noncomputable def firstPassageTime (A : Matrix ι ι R) (i j : ι) : ℕ := by
  classical exact if h : HasAccess A i j then Nat.find h else 0

theorem firstPassageTime_def (A : Matrix ι ι R) (i j : ι) :
    firstPassageTime A i j = by classical exact if h : HasAccess A i j then Nat.find h else 0 :=
  rfl

/-- Whenever state `i` accesses state `j`, the first-passage time is at least `1`. -/
theorem one_le_firstPassageTime {A : Matrix ι ι R} {i j : ι} (h : HasAccess A i j) :
    1 ≤ firstPassageTime A i j := by
  classical
  simp only [firstPassageTime_def, h, ↓reduceDIte]
  exact (Nat.find_spec h).1

/-- Whenever state `i` accesses state `j`, the `(firstPassageTime A i j)`-th power of `A` has a
strictly positive `(i, j)` entry. -/
theorem pow_firstPassageTime_pos {A : Matrix ι ι R} {i j : ι} (h : HasAccess A i j) :
    0 < (A ^ firstPassageTime A i j) i j := by
  classical
  simp only [firstPassageTime_def, h, ↓reduceDIte]
  exact (Nat.find_spec h).2

/-- The first-passage time from `i` to `j` is bounded above by any positive step `m` with
`(A ^ m) i j > 0`. -/
theorem firstPassageTime_le_of_pow_pos {A : Matrix ι ι R} {i j : ι} {m : ℕ}
    (hm1 : 1 ≤ m) (hm : 0 < (A ^ m) i j) : firstPassageTime A i j ≤ m := by
  classical
  have h : HasAccess A i j := ⟨m, hm1, hm⟩
  simp only [firstPassageTime_def, h, ↓reduceDIte]
  exact Nat.find_min' h ⟨hm1, hm⟩

/-- If state `i` has no positive-length access to state `j`, the first-passage time is `0`. -/
theorem firstPassageTime_eq_zero_of_not_hasAccess {A : Matrix ι ι R} {i j : ι}
    (h : ¬ HasAccess A i j) : firstPassageTime A i j = 0 := by
  classical
  simp only [firstPassageTime_def, h, ↓reduceDIte]

/-- The additive subgroup of `ℤ` generated by the positive return times of state `i` in `A`. -/
def returnTimeSubgroup (A : Matrix ι ι R) (i : ι) : AddSubgroup ℤ :=
  AddSubgroup.closure ((Nat.cast : ℕ → ℤ) '' {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i})

theorem returnTimeSubgroup_def (A : Matrix ι ι R) (i : ι) :
    returnTimeSubgroup A i =
      AddSubgroup.closure ((Nat.cast : ℕ → ℤ) '' {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i}) := rfl

/-- Every positive return time `k ≥ 1` with `(A ^ k) i i > 0` lies in `returnTimeSubgroup A i`. -/
theorem mem_returnTimeSubgroup_of_pow_pos {A : Matrix ι ι R} {i : ι} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 0 < (A ^ k) i i) : (k : ℤ) ∈ returnTimeSubgroup A i :=
  AddSubgroup.subset_closure ⟨k, ⟨hk1, hk⟩, rfl⟩

/-- The period of state `i` in `A`: the greatest common divisor of all positive return times
`k ≥ 1` with `(A ^ k) i i > 0` (and `0` if no such `k` exists). -/
noncomputable def statePeriod (A : Matrix ι ι R) (i : ι) : ℕ :=
  Nat.setGcd {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i}

theorem statePeriod_def (A : Matrix ι ι R) (i : ι) :
    statePeriod A i = Nat.setGcd {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i} := rfl

/-- The period of state `i` divides every positive return time `k ≥ 1` with `(A ^ k) i i > 0`. -/
theorem statePeriod_dvd_of_pow_pos {A : Matrix ι ι R} {i : ι} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 0 < (A ^ k) i i) : statePeriod A i ∣ k :=
  Nat.setGcd_dvd_of_mem ⟨hk1, hk⟩

theorem dvd_statePeriod_iff {A : Matrix ι ι R} {i : ι} {d : ℕ} :
    d ∣ statePeriod A i ↔ ∀ k : ℕ, 1 ≤ k → 0 < (A ^ k) i i → d ∣ k := by
  rw [statePeriod_def, Nat.dvd_setGcd_iff]
  exact ⟨fun h k hk1 hk ↦ h k ⟨hk1, hk⟩, fun h k hk ↦ h k hk.1 hk.2⟩

/-- If state `i` has positive-length self-access, then its period is at least `1`. -/
theorem one_le_statePeriod_of_hasAccess {A : Matrix ι ι R} {i : ι} (h : HasAccess A i i) :
    1 ≤ statePeriod A i := by
  obtain ⟨k, hk1, hk⟩ := h
  refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
  have hdvd := statePeriod_dvd_of_pow_pos hk1 hk
  rw [h0, zero_dvd_iff] at hdvd
  omega

/-- The integer return-time subgroup of `i` is generated by `statePeriod A i`. -/
theorem returnTimeSubgroup_eq_zmultiples_statePeriod (A : Matrix ι ι R) (i : ι) :
    returnTimeSubgroup A i = AddSubgroup.zmultiples (statePeriod A i : ℤ) := by
  refine le_antisymm ?_ ?_
  · rw [returnTimeSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨k, ⟨hk1, hk⟩, rfl⟩
    exact Int.mem_zmultiples_iff.mpr (Int.ofNat_dvd.mpr (statePeriod_dvd_of_pow_pos hk1 hk))
  · have hcyc : IsAddCyclic (returnTimeSubgroup A i) := AddSubgroup.isAddCyclic _
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hsub : returnTimeSubgroup A i = AddSubgroup.zmultiples (g : ℤ) := by
      ext z
      rw [AddSubgroup.mem_zmultiples_iff]
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := hg ⟨z, hz⟩
        exact ⟨n, congrArg Subtype.val hn⟩
      · rintro ⟨n, rfl⟩
        exact (returnTimeSubgroup A i).zsmul_mem g.2 n
    rw [hsub, ← Int.zmultiples_natAbs (g : ℤ), Int.zmultiples_le_zmultiples_iff, Int.ofNat_dvd]
    refine dvd_statePeriod_iff.mpr fun k hk1 hk ↦ ?_
    have hmem : (k : ℤ) ∈ AddSubgroup.zmultiples (g : ℤ) :=
      hsub ▸ mem_returnTimeSubgroup_of_pow_pos hk1 hk
    rw [← Int.zmultiples_natAbs, Int.mem_zmultiples_iff, Int.ofNat_dvd] at hmem
    exact hmem

/-- The period of a square matrix `A`: the greatest common divisor of all state periods. -/
noncomputable def matrixPeriod (A : Matrix ι ι R) : ℕ :=
  Finset.univ.gcd (fun i ↦ statePeriod A i)

theorem matrixPeriod_def (A : Matrix ι ι R) :
    matrixPeriod A = Finset.univ.gcd (fun i ↦ statePeriod A i) := rfl

end Defs

section PeriodProperties
variable [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]

private theorem statePeriod_dvd_of_communicates {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j)
    {i j : ι} (hij : Communicates A i j) : statePeriod A i ∣ statePeriod A j := by
  obtain ⟨⟨a, ha1, ha⟩, ⟨b, hb1, hb⟩⟩ := hij
  have hab : statePeriod A i ∣ a + b :=
    statePeriod_dvd_of_pow_pos (by omega) (pow_apply_add_pos_of_pos hA ha hb)
  refine dvd_statePeriod_iff.mpr fun k hk1 hk ↦ ?_
  have hlong : statePeriod A i ∣ a + k + b :=
    statePeriod_dvd_of_pow_pos (by omega)
      (pow_apply_add_pos_of_pos hA (pow_apply_add_pos_of_pos hA ha hk) hb)
  rw [show a + k + b = k + (a + b) by omega] at hlong
  exact (Nat.dvd_add_left hab).mp hlong

/-- Mutually communicating states in a nonnegative matrix have the same period. -/
theorem statePeriod_eq_of_communicates {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j)
    {i j : ι} (hij : Communicates A i j) : statePeriod A i = statePeriod A j :=
  Nat.dvd_antisymm (statePeriod_dvd_of_communicates hA hij)
    (statePeriod_dvd_of_communicates hA hij.symm)

end PeriodProperties

section IrreduciblePeriods
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every state of an irreducible matrix has period at least `1`. -/
theorem one_le_statePeriod_of_isIrreducible {A : Matrix ι ι R} (hA : A.IsIrreducible) (i : ι) :
    1 ≤ statePeriod A i :=
  one_le_statePeriod_of_hasAccess (hA.hasAccess i i)

/-- For an irreducible matrix, the matrix period equals the period of every state. -/
theorem matrixPeriod_eq_statePeriod {A : Matrix ι ι R} (hA : A.IsIrreducible) (i : ι) :
    matrixPeriod A = statePeriod A i := by
  rw [matrixPeriod_def]
  refine Nat.dvd_antisymm (Finset.gcd_dvd (Finset.mem_univ i)) ?_
  exact Finset.dvd_gcd fun j _ ↦
    (statePeriod_eq_of_communicates hA.nonneg (hA.communicates i j)).dvd

/-- An irreducible matrix on a nonempty finite index type has matrix period at least `1`. -/
theorem one_le_matrixPeriod_of_isIrreducible [Nonempty ι] {A : Matrix ι ι R}
    (hA : A.IsIrreducible) : 1 ≤ matrixPeriod A := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [matrixPeriod_eq_statePeriod hA i]
  exact one_le_statePeriod_of_isIrreducible hA i

/-- In an irreducible matrix of period `ϱ`, positive transitions from `i` to `j` at times
`q * ϱ + s` occur if and only if `s ≡ firstPassageTime A i j [ZMOD ϱ]`. -/
theorem exists_pow_cyclic_pos_iff_modEq {A : Matrix ι ι R} (hA : A.IsIrreducible) (i j : ι)
    (s : ℕ) :
    (∃ q₀ : ℕ, 0 < (A ^ (q₀ * matrixPeriod A + s)) i j) ↔
      (s : ℤ) ≡ (firstPassageTime A i j : ℤ) [ZMOD (matrixPeriod A : ℤ)] := by
  set ϱ := matrixPeriod A
  have hϱ_eq : ϱ = statePeriod A i := matrixPeriod_eq_statePeriod hA i
  have hϱ_pos : 0 < ϱ := hϱ_eq ▸ one_le_statePeriod_of_isIrreducible hA i
  have hacc : HasAccess A i j := hA.hasAccess i j
  set t := firstPassageTime A i j
  have ht1 : 1 ≤ t := one_le_firstPassageTime hacc
  have htpos : 0 < (A ^ t) i j := pow_firstPassageTime_pos hacc
  obtain ⟨b, hb1, hbpos⟩ := hA.hasAccess j i
  constructor
  · rintro ⟨q₀, hq₀⟩
    have hdvd1 : ϱ ∣ q₀ * ϱ + s + b := by
      have h := statePeriod_dvd_of_pow_pos (by omega) (pow_apply_add_pos_of_pos hA.nonneg hq₀ hbpos)
      rwa [← hϱ_eq] at h
    have hdvd2 : ϱ ∣ t + b := by
      have h := statePeriod_dvd_of_pow_pos (by omega)
        (pow_apply_add_pos_of_pos hA.nonneg htpos hbpos)
      rwa [← hϱ_eq] at h
    rw [Int.modEq_iff_dvd]
    obtain ⟨c₁, hc₁⟩ := hdvd1
    obtain ⟨c₂, hc₂⟩ := hdvd2
    refine ⟨(c₂ : ℤ) - (c₁ : ℤ) + (q₀ : ℤ), ?_⟩
    have hc₁' : (q₀ : ℤ) * ϱ + s + b = ϱ * c₁ := by exact_mod_cast hc₁
    have hc₂' : (t : ℤ) + b = ϱ * c₂ := by exact_mod_cast hc₂
    linarith
  · intro hmod
    have hadd : ∀ x ∈ {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i},
        ∀ y ∈ {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i},
          x + y ∈ {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) i i} := fun x hx y hy ↦
      ⟨by have := hx.1; have := hy.1; omega, pow_apply_add_pos_of_pos hA.nonneg hx.2 hy.2⟩
    have hev := Nat.eventually_mem_of_setGcd_dvd hadd
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨z, hz⟩ := hmod
    set q₀ : ℕ := N + t + z.natAbs + 1
    have hge : t ≤ q₀ * ϱ + s := by
      have : t ≤ q₀ := by omega
      exact this.trans (le_trans (Nat.le_mul_of_pos_right q₀ hϱ_pos) (Nat.le_add_right _ _))
    have hgeN : N ≤ q₀ * ϱ + s - t := by
      have h1 : N + t ≤ q₀ * ϱ :=
        (show N + t ≤ q₀ by omega).trans (Nat.le_mul_of_pos_right q₀ hϱ_pos)
      omega
    have hdvd : ϱ ∣ q₀ * ϱ + s - t := by
      have hsub : ((q₀ * ϱ + s - t : ℕ) : ℤ) = (ϱ : ℤ) * ((q₀ : ℤ) - z) := by
        rw [Nat.cast_sub hge]; push_cast; linarith
      exact Int.ofNat_dvd.mp ⟨(q₀ : ℤ) - z, hsub⟩
    have hret : 0 < (A ^ (q₀ * ϱ + s - t)) i i :=
      (hN (q₀ * ϱ + s - t) hgeN (hϱ_eq ▸ hdvd)).2
    refine ⟨q₀, ?_⟩
    rw [show q₀ * ϱ + s = (q₀ * ϱ + s - t) + t by omega]
    exact pow_apply_add_pos_of_pos hA.nonneg hret htpos

/-- Off the residue class of the first-passage time modulo `matrixPeriod A`, every cyclic power
entry `(A ^ (q * matrixPeriod A + s)) i j` vanishes. -/
theorem pow_cyclic_eq_zero_of_not_modEq {A : Matrix ι ι R} (hA : A.IsIrreducible) (i j : ι)
    (s : ℕ) (hnot : ¬ ((s : ℤ) ≡ (firstPassageTime A i j : ℤ) [ZMOD (matrixPeriod A : ℤ)]))
    (q : ℕ) : (A ^ (q * matrixPeriod A + s)) i j = 0 := by
  have hnonneg : 0 ≤ (A ^ (q * matrixPeriod A + s)) i j := pow_apply_nonneg hA.nonneg _ i j
  refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) hnonneg
  exact hnot ((exists_pow_cyclic_pos_iff_modEq hA i j s).mp ⟨q, hpos⟩)

end IrreduciblePeriods

end Periods

/-! ### 4. Permutation matrix criterion -/

section PermutationMatrix

variable {ι R : Type*} [DecidableEq ι]

/-- A square matrix is a permutation matrix if it equals `σ.permMatrix R` for some permutation
`σ : Equiv.Perm ι`. -/
def IsPermutationMatrix [Zero R] [One R] (A : Matrix ι ι R) : Prop :=
  ∃ σ : Equiv.Perm ι, A = σ.permMatrix R

theorem isPermutationMatrix_def [Zero R] [One R] (A : Matrix ι ι R) :
    IsPermutationMatrix A ↔ ∃ σ : Equiv.Perm ι, A = σ.permMatrix R := Iff.rfl

/-- A matrix is a permutation matrix if and only if each row and each column has a unique `1` and
remaining entries `0`. -/
theorem isPermutationMatrix_iff_unique_one [Zero R] [One R] [NeZero (1 : R)] (A : Matrix ι ι R) :
    IsPermutationMatrix A ↔
      (∀ i, ∃ j, A i j = 1 ∧ ∀ k, k ≠ j → A i k = 0) ∧
      (∀ j, ∃ i, A i j = 1 ∧ ∀ k, k ≠ i → A k j = 0) := by
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨fun i ↦ ⟨σ i, ?_, fun k hk ↦ ?_⟩, fun j ↦ ⟨σ.symm j, ?_, fun k hk ↦ ?_⟩⟩
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hk.symm]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · have hne : σ k ≠ j := fun h ↦ hk (σ.symm_apply_eq.mpr h.symm).symm
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · rintro ⟨hrow, hcol⟩
    choose f hf1 hf0 using hrow
    choose g hg1 hg0 using hcol
    have hgf : ∀ i, g (f i) = i := fun i ↦ by
      by_contra hne
      exact one_ne_zero (α := R) ((hf1 i).symm.trans (hg0 (f i) i (Ne.symm hne)))
    have hfg : ∀ j, f (g j) = j := fun j ↦ by
      by_contra hne
      exact one_ne_zero (α := R) ((hg1 j).symm.trans (hf0 (g j) j (Ne.symm hne)))
    refine ⟨⟨f, g, hgf, hfg⟩, ?_⟩
    ext i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Equiv.coe_fn_mk, Option.mem_def, Option.some.injEq]
    split_ifs with hij
    · subst hij; exact hf1 i
    · exact hf0 i j (Ne.symm hij)

/-- Every permutation matrix on a finite index type has a positive power equal to the identity. -/
theorem IsPermutationMatrix.exists_pow_eq_one [Fintype ι] [Semiring R] {A : Matrix ι ι R}
    (hA : IsPermutationMatrix A) : ∃ m : ℕ, 1 ≤ m ∧ A ^ m = 1 := by
  obtain ⟨σ, rfl⟩ := hA
  refine ⟨orderOf σ⁻¹, orderOf_pos σ⁻¹, ?_⟩
  have h1 : permMatrixHom (R := R) σ⁻¹ = σ.permMatrix R := by
    simp only [permMatrixHom_apply, inv_inv]
  rw [← h1, ← map_pow, pow_orderOf_eq_one, map_one]

/-- If an irreducible real matrix `A` has entries in `{0} ∪ [1, ∞)` and fixes a strictly positive
vector `b`, then `A` is a permutation matrix. -/
theorem isPermutationMatrix_of_isIrreducible_of_pos_eigenvector [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (h01 : ∀ i j, A i j = 0 ∨ 1 ≤ A i j) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hAb : A *ᵥ b = b) : IsPermutationMatrix A := by
  have hstep : ∀ i j, 0 < A i j → b j ≤ b i := fun i j hij ↦ by
    have h1 : 1 ≤ A i j := (h01 i j).resolve_left hij.ne'
    calc b j = 1 * b j := (one_mul _).symm
      _ ≤ A i j * b j := mul_le_mul_of_nonneg_right h1 (hb j).le
      _ ≤ ∑ k, A i k * b k := Finset.single_le_sum
            (fun k _ ↦ mul_nonneg (hA.nonneg i k) (hb k).le) (Finset.mem_univ j)
      _ = b i := by simpa [mulVec, dotProduct] using congrFun hAb i
  have hpow : ∀ m : ℕ, ∀ i j, 0 < (A ^ m) i j → b j ≤ b i := by
    intro m
    induction m with
    | zero =>
      intro i j hij
      by_cases heq : i = j
      · subst heq; exact le_rfl
      · simp [heq] at hij
    | succ m ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦
        mul_nonneg (pow_apply_nonneg hA.nonneg m i k) (hA.nonneg k j)).mp hij
      have hmk : 0 < (A ^ m) i k := lt_of_le_of_ne (pow_apply_nonneg hA.nonneg m i k) fun h0 ↦ by
        rw [← h0, zero_mul] at hk; exact lt_irrefl _ hk
      have hkj : 0 < A k j := lt_of_le_of_ne (hA.nonneg k j) fun h0 ↦ by
        rw [← h0, mul_zero] at hk; exact lt_irrefl _ hk
      exact (hstep k j hkj).trans (ih i k hmk)
  have hconst : ∀ i j, b i = b j := fun i j ↦ by
    obtain ⟨m, _, hm⟩ := hA.hasAccess i j
    obtain ⟨n, _, hn⟩ := hA.hasAccess j i
    exact le_antisymm (hpow n j i hn) (hpow m i j hm)
  have hrowsum : ∀ i, ∑ j, A i j = 1 := fun i ↦ by
    have hi := congrFun hAb i
    simp only [mulVec, dotProduct] at hi
    have hmul : (∑ j, A i j) * b i = 1 * b i := by
      rw [one_mul, Finset.sum_mul]
      simpa only [fun j ↦ hconst j i] using hi
    exact mul_right_cancel₀ (hb i).ne' hmul
  have hrow : ∀ i, ∃ j, A i j = 1 ∧ ∀ k, k ≠ j → A i k = 0 := fun i ↦ by
    have hex : ∃ j, 1 ≤ A i j := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ j, A i j = 0 := fun j ↦ (h01 i j).resolve_right (not_le.mpr (hno j))
      have := hrowsum i
      simp [hall0] at this
    obtain ⟨j, hj1⟩ := hex
    have hrest : ∑ k ∈ Finset.univ.erase j, A i k = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ A i k) (Finset.mem_univ j)
      rw [hrowsum i] at hsplit
      have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase j, A i k :=
        Finset.sum_nonneg fun k _ ↦ hA.nonneg i k
      linarith
    have hk0 : ∀ k, k ≠ j → A i k = 0 := fun k hk ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hA.nonneg i l).mp hrest k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have hj_eq : A i j = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ A i k) (Finset.mem_univ j)
      linarith [hrowsum i]
    exact ⟨j, hj_eq, hk0⟩
  choose f hf1 hf0 using hrow
  have hsurj : Function.Surjective f := fun j ↦ by
    obtain ⟨m, hm1, hm⟩ := hA.hasAccess j j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, Matrix.mul_apply] at hm
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ ↦
      mul_nonneg (pow_apply_nonneg hA.nonneg k j i) (hA.nonneg i j)).mp hm
    have hij : 0 < A i j := lt_of_le_of_ne (hA.nonneg i j) fun h0 ↦ by
      rw [← h0, mul_zero] at hi; exact lt_irrefl _ hi
    refine ⟨i, ?_⟩
    by_contra hne
    exact hij.ne' (hf0 i j (Ne.symm hne))
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, ?_⟩
  ext i j
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  split_ifs with hij
  · subst hij; exact hf1 i
  · exact hf0 i j (Ne.symm hij)

end PermutationMatrix

/-! ### 5. Cyclic Perron–Frobenius limit theorem and Cesàro convergence -/

section CyclicLimit

variable {ι : Type*} [Fintype ι]

/-- The Doob `h`-transform stochastic matrix `P i j = r⁻¹ * (u i)⁻¹ * u j * A i j` associated to an
irreducible matrix `A` with Perron root `r > 0` and positive right eigenvector `u`. -/
private noncomputable def doobMatrix (A : Matrix ι ι ℝ) (r : ℝ) (u : ι → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hu : ∀ i, 0 < u i) : Matrix ι ι ℝ≥0 :=
  Matrix.of fun i j ↦ ⟨(r⁻¹ * (u i)⁻¹ * u j) * A i j, by
    have := hA i j; have := hu i; have := hu j; positivity⟩

omit [Fintype ι] in
private theorem doobMatrix_apply_coe (A : Matrix ι ι ℝ) (r : ℝ) (u : ι → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hu : ∀ i, 0 < u i) (i j : ι) :
    ((doobMatrix A r u hA hr hu i j : ℝ≥0) : ℝ) = (r⁻¹ * (u i)⁻¹ * u j) * A i j := rfl

private theorem vecMul_doobMatrix_eq {A : Matrix ι ι ℝ} {r : ℝ} {u v : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hvA : v ᵥ* A = r • v) :
    (fun i ↦ (⟨v i * u i, mul_nonneg (hv i).le (hu i).le⟩ : ℝ≥0)) ᵥ*
      doobMatrix A r u hA hr hu =
      fun i ↦ ⟨v i * u i, mul_nonneg (hv i).le (hu i).le⟩ := by
  funext j
  apply NNReal.coe_injective
  let w : ι → ℝ≥0 := fun i ↦ ⟨v i * u i, mul_nonneg (hv i).le (hu i).le⟩
  change ((∑ i, w i * doobMatrix A r u hA hr hu i j : ℝ≥0) : ℝ) = v j * u j
  rw [NNReal.coe_sum]
  simp_rw [NNReal.coe_mul, doobMatrix_apply_coe]
  have hj : ∑ i, v i * A i j = r * v j := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hvA j
  calc ∑ i, (w i : ℝ) * (r⁻¹ * (u i)⁻¹ * u j * A i j)
      = r⁻¹ * u j * ∑ i, v i * A i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hui : u i ≠ 0 := (hu i).ne'
          change v i * u i * (r⁻¹ * (u i)⁻¹ * u j * A i j) = r⁻¹ * u j * (v i * A i j)
          field_simp [hui]
    _ = r⁻¹ * u j * (r * v j) := by rw [hj]
    _ = v j * u j := by field_simp [hr.ne']

variable [DecidableEq ι]

private theorem doobMatrix_mem_rowStochastic {A : Matrix ι ι ℝ} {r : ℝ} {u : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hu : ∀ i, 0 < u i) (hAu : A *ᵥ u = r • u) :
    doobMatrix A r u hA hr hu ∈ rowStochastic ℝ≥0 ι := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ bot_le, fun i ↦ ?_⟩
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, NNReal.coe_one]
  simp_rw [doobMatrix_apply_coe]
  have hi : ∑ j, A i j * u j = r * u i := by
    simpa [mulVec, dotProduct] using congrFun hAu i
  calc ∑ j, r⁻¹ * (u i)⁻¹ * u j * A i j
      = r⁻¹ * (u i)⁻¹ * ∑ j, A i j * u j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = r⁻¹ * (u i)⁻¹ * (r * u i) := by rw [hi]
    _ = 1 := by field_simp [hr.ne', (hu i).ne']

private theorem doobMatrix_pow_coe {A : Matrix ι ι ℝ} {r : ℝ} {u : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hu : ∀ i, 0 < u i) (k : ℕ) (i j : ι) :
    (((doobMatrix A r u hA hr hu ^ k) i j : ℝ≥0) : ℝ) =
      (r⁻¹ ^ k * (u i)⁻¹ * u j) * (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases h : i = j
    · subst h; simp [(hu i).ne']
    · simp [h]
  | succ k ih =>
    rw [pow_succ (doobMatrix A r u hA hr hu), Matrix.mul_apply, pow_succ A, Matrix.mul_apply,
      NNReal.coe_sum]
    simp_rw [NNReal.coe_mul, ih, doobMatrix_apply_coe]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hul : u l ≠ 0 := (hu l).ne'
    rw [pow_succ r⁻¹ k]
    field_simp [hul, hr.ne']

private theorem doobMatrix_pow_pos_iff {A : Matrix ι ι ℝ} {r : ℝ} {u : ι → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : 0 < r) (hu : ∀ i, 0 < u i) (k : ℕ) (i j : ι) :
    0 < (doobMatrix A r u hA hr hu ^ k) i j ↔ 0 < (A ^ k) i j := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_zero, doobMatrix_pow_coe]
  have hfac : 0 < r⁻¹ ^ k * (u i)⁻¹ * u j := by
    have := hu i; have := hu j; positivity
  exact mul_pos_iff_of_pos_left hfac

/-- Cyclic residue classes relative to base state `i₀` for an irreducible matrix of period `ϱ`. -/
private def cyclicClass (A : Matrix ι ι ℝ) (i₀ : ι) (t : ℕ) : Set ι :=
  {x : ι | ∃ m : ℕ, 0 < (A ^ m) i₀ x ∧ m % matrixPeriod A = t % matrixPeriod A}

private theorem mod_eq_of_pow_pos_of_isIrreducible {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {i₀ x : ι} {m₁ m₂ : ℕ} (h₁ : 0 < (A ^ m₁) i₀ x) (h₂ : 0 < (A ^ m₂) i₀ x) :
    m₁ % matrixPeriod A = m₂ % matrixPeriod A := by
  set ϱ := matrixPeriod A
  have hϱ_eq : ϱ = statePeriod A i₀ := matrixPeriod_eq_statePeriod hA i₀
  obtain ⟨b, hb1, hb⟩ := hA.hasAccess x i₀
  have hdvd₁ : ϱ ∣ m₁ + b := hϱ_eq ▸
    statePeriod_dvd_of_pow_pos (by omega) (pow_apply_add_pos_of_pos hA.nonneg h₁ hb)
  have hdvd₂ : ϱ ∣ m₂ + b := hϱ_eq ▸
    statePeriod_dvd_of_pow_pos (by omega) (pow_apply_add_pos_of_pos hA.nonneg h₂ hb)
  have hmod : (m₁ : ℤ) ≡ (m₂ : ℤ) [ZMOD (ϱ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨c₁, hc₁⟩ := hdvd₁
    obtain ⟨c₂, hc₂⟩ := hdvd₂
    refine ⟨(c₂ : ℤ) - (c₁ : ℤ), ?_⟩
    have hc₁' : (m₁ : ℤ) + b = ϱ * c₁ := by exact_mod_cast hc₁
    have hc₂' : (m₂ : ℤ) + b = ϱ * c₂ := by exact_mod_cast hc₂
    linarith
  exact_mod_cast hmod

private theorem cyclicClass_step_iff {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (i₀ : ι)
    (t k : ℕ) {x y : ι} (hxy : 0 < (A ^ k) x y) :
    y ∈ cyclicClass A i₀ (t + k) ↔ x ∈ cyclicClass A i₀ t := by
  constructor
  · rintro ⟨m₂, hm₂, hmod₂⟩
    obtain ⟨m₁, _, hm₁⟩ := hA.hasAccess i₀ x
    have hmod := mod_eq_of_pow_pos_of_isIrreducible hA
      (pow_apply_add_pos_of_pos hA.nonneg hm₁ hxy) hm₂
    refine ⟨m₁, hm₁, ?_⟩
    have hmod_int : ((m₁ + k : ℕ) : ℤ) ≡ ((t + k : ℕ) : ℤ) [ZMOD (matrixPeriod A : ℤ)] := by
      change ((m₁ + k : ℕ) : ℤ) % (matrixPeriod A : ℤ) = ((t + k : ℕ) : ℤ) % (matrixPeriod A : ℤ)
      exact_mod_cast (hmod.trans hmod₂)
    have hcancel : (m₁ : ℤ) ≡ (t : ℤ) [ZMOD (matrixPeriod A : ℤ)] := by
      rw [Int.modEq_iff_dvd] at hmod_int ⊢
      simpa using hmod_int
    exact_mod_cast hcancel
  · rintro ⟨m₁, hm₁, hmod₁⟩
    refine ⟨m₁ + k, pow_apply_add_pos_of_pos hA.nonneg hm₁ hxy, ?_⟩
    rw [Nat.add_mod, hmod₁, ← Nat.add_mod]

private theorem cyclicClass_add_period (A : Matrix ι ι ℝ) (i₀ : ι) (t : ℕ) :
    cyclicClass A i₀ (t + matrixPeriod A) = cyclicClass A i₀ t := by
  ext x; simp [cyclicClass, Nat.add_mod_right]

private theorem measure_cyclicClass_eq_inv [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {κ : Kernel ι ι}
    [IsMarkovKernel κ] {π : Measure ι} [IsProbabilityMeasure π] (hπ_inv : κ.Invariant π)
    (hκ_pos : ∀ k x y, 0 < (κ ^ k) x {y} ↔ 0 < (A ^ k) x y) (i : ι) (t : ℕ) :
    π (cyclicClass A i t) = (matrixPeriod A : ℝ≥0∞)⁻¹ := by
  classical
  set ϱ := matrixPeriod A
  have hϱ_pos : 0 < ϱ := one_le_matrixPeriod_of_isIrreducible hA
  have hπ_shift (u : ℕ) : π (cyclicClass A i (u + 1)) = π (cyclicClass A i u) := by
    have h1 : π (cyclicClass A i (u + 1)) = ∫⁻ x, κ x (cyclicClass A i (u + 1)) ∂π := by
      have hbind := congrArg (fun μ : Measure ι ↦ μ (cyclicClass A i (u + 1))) hπ_inv.symm
      simpa only [Measure.bind_apply MeasurableSet.of_discrete κ.aemeasurable] using hbind
    rw [h1, lintegral_fintype]
    have hterm (x : ι) : κ x (cyclicClass A i (u + 1)) * π {x} =
        if x ∈ cyclicClass A i u then π {x} else 0 := by
      split_ifs with hx
      · have hcompl : κ x (cyclicClass A i (u + 1))ᶜ = 0 := by
          refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun y hy ↦ ?_
          by_contra hne
          have hpos1 : 0 < (A ^ 1) x y :=
            (hκ_pos 1 x y).mp (by simpa [pow_one] using pos_iff_ne_zero.mpr hne)
          exact hy ((cyclicClass_step_iff hA i u 1 hpos1).mpr hx)
        rw [(prob_compl_eq_zero_iff (μ := κ x) MeasurableSet.of_discrete).mp hcompl, one_mul]
      · have hzero : κ x (cyclicClass A i (u + 1)) = 0 := by
          refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun y hy ↦ ?_
          by_contra hne
          have hpos1 : 0 < (A ^ 1) x y :=
            (hκ_pos 1 x y).mp (by simpa [pow_one] using pos_iff_ne_zero.mpr hne)
          exact hx ((cyclicClass_step_iff hA i u 1 hpos1).mp hy)
        rw [hzero, zero_mul]
    simp_rw [hterm, ← Finset.sum_filter]
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
    congr 1; ext x; simp
  have hπ_const (u : ℕ) : π (cyclicClass A i u) = π (cyclicClass A i 0) := by
    induction u with
    | zero => rfl
    | succ u ih => rw [hπ_shift, ih]
  have hdisj : Pairwise fun a b : Fin ϱ ↦
      Disjoint (cyclicClass A i a.val) (cyclicClass A i b.val) := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro x ⟨m₁, hm₁, hmod₁⟩ ⟨m₂, hm₂, hmod₂⟩
    have heq : a.val % ϱ = b.val % ϱ :=
      hmod₁.symm.trans ((mod_eq_of_pow_pos_of_isIrreducible hA hm₁ hm₂).trans hmod₂)
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at heq
    exact hab (Fin.ext heq)
  have hunion : (⋃ a ∈ (Finset.univ : Finset (Fin ϱ)), cyclicClass A i a.val) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
    obtain ⟨m, _, hm⟩ := hA.hasAccess i x
    exact ⟨⟨m % ϱ, Nat.mod_lt m hϱ_pos⟩, m, hm, (Nat.mod_mod m ϱ).symm⟩
  have hsum : ∑ a : Fin ϱ, π (cyclicClass A i a.val) = 1 := by
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ hdisj hab)
      (fun _ _ ↦ MeasurableSet.of_discrete), hunion, measure_univ]
  simp_rw [hπ_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hπ_const]
  calc π (cyclicClass A i 0)
      = (ϱ : ℝ≥0∞)⁻¹ * ((ϱ : ℝ≥0∞) * π (cyclicClass A i 0)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hϱ_pos.ne')
            (ENNReal.natCast_ne_top ϱ), one_mul]
    _ = (ϱ : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

private theorem cyclicClass_kernel_properties [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {κ : Kernel ι ι}
    {π : Measure ι} (hπ_inv : κ.Invariant π)
    (hκ_pos : ∀ k x y, 0 < (κ ^ k) x {y} ↔ 0 < (A ^ k) x y) (i : ι) (s : ℕ) :
    let C := cyclicClass A i s
    have hC : MeasurableSet C := MeasurableSet.of_discrete
    (κ ^ matrixPeriod A).IsClosedSet C ∧
      Kernel.IsIrreducible Measure.count ((κ ^ matrixPeriod A).subtype hC) ∧
      ((κ ^ matrixPeriod A).subtype hC).IsAperiodic ∧
      (κ ^ matrixPeriod A).Invariant (π.restrict C) := by
  classical
  set ϱ := matrixPeriod A
  have hϱ_pos : 0 < ϱ := one_le_matrixPeriod_of_isIrreducible hA
  set C : Set ι := cyclicClass A i s
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hclosed : (κ ^ ϱ).IsClosedSet C := by
    rw [Kernel.isClosedSet_def]
    intro x hx
    refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun y hy ↦ ?_
    by_contra hne
    have hposϱ : 0 < (A ^ ϱ) x y := (hκ_pos ϱ x y).mp (pos_iff_ne_zero.mpr hne)
    have hy' : y ∈ cyclicClass A i (s + ϱ) := (cyclicClass_step_iff hA i s ϱ hposϱ).mpr hx
    rw [cyclicClass_add_period] at hy'
    exact hy hy'
  have hirr : Kernel.IsIrreducible Measure.count ((κ ^ ϱ).subtype hC) := by
    rw [Kernel.isIrreducible_subtype_iff hC hclosed]
    have hreach : ∀ a ∈ C, ∀ b ∈ C, (κ ^ ϱ).Reaches a b := by
      rintro a ⟨m₁, hm₁, hmod₁⟩ b ⟨m₂, hm₂, hmod₂⟩
      obtain ⟨k, _, hkpos⟩ := hA.hasAccess a b
      have hmod := mod_eq_of_pow_pos_of_isIrreducible hA
        (pow_apply_add_pos_of_pos hA.nonneg hm₁ hkpos) hm₂
      have hmod_int : ((m₁ + k : ℕ) : ℤ) ≡ (m₂ : ℤ) [ZMOD (ϱ : ℤ)] := by
        change ((m₁ + k : ℕ) : ℤ) % (ϱ : ℤ) = (m₂ : ℤ) % (ϱ : ℤ); exact_mod_cast hmod
      have hm12 : (m₁ : ℤ) ≡ (m₂ : ℤ) [ZMOD (ϱ : ℤ)] := by
        change (m₁ : ℤ) % (ϱ : ℤ) = (m₂ : ℤ) % (ϱ : ℤ); exact_mod_cast (hmod₁.trans hmod₂.symm)
      have hk_dvd : ϱ ∣ k := by
        rw [Int.modEq_iff_dvd] at hmod_int hm12
        obtain ⟨c₁, hc₁⟩ := hmod_int; obtain ⟨c₂, hc₂⟩ := hm12
        refine Int.ofNat_dvd.mp ⟨c₂ - c₁, ?_⟩; push_cast at hc₁ hc₂ ⊢; linarith
      obtain ⟨q, hq⟩ := hk_dvd
      refine (Kernel.reaches_def a b).mpr ⟨q, ?_⟩
      rw [← pow_mul, ← hq]
      exact (hκ_pos k a b).mpr hkpos
    exact fun x hx y hy ↦ (Kernel.communicates_def x y).mpr ⟨hreach x hx y hy, hreach y hy x hx⟩
  have haper : ((κ ^ ϱ).subtype hC).IsAperiodic := by
    rw [Kernel.isAperiodic_iff]
    intro x
    rw [Kernel.period_subtype hC hclosed x]
    set d := (κ ^ ϱ).period x.1
    have hd_dvd : ϱ * d ∣ statePeriod A x.1 := by
      refine dvd_statePeriod_iff.mpr fun k hk1 hk ↦ ?_
      have hϱk : ϱ ∣ k := by
        have h := statePeriod_dvd_of_pow_pos hk1 hk
        rwa [← matrixPeriod_eq_statePeriod hA x.1] at h
      obtain ⟨q, rfl⟩ := hϱk
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hq'
        · simp at hk1
        · exact hq'
      have hmem : q ∈ (κ ^ ϱ).returnLengths x.1 := by
        rw [Kernel.mem_returnLengths, ← pow_mul]
        exact ⟨hq_pos, (hκ_pos (ϱ * q) x.1 x.1).mpr hk⟩
      exact mul_dvd_mul_left ϱ (Kernel.period_dvd_of_mem_returnLengths hmem)
    rw [← matrixPeriod_eq_statePeriod hA x.1] at hd_dvd
    obtain ⟨c, hc⟩ := hd_dvd
    exact Nat.dvd_one.mp ⟨c, by nlinarith⟩
  have hπ_pow_inv : ∀ k : ℕ, (κ ^ k).Invariant π := by
    intro k
    induction k with
    | zero =>
      rw [Kernel.Invariant, pow_zero, Kernel.one_def, Measure.ext_iff_singleton]
      intro x
      rw [Measure.bind_apply (measurableSet_singleton x) Kernel.id.aemeasurable, lintegral_fintype]
      simp [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton x), Pi.single_apply]
    | succ k ih => rw [pow_succ']; exact hπ_inv.comp ih
  have hres : (κ ^ ϱ).Invariant (π.restrict C) := by
    rw [Kernel.Invariant, Measure.ext_iff_singleton]
    intro y
    rw [Measure.bind_apply (measurableSet_singleton y) (κ ^ ϱ).aemeasurable, lintegral_fintype]
    by_cases hy : y ∈ C
    · have hzero : ∀ x : ι, x ∉ C → (κ ^ ϱ) x {y} = 0 := fun x hx ↦ by
        by_contra hne
        have hposϱ : 0 < (A ^ ϱ) x y := (hκ_pos ϱ x y).mp (pos_iff_ne_zero.mpr hne)
        have hy' : y ∈ cyclicClass A i (s + ϱ) := by rwa [cyclicClass_add_period]
        exact hx ((cyclicClass_step_iff hA i s ϱ hposϱ).mp hy')
      have hsum_eq : ∑ x : ι, (κ ^ ϱ) x {y} * (π.restrict C) {x} =
          ∑ x : ι, (κ ^ ϱ) x {y} * π {x} := Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : x ∈ C
        · rw [Measure.restrict_apply (measurableSet_singleton x), Set.singleton_inter_of_mem hx]
        · rw [hzero x hx, zero_mul, zero_mul]
      rw [hsum_eq, ← lintegral_fintype,
        ← Measure.bind_apply (measurableSet_singleton y) (κ ^ ϱ).aemeasurable, hπ_pow_inv ϱ,
        Measure.restrict_apply (measurableSet_singleton y), Set.singleton_inter_of_mem hy]
    · have hzero : ∀ x : ι, x ∈ C → (κ ^ ϱ) x {y} = 0 := fun x hx ↦ by
        by_contra hne
        have hposϱ : 0 < (A ^ ϱ) x y := (hκ_pos ϱ x y).mp (pos_iff_ne_zero.mpr hne)
        have hy' : y ∈ cyclicClass A i (s + ϱ) := (cyclicClass_step_iff hA i s ϱ hposϱ).mpr hx
        rw [cyclicClass_add_period] at hy'; exact hy hy'
      have hsum0 : ∑ x : ι, (κ ^ ϱ) x {y} * (π.restrict C) {x} = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx : x ∈ C
          · rw [hzero x hx, zero_mul]
          · rw [Measure.restrict_apply (measurableSet_singleton x),
              Set.singleton_inter_of_notMem hx, measure_empty, mul_zero]
      rw [hsum0, Measure.restrict_apply (measurableSet_singleton y),
        Set.singleton_inter_of_notMem hy, measure_empty]
  exact ⟨hclosed, hirr, haper, hres⟩

/-- **Cyclic Perron–Frobenius limit theorem**: for an irreducible real matrix `A` of period `ϱ`
with Perron root `r > 0` and normalized positive right/left eigenvectors `u`, `v` (`v ⬝ᵥ u = 1`),
the rescaled powers `(r⁻¹ ^ (q * ϱ + s)) * (A ^ (q * ϱ + s)) i j` converge as `q → ∞` to
`ϱ * u i * v j` whenever some power of that residue class has a positive `(i, j)`-entry. -/
theorem tendsto_pow_cyclic_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {r : ℝ} (hr : 0 < r) {u v : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) (hAu : A *ᵥ u = r • u) (hvA : v ᵥ* A = r • v) (hvu : v ⬝ᵥ u = 1)
    (i j : ι) (s : ℕ) (hpos : ∃ q₀ : ℕ, 0 < (A ^ (q₀ * matrixPeriod A + s)) i j) :
    Tendsto
      (fun q : ℕ ↦ (r⁻¹ ^ (q * matrixPeriod A + s)) * (A ^ (q * matrixPeriod A + s)) i j)
      atTop (𝓝 ((matrixPeriod A : ℝ) * u i * v j)) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  set ϱ := matrixPeriod A
  have hϱ_pos : 0 < ϱ := one_le_matrixPeriod_of_isIrreducible hA
  set P : rowStochastic ℝ≥0 ι := ⟨doobMatrix A r u hA.nonneg hr hu,
    doobMatrix_mem_rowStochastic hA.nonneg hr hu hAu⟩
  set κ : Kernel ι ι := rowStochastic.toKernel P
  set w : ι → ℝ≥0 := fun x ↦ ⟨v x * u x, mul_nonneg (hv x).le (hu x).le⟩
  have hw_sum : ∑ x, (w x : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_one]
    congr 1; apply NNReal.coe_injective; rw [NNReal.coe_sum, NNReal.coe_one]; exact hvu
  set πpmf : PMF ι := PMF.ofFintype (fun x ↦ (w x : ℝ≥0∞)) hw_sum
  set π : Measure ι := πpmf.toMeasure
  have hπ_singleton (x : ι) : π {x} = (w x : ℝ≥0∞) := by
    simp [π, πpmf, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hπ_inv : κ.Invariant π := by
    rw [rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
    have hfn : (fun a ↦ (πpmf a).toNNReal) = w := funext fun a ↦ by
      simp [πpmf, ENNReal.toNNReal_coe]
    rw [hfn]; exact vecMul_doobMatrix_eq hA.nonneg hr hu hv hvA
  have hκ_pow (k : ℕ) (x y : ι) : (κ ^ k) x {y} = (((P.val ^ k) x y : ℝ≥0) : ℝ≥0∞) := by
    rw [← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow]
  have hκ_pos (k : ℕ) (x y : ι) : 0 < (κ ^ k) x {y} ↔ 0 < (A ^ k) x y := by
    rw [hκ_pow, ENNReal.coe_pos]; exact doobMatrix_pow_pos_iff hA.nonneg hr hu k x y
  set C : Set ι := cyclicClass A i s
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hπ_class : π C = (ϱ : ℝ≥0∞)⁻¹ := measure_cyclicClass_eq_inv hA hπ_inv hκ_pos i s
  obtain ⟨hC_closed, hκC_irr, hκC_aper, hπ_res_inv⟩ :=
    cyclicClass_kernel_properties hA hπ_inv hκ_pos i s
  set κC : Kernel C C := (κ ^ ϱ).subtype hC
  have _ : IsMarkovKernel κC := (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC).mpr hC_closed
  set πC : Measure C := ((ϱ : ℝ≥0∞) • π.restrict C).comap Subtype.val
  have hπC_prob : IsProbabilityMeasure πC := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ _ ↦ MeasurableSet.of_discrete) _ MeasurableSet.univ, Set.image_univ,
      Subtype.range_coe, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply_self, hπ_class,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hϱ_pos.ne') (ENNReal.natCast_ne_top ϱ)]⟩
  have hπC_inv : κC.Invariant πC := by
    refine (Kernel.invariant_comap_subtype_iff (κ ^ ϱ) hC hC_closed
      ((ϱ : ℝ≥0∞) • π.restrict C) ?_).mpr ?_
    · rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hC.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    · rw [Kernel.Invariant, Measure.bind_smul _ _ (κ ^ ϱ).aemeasurable, hπ_res_inv]
  have hκs_compl : (κ ^ s) i Cᶜ = 0 :=
    (measure_null_iff_singleton (Set.to_countable _)).mpr fun x hx ↦ by
      by_contra hne; exact hx ⟨s, (hκ_pos s i x).mp (pos_iff_ne_zero.mpr hne), rfl⟩
  set ν : Measure C := ((κ ^ s) i).comap Subtype.val
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ _ ↦ MeasurableSet.of_discrete) _ MeasurableSet.univ, Set.image_univ,
      Subtype.range_coe, (prob_compl_eq_zero_iff (μ := (κ ^ s) i) hC).mp hκs_compl]⟩
  obtain ⟨q₀, hq₀⟩ := hpos
  have hjC : j ∈ C := ⟨q₀ * ϱ + s, hq₀, Nat.mul_add_mod' q₀ ϱ s⟩
  have hpt : Tendsto (fun q : ℕ ↦ ((κC ^ q) ∘ₘ ν).real {⟨j, hjC⟩}) atTop
      (𝓝 (πC.real {⟨j, hjC⟩})) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (hπC_inv.tendsto_tvDist_pow_comp hκC_aper ν)
    rw [Real.norm_eq_abs]; exact abs_measureReal_sub_le_tvDist (measurableSet_singleton _)
  have hπC_val : πC.real {⟨j, hjC⟩} = (ϱ : ℝ) * (v j * u j) := by
    rw [Measure.real, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ _ ↦ MeasurableSet.of_discrete) _ (measurableSet_singleton _),
      Set.image_singleton, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton j), Set.singleton_inter_of_mem hjC,
      hπ_singleton j, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]; rfl
  have hstep_val (q : ℕ) : ((κC ^ q) ∘ₘ ν).real {⟨j, hjC⟩} =
      (((P.val ^ (q * ϱ + s)) i j : ℝ≥0) : ℝ) := by
    have hmap : (((κC ^ q) ∘ₘ ν).map Subtype.val) {j} = (κ ^ (q * ϱ + s)) i {j} := by
      have h1 : (((κC ^ q) ∘ₘ ν).map Subtype.val) = ((κ ^ ϱ) ^ q) ∘ₘ ((κ ^ s) i) := by
        rw [Measure.map_comp _ _ measurable_subtype_coe,
          Kernel.map_subtype_pow (κ ^ ϱ) hC hC_closed q, ← Kernel.comp_deterministic_eq_comap,
          ← Measure.comp_assoc, Measure.deterministic_comp_eq_map, map_comap_subtype_coe hC,
          Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hκs_compl)]
      rw [h1, ← Kernel.comp_apply, ← pow_mul, mul_comm ϱ q, ← Kernel.pow_add, add_comm]
    have hlhs : ((κC ^ q) ∘ₘ ν) {⟨j, hjC⟩} = (((κC ^ q) ∘ₘ ν).map Subtype.val) {j} := by
      rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton j)]
      congr 1; ext ⟨x, hx⟩; simp
    rw [Measure.real, hlhs, hmap, hκ_pow, ENNReal.coe_toReal]
  rw [hπC_val] at hpt; simp_rw [hstep_val] at hpt
  have hmul := hpt.const_mul (u i / u j)
  have hlim_eq : (u i / u j) * ((ϱ : ℝ) * (v j * u j)) = (ϱ : ℝ) * u i * v j := by
    have huj : u j ≠ 0 := (hu j).ne'; field_simp [huj]
  rw [hlim_eq] at hmul
  refine hmul.congr fun q ↦ ?_
  rw [doobMatrix_pow_coe]
  have hui : u i ≠ 0 := (hu i).ne'; have huj : u j ≠ 0 := (hu j).ne'
  field_simp [hui, huj]

/-- **Cesàro Perron–Frobenius limit theorem**: for an irreducible real matrix `A` with Perron root
`r > 0` and normalized positive right/left eigenvectors `u`, `v` (`v ⬝ᵥ u = 1`), the Cesàro means
`(1 / (N + 1)) * ∑ k < N + 1, r⁻¹ ^ k * (A ^ k) i j` converge to `u i * v j`. -/
theorem tendsto_cesaro_pow_of_isIrreducible [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {r : ℝ} (hr : 0 < r) {u v : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) (hAu : A *ᵥ u = r • u) (hvA : v ᵥ* A = r • v) (hvu : v ⬝ᵥ u = 1)
    (i j : ι) :
    Tendsto
      (fun N : ℕ ↦ (1 / (N + 1 : ℝ)) * ∑ k ∈ Finset.range (N + 1), (r⁻¹ ^ k) * (A ^ k) i j)
      atTop (𝓝 (u i * v j)) := by
  set ϱ := matrixPeriod A
  have hϱ_pos : 0 < ϱ := one_le_matrixPeriod_of_isIrreducible hA
  set r₀ := firstPassageTime A i j % ϱ
  have hr₀_lt : r₀ < ϱ := Nat.mod_lt _ hϱ_pos
  have hr₀_mod : (r₀ : ℤ) ≡ (firstPassageTime A i j : ℤ) [ZMOD (ϱ : ℤ)] := by
    change (r₀ : ℤ) % (ϱ : ℤ) = (firstPassageTime A i j : ℤ) % (ϱ : ℤ)
    exact_mod_cast Nat.mod_mod (firstPassageTime A i j) ϱ
  have hpos : ∃ q₀ : ℕ, 0 < (A ^ (q₀ * ϱ + r₀)) i j :=
    (exists_pow_cyclic_pos_iff_modEq hA i j r₀).mpr hr₀_mod
  set a : ℕ → ℝ := fun q ↦ (r⁻¹ ^ (q * ϱ + r₀)) * (A ^ (q * ϱ + r₀)) i j
  have ha_cesaro : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ q ∈ Finset.range M, a q) atTop
      (𝓝 ((ϱ : ℝ) * u i * v j)) :=
    (tendsto_pow_cyclic_of_isIrreducible hA hr hu hv hAu hvA hvu i j r₀ hpos).cesaro
  set M : ℕ → ℕ := fun N ↦ (N + (ϱ - r₀)) / ϱ
  have hM_iff (N q : ℕ) : q < M N ↔ q * ϱ + r₀ < N + 1 := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hϱ_pos, add_mul, one_mul]
    omega
  have hM_tendsto : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b * ϱ + r₀, fun N hN ↦ (Nat.le_div_iff_mul_le hϱ_pos).mpr (by omega)⟩
  have hsum_eq (N : ℕ) :
      ∑ k ∈ Finset.range (N + 1), (r⁻¹ ^ k) * (A ^ k) i j =
        ∑ q ∈ Finset.range (M N), a q := by
    have hbij : ∑ q ∈ Finset.range (M N), a q =
        ∑ k ∈ (Finset.range (M N)).image (fun q ↦ q * ϱ + r₀), (r⁻¹ ^ k) * (A ^ k) i j := by
      rw [Finset.sum_image]
      exact fun q₁ _ q₂ _ hq ↦ Nat.eq_of_mul_eq_mul_right hϱ_pos (Nat.add_right_cancel hq)
    rw [hbij]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
      exact Finset.mem_range.mpr ((hM_iff N q).mp (Finset.mem_range.mp hq))
    · intro k hk hnot
      rw [Finset.mem_range] at hk
      by_cases hmod : k % ϱ = r₀
      · exfalso
        have hk_decomp : k / ϱ * ϱ + r₀ = k := by
          rw [mul_comm, ← hmod]; exact Nat.div_add_mod k ϱ
        exact hnot (Finset.mem_image.mpr
          ⟨k / ϱ, Finset.mem_range.mpr ((hM_iff N (k / ϱ)).mpr (hk_decomp.symm ▸ hk)), hk_decomp⟩)
      · have hnotmod : ¬ ((k % ϱ : ℕ) : ℤ) ≡ (firstPassageTime A i j : ℤ) [ZMOD (ϱ : ℤ)] := by
          intro heq
          apply hmod
          have heq' : (k % ϱ) % ϱ = firstPassageTime A i j % ϱ := by exact_mod_cast heq
          rwa [Nat.mod_mod] at heq'
        have hzero : (A ^ k) i j = 0 := by
          have hk_eq : k = (k / ϱ) * ϱ + k % ϱ := by
            rw [mul_comm]; exact (Nat.div_add_mod k ϱ).symm
          rw [hk_eq]
          exact pow_cyclic_eq_zero_of_not_modEq hA i j (k % ϱ) hnotmod (k / ϱ)
        rw [hzero, mul_zero]
  have hratio : Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N + 1 : ℝ)) atTop (𝓝 ((ϱ : ℝ)⁻¹)) := by
    have hlow : ∀ N : ℕ, ((N + 1 : ℝ) - (r₀ : ℝ)) / ((ϱ : ℝ) * (N + 1 : ℝ)) ≤
        (M N : ℝ) / (N + 1 : ℝ) := fun N ↦ by
      have hnat : N + 1 ≤ M N * ϱ + r₀ := by
        have hrem : ϱ * M N + (N + (ϱ - r₀)) % ϱ = N + (ϱ - r₀) := Nat.div_add_mod _ ϱ
        have hlt : (N + (ϱ - r₀)) % ϱ < ϱ := Nat.mod_lt _ hϱ_pos
        have hmul : ϱ * M N = M N * ϱ := mul_comm _ _
        omega
      have hreal : (N + 1 : ℝ) ≤ (M N : ℝ) * (ϱ : ℝ) + (r₀ : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hhigh : ∀ N : ℕ, (M N : ℝ) / (N + 1 : ℝ) ≤
        ((N + 1 : ℝ) + (ϱ : ℝ)) / ((ϱ : ℝ) * (N + 1 : ℝ)) := fun N ↦ by
      have hnat : M N * ϱ ≤ N + 1 + ϱ := by
        have h1 : M N * ϱ ≤ N + (ϱ - r₀) := Nat.div_mul_le_self _ ϱ
        omega
      have hreal : (M N : ℝ) * (ϱ : ℝ) ≤ (N + 1 : ℝ) + (ϱ : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hϱ0 : (ϱ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hϱ_pos.ne'
    have hlim_low : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) - (r₀ : ℝ)) / ((ϱ : ℝ) * (N + 1 : ℝ)))
        atTop (𝓝 ((ϱ : ℝ)⁻¹)) := by
      have h1 : Tendsto (fun N : ℕ ↦ (ϱ : ℝ)⁻¹ - ((r₀ : ℝ) / (ϱ : ℝ)) * ((N : ℝ) + 1)⁻¹)
          atTop (𝓝 ((ϱ : ℝ)⁻¹ - ((r₀ : ℝ) / (ϱ : ℝ)) * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
      rw [mul_zero, sub_zero] at h1
      refine h1.congr fun N ↦ ?_
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hN1, hϱ0]
    have hlim_high : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) + (ϱ : ℝ)) / ((ϱ : ℝ) * (N + 1 : ℝ)))
        atTop (𝓝 ((ϱ : ℝ)⁻¹)) := by
      have h1 : Tendsto (fun N : ℕ ↦ (ϱ : ℝ)⁻¹ + ((N : ℝ) + 1)⁻¹)
          atTop (𝓝 ((ϱ : ℝ)⁻¹ + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at h1
      refine h1.congr fun N ↦ ?_
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hN1, hϱ0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low hlim_high hlow hhigh
  have hprod := hratio.mul (ha_cesaro.comp hM_tendsto)
  have htarget : (ϱ : ℝ)⁻¹ * ((ϱ : ℝ) * u i * v j) = u i * v j := by
    have hϱ0 : (ϱ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hϱ_pos.ne'; field_simp [hϱ0]
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [hM_tendsto.eventually_ge_atTop 1] with N hMN
  simp only [Function.comp_apply, hsum_eq N]
  have hMN0 : (M N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (M N : ℝ) := by exact_mod_cast hMN
    linarith
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hMN0, hN1]

end CyclicLimit

/-! ### 6. Concrete `Fin 2` witnesses -/

section Witnesses

/-- The primitive Fibonacci matrix `[[1, 1], [1, 0]]` is irreducible. -/
theorem isIrreducible_fin_two_primitive :
    (Matrix.of ![![(1 : ℝ), 1], ![1, 0]]).IsIrreducible := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  rw [isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  refine ⟨2, by omega, ?_⟩
  fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The primitive Fibonacci matrix `[[1, 1], [1, 0]]` has period `1`. -/
theorem matrixPeriod_fin_two_primitive :
    matrixPeriod (Matrix.of ![![(1 : ℝ), 1], ![1, 0]]) = 1 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  rw [matrixPeriod_eq_statePeriod isIrreducible_fin_two_primitive 0]
  exact Nat.dvd_one.mp (statePeriod_dvd_of_pow_pos (A := A) (i := 0) (k := 1) le_rfl (by simp [A]))

/-- The 2-cyclic matrix `[[0, 2], [1, 0]]` is irreducible. -/
theorem isIrreducible_fin_two_cyclic :
    (Matrix.of ![![(0 : ℝ), 2], ![1, 0]]).IsIrreducible := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 2], ![1, 0]]
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  rw [isIrreducible_iff_forall_hasAccess hnn]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by omega, by norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, le_rfl, by norm_num [A]⟩
  · exact ⟨1, le_rfl, by norm_num [A]⟩
  · exact ⟨2, by omega, by norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The 2-cyclic matrix `[[0, 2], [1, 0]]` has period `2`. -/
theorem matrixPeriod_fin_two_cyclic :
    matrixPeriod (Matrix.of ![![(0 : ℝ), 2], ![1, 0]]) = 2 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 2], ![1, 0]]
  have hpow : ∀ k : ℕ, (A ^ (2 * k)) 0 0 = 2 ^ k ∧ (A ^ (2 * k)) 0 1 = 0 ∧
      (A ^ (2 * k + 1)) 0 0 = 0 ∧ (A ^ (2 * k + 1)) 0 1 = 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by simp, by simp, by simp [A], by simp [A]⟩
    | succ k ih =>
      obtain ⟨_, _, h10, h11⟩ := ih
      have h200 : (A ^ (2 * (k + 1))) 0 0 = 2 ^ (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, Matrix.mul_apply,
          Fin.sum_univ_two, h10, h11]; simp [A]
      have h201 : (A ^ (2 * (k + 1))) 0 1 = 0 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, Matrix.mul_apply,
          Fin.sum_univ_two, h10, h11]; simp [A]
      refine ⟨h200, h201, ?_, ?_⟩
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h200, h201]; simp [A]
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h200, h201]; simp [A, pow_succ]
  rw [matrixPeriod_eq_statePeriod isIrreducible_fin_two_cyclic 0]
  refine Nat.dvd_antisymm
    (statePeriod_dvd_of_pow_pos (A := A) (i := 0) (k := 2) (by omega)
      (by norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two])) ?_
  refine dvd_statePeriod_iff.mpr fun n _ hn ↦ ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact dvd_mul_right 2 k
  · exfalso; linarith [(hpow k).2.2.1]

/-- Positive witness: the swap matrix `[[0, 1], [1, 0]]` is a permutation matrix. -/
theorem isPermutationMatrix_fin_two_swap :
    IsPermutationMatrix (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) := by
  refine ⟨Equiv.swap (0 : Fin 2) 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Negative witness: `[[0, 2], [1, 0]]` is not a permutation matrix. -/
theorem not_isPermutationMatrix_fin_two_cyclic :
    ¬ IsPermutationMatrix (Matrix.of ![![(0 : ℝ), 2], ![1, 0]]) := by
  rw [isPermutationMatrix_iff_unique_one]
  rintro ⟨hrow, _⟩
  obtain ⟨j, hj1, _⟩ := hrow 0
  fin_cases j <;> norm_num at hj1

end Witnesses

end Matrix
