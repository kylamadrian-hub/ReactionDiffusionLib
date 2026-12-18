module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Entrywise Nonnegative Matrices, Metzler Matrices, and Exponential Positivity

This module develops the canonical entrywise nonnegativity predicate (`Matrix.IsEntrywiseNonneg`)
and the Metzler / essentially nonnegative matrix predicate (`Matrix.IsMetzler`) without overloading
the Loewner positive-semidefinite matrix order `0 ≤ A`, together with their shift, matrix
exponential, and backward-Euler resolvent characterizations over `ℝ`:

1. **Entrywise nonnegativity**: `Matrix.IsEntrywiseNonneg`, algebraic closure under zero, identity,
   addition, nonnegative scalar multiplication, matrix multiplication, powers, transposition, and
   diagonal formation; equivalence with preservation of the nonnegative orthant under
   `Matrix.mulVec` (`Matrix.isEntrywiseNonneg_iff_forall_mulVec_nonneg`); topological closedness
   (`Matrix.isClosed_setOf_isEntrywiseNonneg`) and closure under limits and infinite sums.
2. **Metzler matrices and shift characterizations**: `Matrix.IsMetzler`, algebraic closure under
   zero, identity, addition, nonnegative scalar multiplication, arbitrary diagonal and
   scalar-identity shifts (`Matrix.isMetzler_add_smul_one_iff`,
   `Matrix.isMetzler_add_diagonal_iff`), transposition, and closedness; finite-dimensional shift
   characterizations (`Matrix.isMetzler_iff_exists_add_smul_one_nonneg`,
   `Matrix.isMetzler_iff_exists_pos_forall_one_add_smul_nonneg`).
3. **Exponential positivity characterization**: entrywise nonnegativity of `NormedSpace.exp` on
   entrywise nonnegative matrices (`Matrix.IsEntrywiseNonneg.exp`), scalar-identity exponentials
   (`Matrix.exp_smul_one`), entrywise differentiation of `t ↦ NormedSpace.exp (t • A)`
   (`Matrix.hasDerivAt_exp_smul_const_apply`), and the equivalence between `A.IsMetzler` and
   entrywise nonnegativity (respectively orthant invariance) of `NormedSpace.exp (t • A)` for all
   `t ≥ 0` (`Matrix.isMetzler_iff_forall_exp_nonneg`,
   `Matrix.isMetzler_iff_forall_exp_mulVec_nonneg`).
4. **Backward-Euler resolvent positivity and small-step limits**: Neumann-series invertibility of
   `1 - A` under `‖A‖ < 1` in the `L∞` operator norm (`Matrix.isUnit_one_sub_of_norm_lt_one`,
   `Matrix.inv_one_sub_eq_tsum_pow_of_norm_lt_one`), small-step resolvent invertibility and Neumann
   expansion (`Matrix.exists_pos_forall_isUnit_one_sub_smul`), resolvent continuity and derivative
   limit at `0` (`Matrix.tendsto_inv_one_sub_smul_nhds_zero`,
   `Matrix.tendsto_inv_one_sub_smul_sub_one_div`), and the backward-Euler positivity
   characterization of Metzler matrices (`Matrix.isMetzler_iff_exists_pos_forall_resolvent_nonneg`).
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` real matrices separating Metzler
   matrices with negative diagonal entries from entrywise nonnegative matrices and exhibiting a
   non-Metzler matrix whose unit-time exponential has a strictly negative off-diagonal entry.

## Main declarations

- `Matrix.IsEntrywiseNonneg`, `Matrix.isEntrywiseNonneg_def`, `Matrix.isEntrywiseNonneg_iff`,
  `Matrix.IsEntrywiseNonneg.apply`, `Matrix.isEntrywiseNonneg_zero`, `Matrix.isEntrywiseNonneg_one`,
  `Matrix.IsEntrywiseNonneg.add`, `Matrix.IsEntrywiseNonneg.smul`, `Matrix.IsEntrywiseNonneg.mul`,
  `Matrix.IsEntrywiseNonneg.pow`, `Matrix.IsEntrywiseNonneg.transpose`,
  `Matrix.IsEntrywiseNonneg.diagonal`, `Matrix.IsEntrywiseNonneg.mulVec_nonneg`,
  `Matrix.isEntrywiseNonneg_iff_forall_mulVec_nonneg`, `Matrix.isClosed_setOf_isEntrywiseNonneg`,
  `Matrix.isEntrywiseNonneg_of_tendsto`, `Matrix.isEntrywiseNonneg_tsum`.
- `Matrix.IsMetzler`, `Matrix.isMetzler_def`, `Matrix.isMetzler_iff`, `Matrix.IsMetzler.offDiag`,
  `Matrix.IsEntrywiseNonneg.isMetzler`, `Matrix.isMetzler_zero`, `Matrix.isMetzler_one`,
  `Matrix.IsMetzler.add`, `Matrix.IsMetzler.smul`, `Matrix.isMetzler_add_smul_one_iff`,
  `Matrix.IsMetzler.transpose`, `Matrix.IsMetzler.diagonal`, `Matrix.isMetzler_add_diagonal_iff`,
  `Matrix.isClosed_setOf_isMetzler`, `Matrix.isMetzler_iff_exists_add_smul_one_nonneg`,
  `Matrix.isMetzler_iff_exists_pos_forall_one_add_smul_nonneg`.
- `Matrix.IsEntrywiseNonneg.exp`, `Matrix.exp_smul_one`, `Matrix.hasDerivAt_exp_smul_const_apply`,
  `Matrix.hasDerivAt_exp_smul_apply_zero`, `Matrix.isMetzler_iff_forall_exp_nonneg`,
  `Matrix.isMetzler_iff_forall_exp_mulVec_nonneg`.
- `Matrix.isUnit_one_sub_of_norm_lt_one`, `Matrix.inv_one_sub_eq_tsum_pow_of_norm_lt_one`,
  `Matrix.exists_pos_forall_isUnit_one_sub_smul`, `Matrix.tendsto_inv_one_sub_smul_nhds_zero`,
  `Matrix.tendsto_inv_one_sub_smul_sub_one_div`,
  `Matrix.isMetzler_iff_exists_pos_forall_resolvent_nonneg`.
- `Matrix.exists_isMetzler_not_isEntrywiseNonneg_fin_two`,
  `Matrix.exists_not_isMetzler_exp_apply_neg_fin_two`.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Entrywise nonnegativity -/

section EntrywiseNonneg

section Basic

variable {m n R : Type*} [LE R] [Zero R]

/-- A matrix `A : Matrix m n R` is **entrywise nonnegative** if every entry satisfies `0 ≤ A i j`.
This predicate is kept distinct from the Loewner positive-semidefinite order `0 ≤ A`. -/
def IsEntrywiseNonneg (A : Matrix m n R) : Prop :=
  ∀ i j, 0 ≤ A i j

/-- Definitional expansion of `Matrix.IsEntrywiseNonneg`. -/
theorem isEntrywiseNonneg_def (A : Matrix m n R) :
    A.IsEntrywiseNonneg ↔ ∀ i j, 0 ≤ A i j :=
  Iff.rfl

/-- `A.IsEntrywiseNonneg` holds if and only if every entry of `A` is nonnegative. -/
@[simp, grind =]
theorem isEntrywiseNonneg_iff {A : Matrix m n R} :
    A.IsEntrywiseNonneg ↔ ∀ i j, 0 ≤ A i j :=
  Iff.rfl

/-- Extract the entrywise inequality `0 ≤ A i j` from `A.IsEntrywiseNonneg`. -/
theorem IsEntrywiseNonneg.apply {A : Matrix m n R} (hA : A.IsEntrywiseNonneg) (i : m) (j : n) :
    0 ≤ A i j :=
  hA i j

/-- Transposition preserves entrywise nonnegativity. -/
theorem IsEntrywiseNonneg.transpose {A : Matrix m n R} (hA : A.IsEntrywiseNonneg) :
    Aᵀ.IsEntrywiseNonneg :=
  fun i j ↦ hA j i

/-- Entrywise nonnegativity is invariant under transposition. -/
theorem isEntrywiseNonneg_transpose_iff {A : Matrix m n R} :
    Aᵀ.IsEntrywiseNonneg ↔ A.IsEntrywiseNonneg :=
  ⟨fun h i j ↦ h j i, IsEntrywiseNonneg.transpose⟩

end Basic

section PreorderZero

variable {m n R : Type*} [Preorder R] [Zero R]

/-- The zero matrix is entrywise nonnegative. -/
theorem isEntrywiseNonneg_zero : (0 : Matrix m n R).IsEntrywiseNonneg :=
  fun _ _ ↦ le_rfl

/-- The identity matrix is entrywise nonnegative whenever `0 ≤ 1`. -/
theorem isEntrywiseNonneg_one [DecidableEq n] [One R] [ZeroLEOneClass R] :
    (1 : Matrix n n R).IsEntrywiseNonneg := by
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- A diagonal matrix with nonnegative diagonal entries is entrywise nonnegative. -/
theorem IsEntrywiseNonneg.diagonal [DecidableEq n] {d : n → R} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).IsEntrywiseNonneg := by
  intro i j
  by_cases hij : i = j
  · subst hij; simpa using hd i
  · simp [hij]

/-- A diagonal matrix is entrywise nonnegative if and only if every diagonal entry is
nonnegative. -/
theorem isEntrywiseNonneg_diagonal_iff [DecidableEq n] {d : n → R} :
    (Matrix.diagonal d).IsEntrywiseNonneg ↔ ∀ i, 0 ≤ d i := by
  refine ⟨fun h i ↦ ?_, IsEntrywiseNonneg.diagonal⟩
  simpa using h i i

/-- Entrywise nonnegative matrices form a closed cone in the entrywise product topology whenever
the scalar order is closed. -/
theorem isClosed_setOf_isEntrywiseNonneg [TopologicalSpace R] [OrderClosedTopology R] :
    IsClosed {A : Matrix m n R | A.IsEntrywiseNonneg} := by
  have hEq : {A : Matrix m n R | A.IsEntrywiseNonneg} =
      ⋂ i : m, ⋂ j : n, (fun A : Matrix m n R ↦ A i j) ⁻¹' Set.Ici 0 := by
    ext A
    simp [IsEntrywiseNonneg]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_Ici.preimage (continuous_apply_apply i j)

/-- Entrywise nonnegativity is preserved by topological limits along any nontrivial filter. -/
theorem isEntrywiseNonneg_of_tendsto {α : Type*} [TopologicalSpace R] [OrderClosedTopology R]
    {f : α → Matrix m n R} {l : Filter α} [l.NeBot] {A : Matrix m n R}
    (hlim : Tendsto f l (𝓝 A)) (hf : ∀ᶠ a in l, (f a).IsEntrywiseNonneg) :
    A.IsEntrywiseNonneg :=
  isClosed_setOf_isEntrywiseNonneg.mem_of_tendsto hlim hf

end PreorderZero

section AlgebraicClosure

/-- Sum of two entrywise nonnegative matrices is entrywise nonnegative. -/
theorem IsEntrywiseNonneg.add {m n R : Type*} [AddZeroClass R] [Preorder R] [AddLeftMono R]
    {A B : Matrix m n R} (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    (A + B).IsEntrywiseNonneg :=
  fun i j ↦ add_nonneg (hA i j) (hB i j)

/-- Nonnegative scalar multiple of an entrywise nonnegative matrix is entrywise nonnegative. -/
theorem IsEntrywiseNonneg.smul {m n S R : Type*} [Zero S] [Preorder S] [Zero R] [Preorder R]
    [SMulWithZero S R] [PosSMulMono S R] {c : S} {A : Matrix m n R}
    (hc : 0 ≤ c) (hA : A.IsEntrywiseNonneg) :
    (c • A).IsEntrywiseNonneg :=
  fun i j ↦ smul_nonneg hc (hA i j)

/-- Finite sum of entrywise nonnegative matrices is entrywise nonnegative. -/
theorem isEntrywiseNonneg_sum {ι m n R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] {s : Finset ι} {f : ι → Matrix m n R}
    (hf : ∀ k ∈ s, (f k).IsEntrywiseNonneg) :
    (∑ k ∈ s, f k).IsEntrywiseNonneg := by
  intro i j
  rw [Matrix.sum_apply]
  exact Finset.sum_nonneg fun k hk ↦ hf k hk i j

/-- Convergent infinite sum of entrywise nonnegative matrices is entrywise nonnegative. -/
theorem isEntrywiseNonneg_tsum {ι m n R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] [TopologicalSpace R] [OrderClosedTopology R]
    {f : ι → Matrix m n R} (hsum : Summable f) (hf : ∀ k, (f k).IsEntrywiseNonneg) :
    (∑' k, f k).IsEntrywiseNonneg :=
  isEntrywiseNonneg_of_tendsto hsum.hasSum <|
    Filter.Eventually.of_forall fun _ ↦ isEntrywiseNonneg_sum fun k _ ↦ hf k

section Semiring

variable {m n p R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- Product of two entrywise nonnegative matrices is entrywise nonnegative. -/
theorem IsEntrywiseNonneg.mul [Fintype n] {A : Matrix m n R} {B : Matrix n p R}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    (A * B).IsEntrywiseNonneg := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

/-- Natural-number powers of an entrywise nonnegative square matrix are entrywise nonnegative. -/
theorem IsEntrywiseNonneg.pow [Fintype n] [DecidableEq n] {A : Matrix n n R}
    (hA : A.IsEntrywiseNonneg) : ∀ k : ℕ, (A ^ k).IsEntrywiseNonneg
  | 0 => by simpa using isEntrywiseNonneg_one
  | k + 1 => by
      rw [pow_succ]
      exact (hA.pow k).mul hA

/-- An entrywise nonnegative matrix maps nonnegative vectors to nonnegative vectors. -/
theorem IsEntrywiseNonneg.mulVec_nonneg [Fintype n] {A : Matrix m n R}
    (hA : A.IsEntrywiseNonneg) {x : n → R} (hx : ∀ j, 0 ≤ x j) (i : m) :
    0 ≤ (A *ᵥ x) i := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j)

/-- A matrix is entrywise nonnegative if and only if it maps every nonnegative vector to a
nonnegative vector. -/
theorem isEntrywiseNonneg_iff_forall_mulVec_nonneg [Fintype n] (A : Matrix m n R) :
    A.IsEntrywiseNonneg ↔ ∀ x : n → R, (∀ j, 0 ≤ x j) → ∀ i, 0 ≤ (A *ᵥ x) i := by
  classical
  refine ⟨fun hA x hx i ↦ hA.mulVec_nonneg hx i, fun h i j ↦ ?_⟩
  have hsingle : ∀ k : n, 0 ≤ (Pi.single j (1 : R) : n → R) k := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  simpa [Matrix.mulVec_single_one] using h (Pi.single j 1) hsingle i

end Semiring

end AlgebraicClosure

end EntrywiseNonneg

/-! ### 2. Metzler (essentially nonnegative) matrices and shift characterizations -/

section Metzler

section Basic

variable {n R : Type*} [LE R] [Zero R]

/-- A square matrix `A : Matrix n n R` is a **Metzler** (or **essentially nonnegative**) matrix if
all of its off-diagonal entries are nonnegative: `∀ i j, i ≠ j → 0 ≤ A i j`. -/
def IsMetzler (A : Matrix n n R) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ A i j

/-- Definitional expansion of `Matrix.IsMetzler`. -/
theorem isMetzler_def (A : Matrix n n R) :
    A.IsMetzler ↔ ∀ i j, i ≠ j → 0 ≤ A i j :=
  Iff.rfl

/-- `A.IsMetzler` holds if and only if every off-diagonal entry of `A` is nonnegative. -/
@[simp, grind =]
theorem isMetzler_iff {A : Matrix n n R} :
    A.IsMetzler ↔ ∀ i j, i ≠ j → 0 ≤ A i j :=
  Iff.rfl

/-- Extract the off-diagonal inequality `0 ≤ A i j` for `i ≠ j` from `A.IsMetzler`. -/
theorem IsMetzler.offDiag {A : Matrix n n R} (hA : A.IsMetzler) {i j : n} (hij : i ≠ j) :
    0 ≤ A i j :=
  hA i j hij

/-- Every entrywise nonnegative square matrix is Metzler. -/
theorem IsEntrywiseNonneg.isMetzler {A : Matrix n n R} (hA : A.IsEntrywiseNonneg) :
    A.IsMetzler :=
  fun i j _ ↦ hA i j

/-- Transposition preserves the Metzler property. -/
theorem IsMetzler.transpose {A : Matrix n n R} (hA : A.IsMetzler) :
    Aᵀ.IsMetzler :=
  fun i j hij ↦ hA j i hij.symm

/-- The Metzler property is invariant under transposition. -/
theorem isMetzler_transpose_iff {A : Matrix n n R} :
    Aᵀ.IsMetzler ↔ A.IsMetzler :=
  ⟨fun h i j hij ↦ h j i hij.symm, IsMetzler.transpose⟩

end Basic

section Closure

variable {n R : Type*}

/-- The zero matrix is Metzler. -/
theorem isMetzler_zero [Preorder R] [Zero R] : (0 : Matrix n n R).IsMetzler :=
  fun _ _ _ ↦ le_rfl

/-- The identity matrix is Metzler. -/
theorem isMetzler_one [DecidableEq n] [Preorder R] [Zero R] [One R] :
    (1 : Matrix n n R).IsMetzler := by
  intro i j hij
  simp [hij]

/-- Every diagonal matrix is Metzler regardless of the signs of its diagonal entries. -/
theorem IsMetzler.diagonal [DecidableEq n] [Preorder R] [Zero R] (d : n → R) :
    (Matrix.diagonal d).IsMetzler := by
  intro i j hij
  simp [hij]

/-- The sum of two Metzler matrices is Metzler. -/
theorem IsMetzler.add [AddZeroClass R] [Preorder R] [AddLeftMono R] {A B : Matrix n n R}
    (hA : A.IsMetzler) (hB : B.IsMetzler) :
    (A + B).IsMetzler :=
  fun i j hij ↦ add_nonneg (hA i j hij) (hB i j hij)

/-- Nonnegative scalar multiples of a Metzler matrix are Metzler. -/
theorem IsMetzler.smul {S : Type*} [Zero S] [Preorder S] [Zero R] [Preorder R]
    [SMulWithZero S R] [PosSMulMono S R] {c : S} {A : Matrix n n R}
    (hc : 0 ≤ c) (hA : A.IsMetzler) :
    (c • A).IsMetzler :=
  fun i j hij ↦ smul_nonneg hc (hA i j hij)

/-- Adding an arbitrary diagonal matrix leaves the Metzler property unchanged. -/
theorem isMetzler_add_diagonal_iff [DecidableEq n] [AddZeroClass R] [LE R]
    (A : Matrix n n R) (d : n → R) :
    (A + Matrix.diagonal d).IsMetzler ↔ A.IsMetzler := by
  constructor <;> intro h i j hij
  · simpa [hij] using h i j hij
  · simpa [hij] using h i j hij

/-- Adding an arbitrary scalar multiple of the identity leaves the Metzler property unchanged. -/
theorem isMetzler_add_smul_one_iff [DecidableEq n] [Semiring R] [LE R]
    (A : Matrix n n R) (c : R) :
    (A + c • (1 : Matrix n n R)).IsMetzler ↔ A.IsMetzler := by
  constructor <;> intro h i j hij
  · simpa [hij] using h i j hij
  · simpa [hij] using h i j hij

/-- Metzler matrices form a closed cone in the entrywise product topology whenever the scalar
order is closed. -/
theorem isClosed_setOf_isMetzler [TopologicalSpace R] [Preorder R] [Zero R]
    [OrderClosedTopology R] :
    IsClosed {A : Matrix n n R | A.IsMetzler} := by
  have hEq : {A : Matrix n n R | A.IsMetzler} =
      ⋂ i : n, ⋂ j : n, ⋂ (_ : i ≠ j), (fun A : Matrix n n R ↦ A i j) ⁻¹' Set.Ici 0 := by
    ext A
    simp [IsMetzler]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_Ici.preimage (continuous_apply_apply i j)

end Closure

section ShiftCharacterizations

/-- A square matrix over a linearly ordered ring is Metzler if and only if adding some nonnegative
scalar multiple of the identity yields an entrywise nonnegative matrix. -/
theorem isMetzler_iff_exists_add_smul_one_nonneg {n R : Type*} [Finite n] [DecidableEq n]
    [Ring R] [LinearOrder R] [IsOrderedRing R] (A : Matrix n n R) :
    A.IsMetzler ↔ ∃ α : R, 0 ≤ α ∧ (A + α • (1 : Matrix n n R)).IsEntrywiseNonneg := by
  let _ := Fintype.ofFinite n
  refine ⟨fun hA ↦ ?_, ?_⟩
  · refine ⟨∑ i : n, max (-A i i) 0,
      Finset.sum_nonneg fun i _ ↦ le_max_right _ _, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hterm : -A i i ≤ ∑ k : n, max (-A k k) 0 :=
        (le_max_left (-A i i) 0).trans <|
          Finset.single_le_sum (fun k _ ↦ le_max_right (-A k k) 0) (Finset.mem_univ i)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact neg_le_iff_add_nonneg'.mp hterm
    · simpa [hij] using hA i j hij
  · rintro ⟨α, _, hα⟩
    exact (isMetzler_add_smul_one_iff A α).mp hα.isMetzler

/-- A square matrix over a strictly linearly ordered field is Metzler if and only if the
forward-Euler step `1 + τ • A` is entrywise nonnegative for all sufficiently small `τ > 0`. -/
theorem isMetzler_iff_exists_pos_forall_one_add_smul_nonneg {n R : Type*} [Finite n]
    [DecidableEq n] [Field R] [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix n n R) :
    A.IsMetzler ↔
      ∃ τ₀ : R, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioo (0 : R) τ₀, (1 + τ • A).IsEntrywiseNonneg := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · obtain ⟨α, hα, hshift⟩ := (isMetzler_iff_exists_add_smul_one_nonneg A).mp hA
    have hα1 : (0 : R) < α + 1 := by linarith
    refine ⟨(α + 1)⁻¹, inv_pos.mpr hα1, fun τ hτ i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hdiag : 0 ≤ A i i + α := by
        simpa using hshift i i
      have hmul : τ * α ≤ τ * (α + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hτ.1.le
      have hlt : τ * (α + 1) < 1 := by
        calc τ * (α + 1) < (α + 1)⁻¹ * (α + 1) := mul_lt_mul_of_pos_right hτ.2 hα1
          _ = 1 := inv_mul_cancel₀ hα1.ne'
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      have h1 : -(τ * α) ≤ τ * A i i := by
        have h' : -α ≤ A i i := by linarith
        simpa [mul_neg] using mul_le_mul_of_nonneg_left h' hτ.1.le
      linarith
    · simpa [hij] using mul_nonneg hτ.1.le (hA i j hij)
  · rintro ⟨τ₀, hτ₀, hstep⟩ i j hij
    have hhalf : τ₀ / 2 ∈ Set.Ioo (0 : R) τ₀ := ⟨half_pos hτ₀, half_lt_self hτ₀⟩
    have hentry : 0 ≤ (1 + (τ₀ / 2) • A) i j := hstep (τ₀ / 2) hhalf i j
    simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, Matrix.smul_apply,
      smul_eq_mul] at hentry
    exact nonneg_of_mul_nonneg_right hentry (half_pos hτ₀)

end ShiftCharacterizations

end Metzler

/-! ### 3. Exponential positivity characterization of Metzler matrices -/

section ExponentialPositivity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous `ℝ`-algebra isomorphism identifying `Matrix n n ℝ` with bounded linear endomorphisms
of `n → ℝ`. This provides a diamond-free Banach algebra bridge to `NormedSpace.exp` and
`Ring.inverse`. -/
private noncomputable def toEndCLM : Matrix n n ℝ ≃ₐ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := by
    change LinearMap.toMatrix' (Matrix.toLin' A) = A
    exact LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i
    change ((Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) x) i = T x i
    rw [Matrix.toLin'_toMatrix']
    rfl
  map_mul' A B := by
    ext x i
    change (Matrix.toLin' (A * B) x) i = (Matrix.toLin' A (Matrix.toLin' B x)) i
    rw [Matrix.toLin'_mul]
    rfl
  map_add' A B := by
    ext x i
    change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap ℝ (Matrix n n ℝ) c) x) i =
      (algebraMap ℝ ((n → ℝ) →L[ℝ] (n → ℝ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

private lemma toEndCLM_apply_single (A : Matrix n n ℝ) (i j : n) :
    toEndCLM A (Pi.single j 1) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

private lemma toEndCLM_symm_continuous : Continuous (toEndCLM (n := n)).symm := by
  refine continuous_matrix fun i j ↦ ?_
  have h : (fun T : (n → ℝ) →L[ℝ] (n → ℝ) ↦ (toEndCLM (n := n)).symm T i j) =
      fun T ↦ T (Pi.single j 1) i := by
    funext T
    rw [← toEndCLM_apply_single ((toEndCLM (n := n)).symm T) i j, AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (n → ℝ) (Pi.single j 1)).continuous

private lemma toEndCLM_map_exp (A : Matrix n n ℝ) :
    toEndCLM (NormedSpace.exp A) = NormedSpace.exp (toEndCLM A) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM A)
  have hhas_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k)
      ((toEndCLM (n := n)).symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLM A) ^ k)) := by
    have h := hsum_end.hasSum.map (toEndCLM (n := n)).symm.toAddMonoidHom toEndCLM_symm_continuous
    simpa [Function.comp_def, map_smul, map_pow] using h
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

/-- The matrix exponential of an entrywise nonnegative real matrix is entrywise nonnegative. -/
theorem IsEntrywiseNonneg.exp {B : Matrix n n ℝ} (hB : B.IsEntrywiseNonneg) :
    (NormedSpace.exp B).IsEntrywiseNonneg := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLM B) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM B)
  have hsum_mat : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • B ^ k) := by
    have h := hsum_end.hasSum.map (toEndCLM (n := n)).symm.toAddMonoidHom toEndCLM_symm_continuous
    exact ⟨_, by simpa [Function.comp_def, map_smul, map_pow] using h⟩
  exact isEntrywiseNonneg_tsum hsum_mat fun k ↦
    (hB.pow k).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The matrix exponential of a real scalar multiple of the identity matrix is the scalar
exponential times the identity matrix. -/
theorem exp_smul_one (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix n n ℝ)) = Real.exp c • (1 : Matrix n n ℝ) := by
  have hdiag : c • (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ : n ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hdiag_exp : Real.exp c • (1 : Matrix n n ℝ) =
      Matrix.diagonal (fun _ : n ↦ Real.exp c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.exp_diagonal, hdiag_exp]
  congr 1
  ext i
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (fun _ : n ↦ c) ^ k) := by
    refine Pi.summable.mpr fun _ ↦ ?_
    simpa [smul_eq_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial c
  rw [Pi.tsum_apply hsum]
  simp

/-- Entrywise derivative of the one-parameter matrix exponential semigroup `u ↦ exp (u • A)`. -/
theorem hasDerivAt_exp_smul_const_apply (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  let evalIJ : ((n → ℝ) →L[ℝ] (n → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (n → ℝ) (Pi.single j 1))
  have hderiv_end :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • toEndCLM A))
        (NormedSpace.exp (t • toEndCLM A) * toEndCLM A) t :=
    hasDerivAt_exp_smul_const (toEndCLM A) t
  have hcomp := evalIJ.hasFDerivAt.comp_hasDerivAt t hderiv_end
  have hfun : (evalIJ ∘ fun u : ℝ ↦ NormedSpace.exp (u • toEndCLM A)) =
      fun u : ℝ ↦ NormedSpace.exp (u • A) i j := by
    funext u
    simp only [Function.comp_def, evalIJ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply,
      ← map_smul, ← toEndCLM_map_exp, toEndCLM_apply_single]
  have hval : evalIJ (NormedSpace.exp (t • toEndCLM A) * toEndCLM A) =
      (NormedSpace.exp (t • A) * A) i j := by
    simp only [evalIJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, ← map_smul, ← toEndCLM_map_exp, ← map_mul,
      toEndCLM_apply_single]
  rwa [hfun, hval] at hcomp

/-- At `t = 0`, the entrywise derivative of `u ↦ exp (u • A)` equals `A i j`. -/
theorem hasDerivAt_exp_smul_apply_zero (A : Matrix n n ℝ) (i j : n) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j) (A i j) 0 := by
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
    hasDerivAt_exp_smul_const_apply A 0 i j

/-- **Exponential positivity characterization of Metzler matrices**: a real square matrix `A` is
Metzler if and only if `NormedSpace.exp (t • A)` is entrywise nonnegative for every `t ≥ 0`. -/
theorem isMetzler_iff_forall_exp_nonneg (A : Matrix n n ℝ) :
    A.IsMetzler ↔ ∀ t : ℝ, 0 ≤ t → (NormedSpace.exp (t • A)).IsEntrywiseNonneg := by
  refine ⟨fun hA t ht ↦ ?_, fun hexp i j hij ↦ ?_⟩
  · obtain ⟨α, _, hB⟩ := (isMetzler_iff_exists_add_smul_one_nonneg A).mp hA
    let B : Matrix n n ℝ := A + α • (1 : Matrix n n ℝ)
    have hsplit : t • A = (-(t * α)) • (1 : Matrix n n ℝ) + t • B := by
      simp [B, smul_add, smul_smul, add_comm]
    have hcomm : Commute ((-(t * α)) • (1 : Matrix n n ℝ)) (t • B) :=
      (Commute.one_left (t • B)).smul_left (-(t * α))
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, Matrix.smul_mul, Matrix.one_mul]
    exact (hB.smul ht).exp.smul (Real.exp_pos _).le
  · have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (NormedSpace.exp (t • A) i j -
        NormedSpace.exp ((0 : ℝ) • A) i j)) (𝓝[>] 0) (𝓝 (A i j)) := by
      simpa only [zero_add] using (hasDerivAt_exp_smul_apply_zero A i j).tendsto_slope_zero_right
    have hzero : NormedSpace.exp ((0 : ℝ) • A) i j = 0 := by
      simp [NormedSpace.exp_zero, hij]
    rw [hzero] at hslope
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    simpa [sub_zero, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht0.le) (hexp t ht0.le i j)

/-- **Orthant invariance characterization of Metzler matrices**: a real square matrix `A` is
Metzler if and only if `NormedSpace.exp (t • A)` leaves the nonnegative orthant invariant for all
`t ≥ 0`. -/
theorem isMetzler_iff_forall_exp_mulVec_nonneg (A : Matrix n n ℝ) :
    A.IsMetzler ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x : n → ℝ, (∀ i, 0 ≤ x i) →
        ∀ i, 0 ≤ (NormedSpace.exp (t • A) *ᵥ x) i := by
  rw [isMetzler_iff_forall_exp_nonneg]
  exact forall₂_congr fun t _ ↦ isEntrywiseNonneg_iff_forall_mulVec_nonneg (NormedSpace.exp (t • A))

end ExponentialPositivity

/-! ### 4. Backward-Euler resolvent positivity and small-step derivative limits -/

section ResolventPositivity

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma opNorm_toEndCLM (A : Matrix n n ℝ) :
    ‖toEndCLM A‖ = (open scoped Matrix.Norms.Operator in ‖A‖) := by
  open scoped Matrix.Norms.Operator in
  exact (Matrix.linfty_opNorm_eq_opNorm A).symm

private lemma toEndCLM_inv_eq_ringInverse (A : Matrix n n ℝ) :
    toEndCLM A⁻¹ = Ring.inverse (toEndCLM A) := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact map_ringInverse (toEndCLM (n := n)) A

private lemma opNorm_smul_lt_one_of_abs_lt (A : Matrix n n ℝ) {τ : ℝ}
    (hτ : |τ| < ((open scoped Matrix.Norms.Operator in ‖A‖) + 1)⁻¹) :
    (open scoped Matrix.Norms.Operator in ‖τ • A‖) < 1 := by
  open scoped Matrix.Norms.Operator in
  have hM1 : 0 < ‖A‖ + 1 := by positivity
  rw [norm_smul, Real.norm_eq_abs]
  calc |τ| * ‖A‖ ≤ |τ| * (‖A‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg τ)
    _ < (‖A‖ + 1)⁻¹ * (‖A‖ + 1) := mul_lt_mul_of_pos_right hτ hM1
    _ = 1 := inv_mul_cancel₀ hM1.ne'

open scoped Matrix.Norms.Operator in
/-- If a real square matrix has `L∞` operator norm strictly less than `1`, then `1 - A` is a
unit. -/
theorem isUnit_one_sub_of_norm_lt_one {A : Matrix n n ℝ} (hA : ‖A‖ < 1) :
    IsUnit (1 - A) := by
  have hT : ‖toEndCLM A‖ < 1 := by rwa [opNorm_toEndCLM]
  have hu : IsUnit (1 - toEndCLM A) := _root_.isUnit_one_sub_of_norm_lt_one hT
  have hmap : (toEndCLM (n := n)).symm (1 - toEndCLM A) = 1 - A := by simp
  simpa [hmap] using hu.map (toEndCLM (n := n)).symm

/-- Explicit Neumann-series formula `(1 - A)⁻¹ = ∑' k, A ^ k` whenever `‖A‖ < 1` in the `L∞`
operator norm. -/
theorem inv_one_sub_eq_tsum_pow_of_norm_lt_one {A : Matrix n n ℝ}
    (hA : (open scoped Matrix.Norms.Operator in ‖A‖) < 1) :
    (1 - A)⁻¹ = ∑' k : ℕ, A ^ k := by
  have hT : ‖toEndCLM A‖ < 1 := by rwa [opNorm_toEndCLM]
  have hhas_end : HasSum (fun k : ℕ ↦ (toEndCLM A) ^ k) (Ring.inverse (1 - toEndCLM A)) :=
    hasSum_geom_series_inverse (toEndCLM A) hT
  have hhas_mat : HasSum (fun k : ℕ ↦ A ^ k) ((1 - A)⁻¹) := by
    have h := hhas_end.map (toEndCLM (n := n)).symm.toAddMonoidHom toEndCLM_symm_continuous
    have hinv : (toEndCLM (n := n)).symm (Ring.inverse (1 - toEndCLM A)) = (1 - A)⁻¹ := by
      rw [← map_one (toEndCLM (n := n)), ← map_sub, ← toEndCLM_inv_eq_ringInverse,
        AlgEquiv.symm_apply_apply]
    simpa [Function.comp_def, map_pow, hinv] using h
  exact hhas_mat.tsum_eq.symm

/-- Small-step invertibility and Neumann-series expansion of `1 - τ • A` for every real square
matrix `A`. -/
theorem exists_pos_forall_isUnit_one_sub_smul (A : Matrix n n ℝ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
      IsUnit (1 - τ • A) ∧ (1 - τ • A)⁻¹ = ∑' k : ℕ, (τ • A) ^ k := by
  let M : ℝ := open scoped Matrix.Norms.Operator in ‖A‖
  have hM1 : 0 < M + 1 := by
    have hM : 0 ≤ M := open scoped Matrix.Norms.Operator in norm_nonneg A
    linarith
  refine ⟨(M + 1)⁻¹, inv_pos.mpr hM1, fun τ hτ ↦ ?_⟩
  have hnorm : (open scoped Matrix.Norms.Operator in ‖τ • A‖) < 1 :=
    opNorm_smul_lt_one_of_abs_lt A (by rw [abs_of_pos hτ.1]; exact hτ.2)
  exact ⟨open scoped Matrix.Norms.Operator in isUnit_one_sub_of_norm_lt_one hnorm,
    inv_one_sub_eq_tsum_pow_of_norm_lt_one hnorm⟩

/-- The backward-Euler resolvent `(1 - τ • A)⁻¹` converges to `1` as `τ → 0`. -/
theorem tendsto_inv_one_sub_smul_nhds_zero (A : Matrix n n ℝ) :
    Tendsto (fun τ : ℝ ↦ (1 - τ • A)⁻¹) (𝓝 0) (𝓝 1) := by
  have hcont_lin : Continuous (fun τ : ℝ ↦ (1 : (n → ℝ) →L[ℝ] (n → ℝ)) - τ • toEndCLM A) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hlin : Tendsto (fun τ : ℝ ↦ (1 : (n → ℝ) →L[ℝ] (n → ℝ)) - τ • toEndCLM A) (𝓝 0) (𝓝 1) := by
    simpa [zero_smul, sub_zero] using hcont_lin.tendsto (0 : ℝ)
  have hinv_end : Tendsto (fun τ : ℝ ↦ Ring.inverse ((1 : (n → ℝ) →L[ℝ] (n → ℝ)) - τ • toEndCLM A))
      (𝓝 0) (𝓝 1) := by
    have hcont : ContinuousAt (Ring.inverse : ((n → ℝ) →L[ℝ] (n → ℝ)) → ((n → ℝ) →L[ℝ] (n → ℝ)))
        ((1 : ((n → ℝ) →L[ℝ] (n → ℝ))ˣ) : (n → ℝ) →L[ℝ] (n → ℝ)) :=
      NormedRing.inverse_continuousAt (1 : ((n → ℝ) →L[ℝ] (n → ℝ))ˣ)
    have hlim := hcont.tendsto.comp hlin
    simpa [Function.comp_def, Ring.inverse_one] using hlim
  have hback := (toEndCLM_symm_continuous.tendsto 1).comp hinv_end
  have hfun : ((toEndCLM (n := n)).symm ∘
      fun τ : ℝ ↦ Ring.inverse ((1 : (n → ℝ) →L[ℝ] (n → ℝ)) - τ • toEndCLM A)) =
      fun τ : ℝ ↦ (1 - τ • A)⁻¹ := by
    funext τ
    simp only [Function.comp_def]
    rw [← map_smul, ← map_one (toEndCLM (n := n)), ← map_sub, ← toEndCLM_inv_eq_ringInverse,
      AlgEquiv.symm_apply_apply]
  simpa [hfun, map_one] using hback

/-- Small-step difference quotient of the backward-Euler resolvent converges to `A` as `τ → 0`,
`τ ≠ 0`. -/
theorem tendsto_inv_one_sub_smul_sub_one_div (A : Matrix n n ℝ) :
    Tendsto (fun τ : ℝ ↦ τ⁻¹ • ((1 - τ • A)⁻¹ - 1)) (𝓝[≠] 0) (𝓝 A) := by
  have hmul_lim : Tendsto (fun τ : ℝ ↦ A * (1 - τ • A)⁻¹) (𝓝[≠] 0) (𝓝 A) := by
    have hlim : Tendsto (fun τ : ℝ ↦ (1 - τ • A)⁻¹) (𝓝[≠] 0) (𝓝 1) :=
      (tendsto_inv_one_sub_smul_nhds_zero A).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def, Matrix.mul_one] using
      ((continuous_const.matrix_mul continuous_id).tendsto 1).comp hlim
  have hev_unit : ∀ᶠ τ : ℝ in 𝓝 0, IsUnit (1 - τ • A) := by
    let M : ℝ := open scoped Matrix.Norms.Operator in ‖A‖
    have hM1 : 0 < M + 1 := by
      have hM : 0 ≤ M := open scoped Matrix.Norms.Operator in norm_nonneg A
      linarith
    rw [Metric.eventually_nhds_iff]
    refine ⟨(M + 1)⁻¹, inv_pos.mpr hM1, fun τ hτ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hτ
    exact open scoped Matrix.Norms.Operator in
      isUnit_one_sub_of_norm_lt_one (opNorm_smul_lt_one_of_abs_lt A hτ)
  refine hmul_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev_unit, self_mem_nhdsWithin] with τ hunit hτ
  have hτ0 : τ ≠ 0 := hτ
  have hmul_one : (1 - τ • A) * (1 - τ • A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - τ • A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hdiff : (1 - τ • A)⁻¹ - 1 = τ • (A * (1 - τ • A)⁻¹) := by
    have hsub : (1 - τ • A)⁻¹ - (τ • A) * (1 - τ • A)⁻¹ = 1 := by
      simpa [sub_mul, Matrix.one_mul] using hmul_one
    have hsmul : (τ • A) * (1 - τ • A)⁻¹ = τ • (A * (1 - τ • A)⁻¹) := Matrix.smul_mul τ A _
    rw [hsmul] at hsub
    exact sub_eq_of_eq_add' (eq_add_of_sub_eq hsub)
  rw [hdiff, smul_smul, inv_mul_cancel₀ hτ0, one_smul]

/-- **Backward-Euler resolvent positivity characterization of Metzler matrices**: a real square
matrix `A` is Metzler if and only if for all sufficiently small `τ > 0`, `1 - τ • A` is invertible
with entrywise nonnegative inverse `(1 - τ • A)⁻¹`. -/
theorem isMetzler_iff_exists_pos_forall_resolvent_nonneg (A : Matrix n n ℝ) :
    A.IsMetzler ↔ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
      IsUnit (1 - τ • A) ∧ ((1 - τ • A)⁻¹).IsEntrywiseNonneg := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · obtain ⟨α, hα, hB⟩ := (isMetzler_iff_exists_add_smul_one_nonneg A).mp hA
    let B : Matrix n n ℝ := A + α • (1 : Matrix n n ℝ)
    let M : ℝ := open scoped Matrix.Norms.Operator in ‖B‖
    have hM1 : 0 < M + 1 := by
      have hM : 0 ≤ M := open scoped Matrix.Norms.Operator in norm_nonneg B
      linarith
    refine ⟨(M + 1)⁻¹, inv_pos.mpr hM1, fun τ hτ ↦ ?_⟩
    have hc : 0 < 1 + τ * α := by nlinarith [hτ.1, hα]
    let c : ℝ := 1 + τ * α
    let s : ℝ := τ / c
    have hs_pos : 0 < s := div_pos hτ.1 hc
    have hs_le : s ≤ τ := div_le_self hτ.1.le (by nlinarith [hτ.1, hα])
    have hfactor : 1 - τ • A = c • (1 - s • B) := by
      have hcs : c * s = τ := mul_div_cancel₀ τ hc.ne'
      rw [smul_sub, smul_smul, hcs]
      ext i j
      simp only [B, c, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hnorm : (open scoped Matrix.Norms.Operator in ‖s • B‖) < 1 :=
      opNorm_smul_lt_one_of_abs_lt B (by rw [abs_of_pos hs_pos]; exact hs_le.trans_lt hτ.2)
    have hunit_s : IsUnit (1 - s • B) :=
      open scoped Matrix.Norms.Operator in isUnit_one_sub_of_norm_lt_one hnorm
    have hunit_c : IsUnit (c • (1 - s • B)) := by
      have hc_unit : IsUnit (c • (1 : Matrix n n ℝ)) := by
        refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩
        · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne',
            one_smul]
        · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc.ne',
            one_smul]
      simpa [Matrix.smul_mul, Matrix.one_mul] using hc_unit.mul hunit_s
    have hunit : IsUnit (1 - τ • A) := hfactor ▸ hunit_c
    refine ⟨hunit, ?_⟩
    have hinv_eq : (1 - τ • A)⁻¹ = c⁻¹ • (1 - s • B)⁻¹ := by
      rw [hfactor]
      have hprod : (c • (1 - s • B)) * (c⁻¹ • (1 - s • B)⁻¹) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
        exact Matrix.mul_nonsing_inv (1 - s • B) ((Matrix.isUnit_iff_isUnit_det _).mp hunit_s)
      exact Matrix.inv_eq_right_inv hprod
    rw [hinv_eq, inv_one_sub_eq_tsum_pow_of_norm_lt_one hnorm]
    have hsum_end : Summable (fun k : ℕ ↦ (toEndCLM (s • B)) ^ k) :=
      summable_geometric_of_norm_lt_one (by rwa [opNorm_toEndCLM])
    have hsum_mat : Summable (fun k : ℕ ↦ (s • B) ^ k) := by
      have h := hsum_end.hasSum.map (toEndCLM (n := n)).symm.toAddMonoidHom toEndCLM_symm_continuous
      exact ⟨_, by simpa [Function.comp_def, map_pow] using h⟩
    exact (isEntrywiseNonneg_tsum hsum_mat fun k ↦ (hB.smul hs_pos.le).pow k).smul
      (inv_nonneg.mpr hc.le)
  · rintro ⟨τ₀, hτ₀, hres⟩ i j hij
    have hlim_mat : Tendsto (fun τ : ℝ ↦ τ⁻¹ • ((1 - τ • A)⁻¹ - 1)) (𝓝[>] 0) (𝓝 A) :=
      (tendsto_inv_one_sub_smul_sub_one_div A).mono_left (nhdsGT_le_nhdsNE 0)
    have hlim_ij : Tendsto (fun τ : ℝ ↦ (τ⁻¹ • ((1 - τ • A)⁻¹ - 1)) i j) (𝓝[>] 0) (𝓝 (A i j)) :=
      ((continuous_apply_apply i j).tendsto A).comp hlim_mat
    refine ge_of_tendsto hlim_ij ?_
    have hmem : Set.Ioo (0 : ℝ) τ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hτ₀
    filter_upwards [hmem] with τ hτ
    have hnonneg : 0 ≤ (1 - τ • A)⁻¹ i j := (hres τ hτ).2 i j
    simpa [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero, smul_eq_mul]
      using mul_nonneg (inv_nonneg.mpr hτ.1.le) hnonneg

end ResolventPositivity

/-! ### 5. Non-vacuity and sharpness witnesses (`Fin 2`) -/

section Witnesses

/-- Concrete `2 × 2` Metzler matrix with strictly negative diagonal entries: it is not entrywise
nonnegative, yet its exponential `NormedSpace.exp (t • A)` is entrywise nonnegative for all
`t ≥ 0`. -/
theorem exists_isMetzler_not_isEntrywiseNonneg_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsMetzler ∧ ¬ A.IsEntrywiseNonneg ∧
        ∀ t : ℝ, 0 ≤ t → (NormedSpace.exp (t • A)).IsEntrywiseNonneg := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![3, -4]]
  have hM : A.IsMetzler := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hnot : ¬ A.IsEntrywiseNonneg := by
    intro h
    have h00 : (0 : ℝ) ≤ -2 := by simpa [A] using h 0 0
    linarith
  exact ⟨A, hM, hnot, (isMetzler_iff_forall_exp_nonneg A).mp hM⟩

/-- Concrete `2 × 2` non-Metzler matrix `![![1, -1], ![0, 1]]` whose unit-time matrix exponential
has strictly negative `(0, 1)` entry `-Real.exp 1 < 0`. -/
theorem exists_not_isMetzler_exp_apply_neg_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ A.IsMetzler ∧ NormedSpace.exp ((1 : ℝ) • A) 0 1 < 0 ∧
        ¬ (NormedSpace.exp ((1 : ℝ) • A)).IsEntrywiseNonneg := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![0, 1]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![0, 0]]
  have hnotM : ¬ A.IsMetzler := by
    intro h
    have h01 : (0 : ℝ) ≤ -1 := by simpa [A] using h 0 1 (by decide)
    linarith
  have hA_eq : A = 1 + N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, N]
  have hN2 : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hNpow : ∀ k : ℕ, 2 ≤ k → N ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hN2, Matrix.zero_mul]
  have hexpN : NormedSpace.exp N = 1 + N := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    rw [tsum_eq_sum (s := {0, 1})]
    · simp
    · intro k hk
      have hk2 : 2 ≤ k := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        omega
      rw [hNpow k hk2, smul_zero]
  have hexpA : NormedSpace.exp ((1 : ℝ) • A) = Real.exp 1 • (1 + N) := by
    rw [one_smul, hA_eq, Matrix.exp_add_of_commute 1 N (Commute.one_left N), hexpN]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp
    rw [h1, exp_smul_one, Matrix.smul_mul, Matrix.one_mul]
  have hentry : NormedSpace.exp ((1 : ℝ) • A) 0 1 = -Real.exp 1 := by
    rw [hexpA]
    simp [N]
  have hneg : NormedSpace.exp ((1 : ℝ) • A) 0 1 < 0 := by
    rw [hentry]
    linarith [Real.exp_pos 1]
  have hnotPos : ¬ (NormedSpace.exp ((1 : ℝ) • A)).IsEntrywiseNonneg := by
    intro h
    linarith [h 0 1]
  exact ⟨A, hnotM, hneg, hnotPos⟩

end Witnesses

end Matrix
