module

public import PaperLib.Dynamics.FixedPoints.FixedPointIndex
public import Mathlib.Basic.Sign.Defs

import PaperLib.Dynamics.FixedPoints.KuhnSimplex

/-!
# One-Dimensional Dyadic Fixed-Point Index and Real Brouwer Degree

This module constructs the concrete one-dimensional dyadic fixed-point index
`Dynamics.realFixedPointIndex` and Brouwer topological degree `Dynamics.realTopologicalDegree` on
$\mathbb{R}$ via Heaviside step-sign differences, registers canonical
`Dynamics.FixedPointIndexTheory ℝ` and `Dynamics.TopologicalDegreeTheory ℝ` instances, proves the
closed-form interval evaluation formulas `fixedPointIndex f (Ioo a b) = intervalStepDiff f a b` and
`brouwerTopologicalDegree f (Ioo a b) = intervalStepDiff (displacementMap f) a b`, and exhibits
valid and invalid dyadic cover witnesses on $\mathbb{R}$.

## Main declarations

- `Dynamics.posStepSign`, `Dynamics.intervalStepDiff`: Heaviside step indicator
  $\mathbf{1}_{(0, \infty)}(y) \in \mathbb{Z}$ and interval step difference $\Delta_f(a, b)$.
- `Dynamics.dyadicPt`, `Dynamics.dyadicIcc`, `Dynamics.dyadicCellIndex`, `Dynamics.dyadicIndexSum`,
  `Dynamics.dyadicRefine`, `Dynamics.IsDyadicIndexCover`: dyadic grid points and cells, cell index
  sums, binary refinement, and dyadic index covers.
- `Dynamics.realFixedPointIndex`, `Dynamics.isFixedPointIndex_real`,
  `Dynamics.instFixedPointIndexTheoryReal`, `Dynamics.realTopologicalDegree`,
  `Dynamics.isTopologicalDegree_real`, `Dynamics.instTopologicalDegreeTheoryReal`: concrete
  realization of the fixed-point index and Brouwer topological degree on $\mathbb{R}$.
- `Dynamics.realFixedPointIndex_Ioo_eq_intervalStepDiff`,
  `Dynamics.fixedPointIndex_Ioo_eq_intervalStepDiff`,
  `Dynamics.realTopologicalDegree_Ioo_eq`, `Dynamics.brouwerTopologicalDegree_Ioo_eq`: closed-form
  interval evaluation on $(a, b)$.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology

section StepSignAndDyadicGrid

/-- The one-dimensional Heaviside step indicator $\mathbf{1}_{(0, \infty)}(y) \in \mathbb{Z}$,
taking the value $1$ if $0 < y$ and $0$ if $y \le 0$. -/
noncomputable def posStepSign (y : ℝ) : ℤ := if SignType.sign y = 1 then 1 else 0

/-- Definitional equality for `Dynamics.posStepSign`. -/
theorem posStepSign_def (y : ℝ) : posStepSign y = if SignType.sign y = 1 then 1 else 0 := rfl

/-- Evaluation of `posStepSign` on a positive real number. -/
@[simp, grind =]
theorem posStepSign_of_pos {y : ℝ} (hy : 0 < y) : posStepSign y = 1 := by
  rw [posStepSign_def, sign_pos hy]; rfl

/-- Evaluation of `posStepSign` on a nonpositive real number. -/
@[simp, grind =]
theorem posStepSign_of_nonpos {y : ℝ} (hy : y ≤ 0) : posStepSign y = 0 := by
  rw [posStepSign_def]
  rcases hy.lt_or_eq with hlt | rfl
  · rw [sign_neg hlt]; decide
  · rw [sign_zero]; decide

/-- `posStepSign y = 1` if and only if `0 < y`. -/
@[simp, grind =]
theorem posStepSign_eq_one_iff {y : ℝ} : posStepSign y = 1 ↔ 0 < y := by
  rcases lt_or_ge 0 y with hy | hy
  · exact iff_of_true (posStepSign_of_pos hy) hy
  · exact iff_of_false (by rw [posStepSign_of_nonpos hy]; decide) (not_lt.mpr hy)

/-- `posStepSign y = 0` if and only if `y ≤ 0`. -/
@[simp, grind =]
theorem posStepSign_eq_zero_iff {y : ℝ} : posStepSign y = 0 ↔ y ≤ 0 := by
  rcases lt_or_ge 0 y with hy | hy
  · exact iff_of_false (by rw [posStepSign_of_pos hy]; decide) (not_le.mpr hy)
  · exact iff_of_true (posStepSign_of_nonpos hy) hy

/-- By the intermediate value theorem, a continuous real function $\varphi$ on $[a, b]$ ($a \le b$)
with no zeros on $[a, b]$ has constant `posStepSign` at the endpoints $a$ and $b$. -/
theorem posStepSign_eq_of_continuousOn_ne_zero {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Icc a b)) (hne : ∀ x ∈ Icc a b, φ x ≠ 0) :
    posStepSign (φ a) = posStepSign (φ b) := by
  have ha_ne : φ a ≠ 0 := hne a ⟨le_rfl, hab⟩
  have hb_ne : φ b ≠ 0 := hne b ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos <;>
    rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
  · rw [posStepSign_of_nonpos ha_neg.le, posStepSign_of_nonpos hb_neg.le]
  · obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc hab hcont ⟨ha_neg.le, hb_pos.le⟩
    exact False.elim (hne x hx_mem hx0)
  · obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc' hab hcont ⟨hb_neg.le, ha_pos.le⟩
    exact False.elim (hne x hx_mem hx0)
  · rw [posStepSign_of_pos ha_pos, posStepSign_of_pos hb_pos]

/-- The local one-dimensional fixed-point index contribution on $[a, b]$, defined as the
displacement step difference `posStepSign (b - f b) - posStepSign (a - f a)`. -/
noncomputable def intervalStepDiff (f : ℝ → ℝ) (a b : ℝ) : ℤ :=
  posStepSign (b - f b) - posStepSign (a - f a)

/-- Definitional equality for `Dynamics.intervalStepDiff`. -/
@[grind =]
theorem intervalStepDiff_def (f : ℝ → ℝ) (a b : ℝ) :
    intervalStepDiff f a b = posStepSign (b - f b) - posStepSign (a - f a) := rfl

/-- The interval step difference on a degenerate interval $[a, a]$ vanishes. -/
@[simp, grind =]
theorem intervalStepDiff_self (f : ℝ → ℝ) (a : ℝ) : intervalStepDiff f a a = 0 := sub_self _

/-- Exact algebraic telescoping of `intervalStepDiff` across adjacent intervals $[a, m]$ and
$[m, b]$. -/
@[simp, grind =]
theorem intervalStepDiff_add (f : ℝ → ℝ) (a m b : ℝ) :
    intervalStepDiff f a m + intervalStepDiff f m b = intervalStepDiff f a b := by
  rw [intervalStepDiff_def, intervalStepDiff_def, intervalStepDiff_def]; omega

/-- If $a \le b$, $f$ is continuous on $[a, b]$, and $\mathrm{Fix}(f) \cap [a, b] = \emptyset$,
then `intervalStepDiff f a b = 0`. -/
theorem intervalStepDiff_eq_zero_of_disjoint {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hdisj : fixedPoints f ∩ Icc a b = ∅) :
    intervalStepDiff f a b = 0 := by
  have heq : posStepSign (a - f a) = posStepSign (b - f b) :=
    posStepSign_eq_of_continuousOn_ne_zero hab (continuousOn_id.sub hcont) fun x hx h0 ↦ by
      have hfix : x ∈ fixedPoints f ∩ Icc a b := ⟨(sub_eq_zero.mp h0).symm, hx⟩
      rwa [hdisj] at hfix
  rw [intervalStepDiff_def, heq, sub_self]

/-- For a constant map $x \mapsto c$ with $c \in (a, b)$, `intervalStepDiff (fun _ ↦ c) a b = 1`. -/
theorem intervalStepDiff_const_of_mem_Ioo {a b c : ℝ} (hc : c ∈ Ioo a b) :
    intervalStepDiff (fun _ ↦ c) a b = 1 := by
  rw [intervalStepDiff_def, posStepSign_of_pos (sub_pos.mpr hc.2),
    posStepSign_of_nonpos (sub_nonpos.mpr hc.1.le), sub_zero]

/-- For a constant map $x \mapsto c$ with $a \le b$ and $c \notin [a, b]$,
`intervalStepDiff (fun _ ↦ c) a b = 0`. -/
theorem intervalStepDiff_const_of_notMem_Icc {a b c : ℝ} (hab : a ≤ b) (hc : c ∉ Icc a b) :
    intervalStepDiff (fun _ ↦ c) a b = 0 := by
  refine intervalStepDiff_eq_zero_of_disjoint hab continuousOn_const ?_
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hfix, hx⟩
  have hcx : c = x := hfix
  exact hc (hcx ▸ hx)

/-- The dyadic grid point $m \cdot 2^{-k} \in \mathbb{R}$ at scale $k \in \mathbb{N}$ and integer
index $m \in \mathbb{Z}$. -/
noncomputable def dyadicPt (k : ℕ) (m : ℤ) : ℝ := (m : ℝ) * ((2 : ℝ)⁻¹ ^ k)

/-- Evaluation formula for `Dynamics.dyadicPt`: `dyadicPt k m = m * 2⁻¹ ^ k`. -/
@[grind =]
theorem dyadicPt_apply (k : ℕ) (m : ℤ) : dyadicPt k m = (m : ℝ) * ((2 : ℝ)⁻¹ ^ k) := rfl

/-- At scale $k = 0$, `dyadicPt 0 m` is the integer $m$. -/
@[simp, grind =]
theorem dyadicPt_zero_left (m : ℤ) : dyadicPt 0 m = m := by simp [dyadicPt]

/-- At grid index $m = 0$, `dyadicPt k 0 = 0`. -/
@[simp, grind =]
theorem dyadicPt_zero_right (k : ℕ) : dyadicPt k 0 = 0 := by simp [dyadicPt]

/-- Order-embedding characterization: `dyadicPt k m ≤ dyadicPt k n` if and only if `m ≤ n`. -/
@[simp, grind =]
theorem dyadicPt_le_dyadicPt_iff (k : ℕ) (m n : ℤ) :
    dyadicPt k m ≤ dyadicPt k n ↔ m ≤ n := by
  rw [dyadicPt_apply, dyadicPt_apply, mul_le_mul_iff_left₀ (by positivity), Int.cast_le]

/-- `dyadicPt k` is monotone in the integer grid index $m$. -/
theorem dyadicPt_le_dyadicPt {k : ℕ} {m n : ℤ} (h : m ≤ n) : dyadicPt k m ≤ dyadicPt k n :=
  (dyadicPt_le_dyadicPt_iff k m n).mpr h

/-- `dyadicPt k m < dyadicPt k n` if and only if $m < n$. -/
@[simp, grind =]
theorem dyadicPt_lt_dyadicPt_iff (k : ℕ) (m n : ℤ) :
    dyadicPt k m < dyadicPt k n ↔ m < n := by
  rw [dyadicPt_apply, dyadicPt_apply, mul_lt_mul_iff_left₀ (by positivity), Int.cast_lt]

/-- `dyadicPt k` is strictly monotone in the integer grid index $m$. -/
theorem dyadicPt_lt_dyadicPt {k : ℕ} {m n : ℤ} (h : m < n) : dyadicPt k m < dyadicPt k n :=
  (dyadicPt_lt_dyadicPt_iff k m n).mpr h

/-- The length of a dyadic cell $[m \cdot 2^{-k}, (m + 1) \cdot 2^{-k}]$ is $2^{-k}$. -/
theorem dyadicPt_succ_sub (k : ℕ) (m : ℤ) : dyadicPt k (m + 1) - dyadicPt k m = (2 : ℝ)⁻¹ ^ k := by
  rw [dyadicPt_apply, dyadicPt_apply]; push_cast; ring

/-- Doubling the grid index at scale $k + 1$ gives the same dyadic point at scale $k$. -/
@[simp, grind =]
theorem dyadicPt_succ_two_mul (k : ℕ) (m : ℤ) : dyadicPt (k + 1) (2 * m) = dyadicPt k m := by
  rw [dyadicPt_apply, dyadicPt_apply]; push_cast; rw [pow_succ']; ring

/-- At scale $k + 1$, the grid index $2m + 2$ corresponds to $m + 1$ at scale $k$. -/
@[simp, grind =]
theorem dyadicPt_succ_two_mul_add_two (k : ℕ) (m : ℤ) :
    dyadicPt (k + 1) (2 * m + 2) = dyadicPt k (m + 1) := by
  rw [show (2 * m + 2 : ℤ) = 2 * (m + 1) by omega, dyadicPt_succ_two_mul]

/-- Multiplying `dyadicPt k m` by $2^k$ recovers the integer grid coordinate $m$. -/
@[simp, grind =]
theorem dyadicPt_mul_two_pow (k : ℕ) (m : ℤ) : dyadicPt k m * (2 : ℝ) ^ k = (m : ℝ) := by
  rw [dyadicPt_apply, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]

/-- Scaling the grid index by $2^r$ at scale $k + r$ preserves `dyadicPt`. -/
@[simp, grind =]
theorem dyadicPt_add_mul_two_pow (k r : ℕ) (n : ℤ) :
    dyadicPt (k + r) (n * (2 : ℤ) ^ r) = dyadicPt k n := by
  induction r generalizing k n with
  | zero => simp
  | succ r ih =>
    rw [show k + (r + 1) = (k + 1) + r by omega,
      show n * (2 : ℤ) ^ (r + 1) = (2 * n) * (2 : ℤ) ^ r by rw [pow_succ']; ring,
      ih (k + 1) (2 * n), dyadicPt_succ_two_mul]

/-- The compact dyadic cell $[m \cdot 2^{-k}, (m + 1) \cdot 2^{-k}] \subseteq \mathbb{R}$. -/
noncomputable def dyadicIcc (k : ℕ) (m : ℤ) : Set ℝ := Icc (dyadicPt k m) (dyadicPt k (m + 1))

/-- Definitional equality for `Dynamics.dyadicIcc`. -/
@[grind =]
theorem dyadicIcc_def (k : ℕ) (m : ℤ) : dyadicIcc k m = Icc (dyadicPt k m) (dyadicPt k (m + 1)) :=
  rfl

/-- Membership in the closed dyadic cell `dyadicIcc k m`. -/
@[simp, grind =]
theorem mem_dyadicIcc {k : ℕ} {m : ℤ} {x : ℝ} :
    x ∈ dyadicIcc k m ↔ dyadicPt k m ≤ x ∧ x ≤ dyadicPt k (m + 1) := Iff.rfl

/-- Every dyadic cell `dyadicIcc k m` is nonempty. -/
theorem dyadicIcc_nonempty (k : ℕ) (m : ℤ) : (dyadicIcc k m).Nonempty :=
  nonempty_Icc.mpr (dyadicPt_le_dyadicPt (by omega))

/-- The left endpoint `dyadicPt k m` belongs to `dyadicIcc k m`. -/
theorem left_mem_dyadicIcc (k : ℕ) (m : ℤ) : dyadicPt k m ∈ dyadicIcc k m :=
  ⟨le_rfl, dyadicPt_le_dyadicPt (by omega)⟩

/-- The right endpoint `dyadicPt k (m + 1)` belongs to `dyadicIcc k m`. -/
theorem right_mem_dyadicIcc (k : ℕ) (m : ℤ) : dyadicPt k (m + 1) ∈ dyadicIcc k m :=
  ⟨dyadicPt_le_dyadicPt (by omega), le_rfl⟩

/-- Any two points in `dyadicIcc k m` have distance at most $(1 / 2)^k$. -/
theorem dist_le_of_mem_dyadicIcc {k : ℕ} {m : ℤ} {x y : ℝ}
    (hx : x ∈ dyadicIcc k m) (hy : y ∈ dyadicIcc k m) : dist x y ≤ (1 / 2 : ℝ) ^ k := by
  rw [Real.dist_eq, abs_le]
  have hlen := dyadicPt_succ_sub k m
  have hhalf : (2 : ℝ)⁻¹ ^ k = (1 / 2 : ℝ) ^ k := by norm_num
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- Every dyadic cell `dyadicIcc (k + 1) n` is contained in `dyadicIcc k (n / 2)`. -/
theorem dyadicIcc_ediv_two_subset (k : ℕ) (n : ℤ) : dyadicIcc (k + 1) n ⊆ dyadicIcc k (n / 2) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [← dyadicPt_succ_two_mul k (n / 2)]
    exact (dyadicPt_le_dyadicPt (by omega)).trans hx.1
  · rw [← dyadicPt_succ_two_mul_add_two k (n / 2)]
    exact hx.2.trans (dyadicPt_le_dyadicPt (by omega))

end StepSignAndDyadicGrid

section DyadicCoversAndRefinement

/-- The fixed-point index contribution of a single dyadic cell `dyadicIcc k m`. -/
noncomputable def dyadicCellIndex (f : ℝ → ℝ) (k : ℕ) (m : ℤ) : ℤ :=
  intervalStepDiff f (dyadicPt k m) (dyadicPt k (m + 1))

/-- Definitional equality for `Dynamics.dyadicCellIndex`. -/
@[grind =]
theorem dyadicCellIndex_def (f : ℝ → ℝ) (k : ℕ) (m : ℤ) :
    dyadicCellIndex f k m = intervalStepDiff f (dyadicPt k m) (dyadicPt k (m + 1)) := rfl

/-- Subdividing a dyadic cell `m` at scale $k$ into `2 * m` and `2 * m + 1` at scale $k + 1$
preserves the cell index sum. -/
theorem dyadicCellIndex_eq_add_succ (f : ℝ → ℝ) (k : ℕ) (m : ℤ) :
    dyadicCellIndex f k m =
      dyadicCellIndex f (k + 1) (2 * m) + dyadicCellIndex f (k + 1) (2 * m + 1) := by
  rw [dyadicCellIndex_def, dyadicCellIndex_def, dyadicCellIndex_def,
    show (2 * m + 1 + 1 : ℤ) = 2 * m + 2 by omega, intervalStepDiff_add,
    dyadicPt_succ_two_mul, dyadicPt_succ_two_mul_add_two]

/-- The sum of `dyadicCellIndex f k m` over a finite set of grid cells $M \subseteq \mathbb{Z}$. -/
noncomputable def dyadicIndexSum (f : ℝ → ℝ) (k : ℕ) (M : Finset ℤ) : ℤ :=
  ∑ m ∈ M, dyadicCellIndex f k m

/-- Definitional equality for `Dynamics.dyadicIndexSum`. -/
theorem dyadicIndexSum_def (f : ℝ → ℝ) (k : ℕ) (M : Finset ℤ) :
    dyadicIndexSum f k M = ∑ m ∈ M, dyadicCellIndex f k m := rfl

/-- Over the empty cell set $\emptyset$, `dyadicIndexSum` vanishes. -/
@[simp, grind =]
theorem dyadicIndexSum_empty (f : ℝ → ℝ) (k : ℕ) : dyadicIndexSum f k ∅ = 0 := rfl

/-- Binary refinement of a finite set of dyadic cell indices $M \subseteq \mathbb{Z}$ from scale $k$
to scale $k + 1$, replacing each $m \in M$ by $\{2m, 2m + 1\}$. -/
def dyadicRefine (M : Finset ℤ) : Finset ℤ := M.biUnion fun m ↦ {2 * m, 2 * m + 1}

/-- Definitional equality for `Dynamics.dyadicRefine`. -/
theorem dyadicRefine_def (M : Finset ℤ) : dyadicRefine M = M.biUnion fun m ↦ {2 * m, 2 * m + 1} :=
  rfl

/-- Binary refinement of the empty cell set is empty. -/
@[simp, grind =]
theorem dyadicRefine_empty : dyadicRefine ∅ = ∅ := rfl

/-- Membership in `dyadicRefine M`: $n \in \mathcal{R}(M) \iff \lfloor n / 2 \rfloor \in M$. -/
@[simp, grind =]
theorem mem_dyadicRefine {M : Finset ℤ} {n : ℤ} : n ∈ dyadicRefine M ↔ n / 2 ∈ M := by
  simp only [dyadicRefine_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun hm ↦ ⟨n / 2, hm, by omega⟩⟩
  rintro ⟨m, hm, rfl | rfl⟩
  · simpa [Int.mul_ediv_cancel_left m (by decide : (2 : ℤ) ≠ 0)] using hm
  · rwa [show (2 * m + 1) / 2 = m by omega]

/-- Refining $M$ via `dyadicRefine` preserves `dyadicIndexSum`. -/
theorem dyadicIndexSum_dyadicRefine (f : ℝ → ℝ) (k : ℕ) (M : Finset ℤ) :
    dyadicIndexSum f (k + 1) (dyadicRefine M) = dyadicIndexSum f k M := by
  rw [dyadicIndexSum_def, dyadicIndexSum_def, dyadicRefine_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_pair (by omega), ← dyadicCellIndex_eq_add_succ]
  · intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    omega

/-- Iterating `dyadicRefine` $r$ times preserves `dyadicIndexSum`. -/
theorem dyadicIndexSum_iterate_dyadicRefine (f : ℝ → ℝ) (k r : ℕ) (M : Finset ℤ) :
    dyadicIndexSum f (k + r) (dyadicRefine^[r] M) = dyadicIndexSum f k M := by
  induction r generalizing k M with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, show k + (r + 1) = (k + 1) + r by omega,
      ih (k + 1) (dyadicRefine M), dyadicIndexSum_dyadicRefine]

/-- A pair $(k, M)$ is a dyadic index cover for $(f, U)$ on $\mathbb{R}$ if every cell
`dyadicIcc k m` ($m \in M$) lies in $U$ and every cell `dyadicIcc k m` ($m \in \mathbb{Z}$) meeting
$\mathrm{Fix}(f) \cap U$ belongs to $M$. -/
def IsDyadicIndexCover (f : ℝ → ℝ) (U : Set ℝ) (k : ℕ) (M : Finset ℤ) : Prop :=
  (∀ m ∈ M, dyadicIcc k m ⊆ U) ∧
    (∀ m : ℤ, (fixedPoints f ∩ U ∩ dyadicIcc k m).Nonempty → m ∈ M)

/-- Characterization of `Dynamics.IsDyadicIndexCover` by its defining conjunction. -/
@[simp, grind =]
theorem isDyadicIndexCover_iff (f : ℝ → ℝ) (U : Set ℝ) (k : ℕ) (M : Finset ℤ) :
    IsDyadicIndexCover f U k M ↔
      (∀ m ∈ M, dyadicIcc k m ⊆ U) ∧
        (∀ m : ℤ, (fixedPoints f ∩ U ∩ dyadicIcc k m).Nonempty → m ∈ M) := Iff.rfl

/-- Every cell `dyadicIcc k m` with `m ∈ M` in a dyadic index cover lies inside `U`. -/
theorem IsDyadicIndexCover.dyadicIcc_subset {f : ℝ → ℝ} {U : Set ℝ} {k : ℕ} {M : Finset ℤ}
    (h : IsDyadicIndexCover f U k M) {m : ℤ} (hm : m ∈ M) : dyadicIcc k m ⊆ U := h.1 m hm

/-- Any cell index `m` whose cell meets `fixedPoints f ∩ U` belongs to a dyadic index cover `M`. -/
theorem IsDyadicIndexCover.mem_of_nonempty {f : ℝ → ℝ} {U : Set ℝ} {k : ℕ} {M : Finset ℤ}
    (h : IsDyadicIndexCover f U k M) {m : ℤ}
    (hm : (fixedPoints f ∩ U ∩ dyadicIcc k m).Nonempty) : m ∈ M := h.2 m hm

/-- Binary refinement `dyadicRefine` preserves `IsDyadicIndexCover`. -/
theorem IsDyadicIndexCover.refine {f : ℝ → ℝ} {U : Set ℝ} {k : ℕ} {M : Finset ℤ}
    (h : IsDyadicIndexCover f U k M) : IsDyadicIndexCover f U (k + 1) (dyadicRefine M) := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [mem_dyadicRefine] at hn; exact (dyadicIcc_ediv_two_subset k n).trans (h.1 (n / 2) hn)
  · rw [mem_dyadicRefine]
    exact h.2 (n / 2) (hn.mono (inter_subset_inter_right _ (dyadicIcc_ediv_two_subset k n)))

/-- Iterated refinement `dyadicRefine^[r]` preserves `IsDyadicIndexCover`. -/
theorem IsDyadicIndexCover.iterate_refine {f : ℝ → ℝ} {U : Set ℝ} {k : ℕ} {M : Finset ℤ}
    (h : IsDyadicIndexCover f U k M) (r : ℕ) :
    IsDyadicIndexCover f U (k + r) (dyadicRefine^[r] M) := by
  induction r generalizing k M with
  | zero => simpa using h
  | succ r ih =>
    rw [Function.iterate_succ_apply, show k + (r + 1) = (k + 1) + r by omega]; exact ih h.refine

/-- The intersection of two dyadic index covers at the same scale $k$ is a dyadic index cover. -/
theorem IsDyadicIndexCover.inter {f : ℝ → ℝ} {U : Set ℝ} {k : ℕ} {M₁ M₂ : Finset ℤ}
    (h₁ : IsDyadicIndexCover f U k M₁) (h₂ : IsDyadicIndexCover f U k M₂) :
    IsDyadicIndexCover f U k (M₁ ∩ M₂) :=
  ⟨fun m hm ↦ h₁.1 m (Finset.mem_of_mem_inter_left hm),
    fun m hm ↦ Finset.mem_inter.mpr ⟨h₁.2 m hm, h₂.2 m hm⟩⟩

/-- If $M_1 \subseteq M_2$ are dyadic index covers for $(f, U)$ at scale $k$ and $f$ is continuous
on $U$, then `dyadicIndexSum f k M₁ = dyadicIndexSum f k M₂`. -/
theorem dyadicIndexSum_eq_of_subset_of_isDyadicIndexCover {f : ℝ → ℝ} {U : Set ℝ} {k : ℕ}
    {M₁ M₂ : Finset ℤ} (hf : ContinuousOn f U) (hsub : M₁ ⊆ M₂)
    (h₁ : IsDyadicIndexCover f U k M₁) (h₂ : IsDyadicIndexCover f U k M₂) :
    dyadicIndexSum f k M₁ = dyadicIndexSum f k M₂ := by
  rw [dyadicIndexSum_def, dyadicIndexSum_def]
  refine Finset.sum_subset hsub fun m hm₂ hm₁ ↦ ?_
  have hdisj : fixedPoints f ∩ dyadicIcc k m = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    exact fun x ⟨hx_fix, hx_cell⟩ ↦ hm₁ (h₁.2 m ⟨x, ⟨hx_fix, h₂.1 m hm₂ hx_cell⟩, hx_cell⟩)
  exact intervalStepDiff_eq_zero_of_disjoint (dyadicPt_le_dyadicPt (by omega))
    (hf.mono (h₂.1 m hm₂)) hdisj

/-- Any two dyadic index covers $M_1, M_2$ for $(f, U)$ at the same scale $k$ give equal
`dyadicIndexSum`. -/
theorem dyadicIndexSum_eq_of_isDyadicIndexCover_same {f : ℝ → ℝ} {U : Set ℝ} {k : ℕ}
    {M₁ M₂ : Finset ℤ} (hf : ContinuousOn f U)
    (h₁ : IsDyadicIndexCover f U k M₁) (h₂ : IsDyadicIndexCover f U k M₂) :
    dyadicIndexSum f k M₁ = dyadicIndexSum f k M₂ := by
  have hinter := h₁.inter h₂
  rw [← dyadicIndexSum_eq_of_subset_of_isDyadicIndexCover hf Finset.inter_subset_left hinter h₁,
    ← dyadicIndexSum_eq_of_subset_of_isDyadicIndexCover hf Finset.inter_subset_right hinter h₂]

/-- Any two dyadic index covers $(k_1, M_1)$ and $(k_2, M_2)$ for $(f, U)$ give equal
`dyadicIndexSum`. -/
theorem dyadicIndexSum_eq_of_isDyadicIndexCover {f : ℝ → ℝ} {U : Set ℝ} {k₁ k₂ : ℕ}
    {M₁ M₂ : Finset ℤ} (hf : ContinuousOn f U)
    (h₁ : IsDyadicIndexCover f U k₁ M₁) (h₂ : IsDyadicIndexCover f U k₂ M₂) :
    dyadicIndexSum f k₁ M₁ = dyadicIndexSum f k₂ M₂ := by
  rw [← dyadicIndexSum_iterate_dyadicRefine f k₁ k₂ M₁,
    ← dyadicIndexSum_iterate_dyadicRefine f k₂ k₁ M₂]
  have hcomm : k₂ + k₁ = k₁ + k₂ := add_comm k₂ k₁
  have h₂' : IsDyadicIndexCover f U (k₁ + k₂) (dyadicRefine^[k₁] M₂) :=
    hcomm ▸ h₂.iterate_refine k₁
  rw [show dyadicIndexSum f (k₂ + k₁) (dyadicRefine^[k₁] M₂) =
      dyadicIndexSum f (k₁ + k₂) (dyadicRefine^[k₁] M₂) by rw [hcomm]]
  exact dyadicIndexSum_eq_of_isDyadicIndexCover_same hf (h₁.iterate_refine k₂) h₂'

end DyadicCoversAndRefinement

section RealFixedPointIndexAndDegree

/-- The bounding box `[- (N + 1) * 2^k, (N + 1) * 2^k]` of integer dyadic indices at scale $k$. -/
def dyadicBox (k N : ℕ) : Finset ℤ := Finset.Icc (-((N : ℤ) + 1) * 2 ^ k) (((N : ℤ) + 1) * 2 ^ k)

/-- Definitional equality for `Dynamics.dyadicBox`. -/
theorem dyadicBox_def (k N : ℕ) :
    dyadicBox k N = Finset.Icc (-((N : ℤ) + 1) * 2 ^ k) (((N : ℤ) + 1) * 2 ^ k) := rfl

/-- Membership characterization for `Dynamics.dyadicBox`. -/
@[simp, grind =]
theorem mem_dyadicBox {k N : ℕ} {m : ℤ} :
    m ∈ dyadicBox k N ↔ -((N : ℤ) + 1) * 2 ^ k ≤ m ∧ m ≤ ((N : ℤ) + 1) * 2 ^ k := Finset.mem_Icc

/-- If $|x| \le N$ and `x ∈ dyadicIcc k m`, then `m ∈ dyadicBox k N`. -/
theorem mem_dyadicBox_of_abs_le {k N : ℕ} {m : ℤ} {x : ℝ} (hx : |x| ≤ N) (hm : x ∈ dyadicIcc k m) :
    m ∈ dyadicBox k N := by
  rw [mem_dyadicBox]
  have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hx1 : -(N : ℝ) ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ (N : ℝ) := (abs_le.mp hx).2
  have hm1 : (m : ℝ) ≤ x * (2 : ℝ) ^ k := by
    have h := mul_le_mul_of_nonneg_right hm.1 h2k; rwa [dyadicPt_mul_two_pow] at h
  have hm2 : x * (2 : ℝ) ^ k ≤ (m : ℝ) + 1 := by
    have h := mul_le_mul_of_nonneg_right hm.2 h2k
    rw [dyadicPt_mul_two_pow] at h; exact_mod_cast h
  have hlo : ((-((N : ℤ) + 1) * 2 ^ k : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; nlinarith
  have hhi : (m : ℝ) ≤ ((((N : ℤ) + 1) * 2 ^ k : ℤ) : ℝ) := by push_cast; nlinarith
  exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩

/-- The finite set of dyadic indices `m ∈ dyadicBox k N` whose closed cell `dyadicIcc k m`
intersects $K$. -/
noncomputable def dyadicActiveCells (K : Set ℝ) (k N : ℕ) : Finset ℤ :=
  (dyadicBox k N).filter fun m ↦ (K ∩ dyadicIcc k m).encard ≠ 0

/-- Definitional equality for `Dynamics.dyadicActiveCells`. -/
theorem dyadicActiveCells_def (K : Set ℝ) (k N : ℕ) :
    dyadicActiveCells K k N = (dyadicBox k N).filter fun m ↦ (K ∩ dyadicIcc k m).encard ≠ 0 := rfl

/-- If $\forall x \in K,\ |x| \le N$, then `m ∈ dyadicActiveCells K k N` iff
`(K ∩ dyadicIcc k m).Nonempty`. -/
theorem mem_dyadicActiveCells_iff {K : Set ℝ} {k N : ℕ} (hK : ∀ x ∈ K, |x| ≤ N) (m : ℤ) :
    m ∈ dyadicActiveCells K k N ↔ (K ∩ dyadicIcc k m).Nonempty := by
  rw [dyadicActiveCells_def, Finset.mem_filter, encard_ne_zero]
  exact ⟨fun h ↦ h.2, fun ⟨x, hxK, hxm⟩ ↦ ⟨mem_dyadicBox_of_abs_le (hK x hxK) hxm, x, hxK, hxm⟩⟩

/-- For any compact $K \subseteq U$ with $U \subseteq \mathbb{R}$ open, there exist $k, N \in
\mathbb{N}$ such that $|x| \le N$ on $K$ and every cell `dyadicIcc k m` meeting $K$ lies in $U$. -/
theorem exists_dyadicScale_and_bound {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ k N : ℕ, (∀ x ∈ K, |x| ≤ N) ∧
      ∀ m : ℤ, (K ∩ dyadicIcc k m).Nonempty → dyadicIcc k m ⊆ U := by
  obtain ⟨δ, hδ, hleb⟩ :=
    Metric.uniformity_basis_dist.lebesgue_number_lemma_nhds (U := fun _ ↦ U) hK
      fun x hx ↦ hU.mem_nhds (hKU hx)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨k, N, fun x hx ↦ ?_, fun m ⟨x, hxK, hxm⟩ y hym ↦ ?_⟩
  · exact (show |x| ≤ R by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx).trans hN
  · obtain ⟨_, hball⟩ := hleb x hxK
    exact hball (SetRel.mem_ball.mpr
      (show dist y x < δ from (dist_le_of_mem_dyadicIcc hym hxm).trans_lt hk))

/-- `dyadicActiveCells K k N` forms a dyadic index cover for $(f, U)$ whenever
$\mathrm{Fix}(f) \cap U \subseteq K \subseteq [-N, N]$ and cells meeting $K$ lie in $U$. -/
theorem isDyadicIndexCover_dyadicActiveCells {f : ℝ → ℝ} {K U : Set ℝ} {k N : ℕ}
    (hfix : fixedPoints f ∩ U ⊆ K)
    (hsub : ∀ m : ℤ, (K ∩ dyadicIcc k m).Nonempty → dyadicIcc k m ⊆ U)
    (hN : ∀ x ∈ K, |x| ≤ N) : IsDyadicIndexCover f U k (dyadicActiveCells K k N) := by
  refine ⟨fun m hm ↦ hsub m ((mem_dyadicActiveCells_iff hN m).mp hm), fun m hm ↦ ?_⟩
  rw [mem_dyadicActiveCells_iff hN]; exact hm.mono (inter_subset_inter_left _ hfix)

/-- Every $1$-admissible pair $(f, U)$ on $\mathbb{R}$ admits a dyadic index cover $(k, M)$. -/
theorem IsIterateAdmissiblePair.exists_isDyadicIndexCover {f : ℝ → ℝ} {U : Set ℝ}
    (hf : IsIterateAdmissiblePair 1 f U) :
    ∃ p : ℕ × Finset ℤ, IsDyadicIndexCover f U p.1 p.2 := by
  obtain ⟨k, N, hN, hsub⟩ := exists_dyadicScale_and_bound hf.isCompact hf.isOpen hf.subset
  refine ⟨(k, dyadicActiveCells (iterateFixedLocus 1 f U) k N), ?_⟩
  exact isDyadicIndexCover_dyadicActiveCells
    (by rw [hf.iterateFixedLocus_one_eq_fixedPoints_inter]) hsub hN

/-- Concrete one-dimensional fixed-point index on $\mathbb{R}$, defined on any pair $(f, U)$
admitting a dyadic index cover $(k, M)$ as `dyadicIndexSum f k M` (and $0$ otherwise). -/
noncomputable def realFixedPointIndex (f : ℝ → ℝ) (U : Set ℝ) : ℤ :=
  if h : {p : ℕ × Finset ℤ | IsDyadicIndexCover f U p.1 p.2}.encard ≠ 0 then
    dyadicIndexSum f (nonempty_of_encard_ne_zero h).choose.1
      (nonempty_of_encard_ne_zero h).choose.2
  else 0

/-- Definitional equality for `Dynamics.realFixedPointIndex`. -/
theorem realFixedPointIndex_def (f : ℝ → ℝ) (U : Set ℝ) :
    realFixedPointIndex f U =
      if h : {p : ℕ × Finset ℤ | IsDyadicIndexCover f U p.1 p.2}.encard ≠ 0 then
        dyadicIndexSum f (nonempty_of_encard_ne_zero h).choose.1
          (nonempty_of_encard_ne_zero h).choose.2
      else 0 := rfl

/-- For any map $f : \mathbb{R} \to \mathbb{R}$ continuous on $U$ and any dyadic index cover
$(k, M)$ for $(f, U)$, `realFixedPointIndex f U = dyadicIndexSum f k M`. -/
theorem realFixedPointIndex_eq_of_isDyadicIndexCover {f : ℝ → ℝ} {U : Set ℝ}
    (hf : ContinuousOn f U) {k : ℕ} {M : Finset ℤ} (hM : IsDyadicIndexCover f U k M) :
    realFixedPointIndex f U = dyadicIndexSum f k M := by
  have hex : {p : ℕ × Finset ℤ | IsDyadicIndexCover f U p.1 p.2}.encard ≠ 0 :=
    encard_ne_zero.mpr ⟨(k, M), hM⟩
  rw [realFixedPointIndex_def]; split_ifs
  exact dyadicIndexSum_eq_of_isDyadicIndexCover hf (nonempty_of_encard_ne_zero hex).choose_spec hM

/-- For any $c \in U$ with $U \subseteq \mathbb{R}$ open, there exist $k \in \mathbb{N}$ and
$m_0 \in \mathbb{Z}$ with $c \in (x_{k, m_0}, x_{k, m_0+2})$ and
$[x_{k, m_0}, x_{k, m_0+2}] \subseteq U$. -/
theorem exists_dyadicPair_mem_Ioo_subset {U : Set ℝ} (hU : IsOpen U) {c : ℝ} (hc : c ∈ U) :
    ∃ k : ℕ, ∃ m₀ : ℤ, c ∈ Ioo (dyadicPt k m₀) (dyadicPt k (m₀ + 2)) ∧
      Icc (dyadicPt k m₀) (dyadicPt k (m₀ + 2)) ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2k_inv : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hcancel : c * (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = c := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
  let m₀ : ℤ := ⌊c * (2 : ℝ) ^ k⌋ - 1
  have hm₀_lt : dyadicPt k m₀ < c := by
    have hfl : (m₀ : ℝ) < c * (2 : ℝ) ^ k := by
      have h := Int.floor_le (c * (2 : ℝ) ^ k)
      have hm0 : (m₀ : ℝ) = (⌊c * (2 : ℝ) ^ k⌋ : ℝ) - 1 := by push_cast [m₀]; ring
      linarith
    have h := mul_lt_mul_of_pos_right hfl h2k_inv; rwa [hcancel] at h
  have hc_lt : c < dyadicPt k (m₀ + 2) := by
    have hlt : c * (2 : ℝ) ^ k < ((m₀ + 2 : ℤ) : ℝ) := by
      have h := Int.lt_floor_add_one (c * (2 : ℝ) ^ k)
      have hm2 : ((m₀ + 2 : ℤ) : ℝ) = (⌊c * (2 : ℝ) ^ k⌋ : ℝ) + 1 := by push_cast [m₀]; ring
      linarith
    have h := mul_lt_mul_of_pos_right hlt h2k_inv; rwa [hcancel] at h
  have hlen : dyadicPt k (m₀ + 2) - dyadicPt k m₀ = 2 * (1 / 2 : ℝ) ^ k := by
    have h1 := dyadicPt_succ_sub k m₀
    have h2 := dyadicPt_succ_sub k (m₀ + 1)
    rw [show m₀ + 1 + 1 = m₀ + 2 by ring] at h2
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  refine ⟨k, m₀, ⟨hm₀_lt, hc_lt⟩, fun x hx ↦ hball (Metric.mem_ball.mpr ?_)⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

/-- Constant-map normalization inside $U$ for `realFixedPointIndex`. -/
theorem realFixedPointIndex_norm_in {U : Set ℝ} {c : ℝ} (hU : IsOpen U) (hc : c ∈ U) :
    realFixedPointIndex (fun _ ↦ c) U = 1 := by
  obtain ⟨k, m₀, hc_Ioo, hsub⟩ := exists_dyadicPair_mem_Ioo_subset hU hc
  have hcov : IsDyadicIndexCover (fun _ ↦ c) U k {m₀, m₀ + 1} := by
    refine ⟨fun m hm x hx ↦ ?_, fun m ⟨x, ⟨hx_fix, _⟩, hx_cell⟩ ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hsub ⟨hx.1, hx.2.trans (dyadicPt_le_dyadicPt (by omega))⟩
      · exact hsub ⟨(dyadicPt_le_dyadicPt (by omega)).trans hx.1, by simpa [add_assoc] using hx.2⟩
    · have hxc : c = x := hx_fix; subst hxc
      have h1 := (dyadicPt_lt_dyadicPt_iff k m₀ (m + 1)).mp (hc_Ioo.1.trans_le hx_cell.2)
      have h2 := (dyadicPt_lt_dyadicPt_iff k m (m₀ + 2)).mp (hx_cell.1.trans_lt hc_Ioo.2)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [realFixedPointIndex_eq_of_isDyadicIndexCover continuousOn_const hcov,
    dyadicIndexSum_def, Finset.sum_pair (by omega), dyadicCellIndex_def, dyadicCellIndex_def,
    show m₀ + 1 + 1 = m₀ + 2 by ring, intervalStepDiff_add,
    intervalStepDiff_const_of_mem_Ioo hc_Ioo]

/-- Constant-map normalization outside $\overline{U}$ for `realFixedPointIndex`. -/
theorem realFixedPointIndex_norm_out {U : Set ℝ} {c : ℝ} (hc : c ∉ closure U) :
    realFixedPointIndex (fun _ ↦ c) U = 0 := by
  have hcU : c ∉ U := fun h ↦ hc (subset_closure h)
  have hcov : IsDyadicIndexCover (fun _ ↦ c) U 0 ∅ :=
    ⟨fun _ hm ↦ False.elim (Finset.notMem_empty _ hm), fun _ ⟨_, ⟨hx_fix, hxU⟩, _⟩ ↦
      False.elim (hcU ((show c = _ from hx_fix).symm ▸ hxU))⟩
  rw [realFixedPointIndex_eq_of_isDyadicIndexCover continuousOn_const hcov, dyadicIndexSum_empty]

/-- Disjoint domains induce disjoint dyadic index covers at the same scale $k$. -/
theorem IsDyadicIndexCover.disjoint_of_disjoint {f : ℝ → ℝ} {U₁ U₂ : Set ℝ} {k : ℕ}
    {M₁ M₂ : Finset ℤ} (hdisj : Disjoint U₁ U₂)
    (h₁ : IsDyadicIndexCover f U₁ k M₁) (h₂ : IsDyadicIndexCover f U₂ k M₂) : Disjoint M₁ M₂ := by
  refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
  obtain ⟨x, hx⟩ := dyadicIcc_nonempty k m
  exact hdisj.le_bot ⟨h₁.1 m hm₁ hx, h₂.1 m hm₂ hx⟩

/-- Union of dyadic index covers at the same scale $k$ covering $\mathrm{Fix}(f) \cap U$. -/
theorem IsDyadicIndexCover.union_of_disjoint {f : ℝ → ℝ} {U U₁ U₂ : Set ℝ} {k : ℕ}
    {M₁ M₂ : Finset ℤ} (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U)
    (hfix : fixedPoints f ∩ U ⊆ U₁ ∪ U₂)
    (h₁ : IsDyadicIndexCover f U₁ k M₁) (h₂ : IsDyadicIndexCover f U₂ k M₂) :
    IsDyadicIndexCover f U k (M₁ ∪ M₂) := by
  refine ⟨fun m hm ↦ ?_, fun m ⟨x, hxU, hxm⟩ ↦ ?_⟩
  · exact (Finset.mem_union.mp hm).elim (fun hm₁ ↦ (h₁.1 m hm₁).trans hsub₁)
      (fun hm₂ ↦ (h₂.1 m hm₂).trans hsub₂)
  · exact (hfix hxU).elim (fun hx₁ ↦ Finset.mem_union_left _ (h₁.2 m ⟨x, ⟨hxU.1, hx₁⟩, hxm⟩))
      (fun hx₂ ↦ Finset.mem_union_right _ (h₂.2 m ⟨x, ⟨hxU.1, hx₂⟩, hxm⟩))

/-- Binary domain additivity of `realFixedPointIndex` on disjoint open subsets. -/
theorem realFixedPointIndex_additivity {f : ℝ → ℝ} {U U₁ U₂ : Set ℝ}
    (hf : IsIterateAdmissiblePair 1 f U) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : U₁ ⊆ U) (hsub₂ : U₂ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hfix : iterateFixedLocus 1 f U ⊆ U₁ ∪ U₂) :
    realFixedPointIndex f U = realFixedPointIndex f U₁ + realFixedPointIndex f U₂ := by
  have hfix' : fixedPoints f ∩ U ⊆ U₁ ∪ U₂ := hf.iterateFixedLocus_one_eq_fixedPoints_inter ▸ hfix
  obtain ⟨⟨k₁, M₁⟩, hM₁⟩ :=
    (hf.of_subset_union_disjoint_left hU₁ hU₂ hsub₁ hdisj hfix').exists_isDyadicIndexCover
  obtain ⟨⟨k₂, M₂⟩, hM₂⟩ :=
    (hf.of_subset_union_disjoint_right hU₁ hU₂ hsub₂ hdisj hfix').exists_isDyadicIndexCover
  have hM₁' : IsDyadicIndexCover f U₁ (k₁ + k₂) (dyadicRefine^[k₂] M₁) := hM₁.iterate_refine k₂
  have hM₂' : IsDyadicIndexCover f U₂ (k₁ + k₂) (dyadicRefine^[k₁] M₂) :=
    add_comm k₂ k₁ ▸ hM₂.iterate_refine k₁
  have hdisjM := IsDyadicIndexCover.disjoint_of_disjoint hdisj hM₁' hM₂'
  have hM_union := IsDyadicIndexCover.union_of_disjoint hsub₁ hsub₂ hfix' hM₁' hM₂'
  have hcont : ContinuousOn f U := by simpa using hf.continuousOn.mono subset_closure
  rw [realFixedPointIndex_eq_of_isDyadicIndexCover hcont hM_union,
    realFixedPointIndex_eq_of_isDyadicIndexCover (hcont.mono hsub₁) hM₁',
    realFixedPointIndex_eq_of_isDyadicIndexCover (hcont.mono hsub₂) hM₂',
    dyadicIndexSum_def, dyadicIndexSum_def, dyadicIndexSum_def, Finset.sum_union hdisjM]

/-- Along a $1$-admissible homotopy $H$, any $p \in U$ outside the spatial projection of
`homotopyIterateFixedLocus 1 H U` has `posStepSign (p - H 0 p) = posStepSign (p - H 1 p)`. -/
theorem posStepSign_homotopy_eq_of_notMem {H : ℝ → ℝ → ℝ} {U : Set ℝ}
    (hH : IsIterateAdmissibleHomotopy 1 H U) {p : ℝ} (hpU : p ∈ U)
    (hpK : p ∉ Prod.snd '' homotopyIterateFixedLocus 1 H U) :
    posStepSign (p - H 0 p) = posStepSign (p - H 1 p) := by
  refine posStepSign_eq_of_continuousOn_ne_zero (φ := fun t ↦ p - H t p) zero_le_one ?_ ?_
  · have hH1 : ContinuousOn (fun q : ℝ × ℝ ↦ H q.1 q.2) (Icc 0 1 ×ˢ closure U) := by
      simpa using hH.continuousOn
    have hemb : Continuous fun t : ℝ ↦ (t, p) := continuous_id.prodMk continuous_const
    exact continuousOn_const.sub (hH1.comp hemb.continuousOn fun t ht ↦ ⟨ht, subset_closure hpU⟩)
  · intro t ht hzero
    exact hpK ⟨(t, p), mem_homotopyIterateFixedLocus _ _ _ _ |>.mpr
      ⟨ht, subset_closure hpU, (sub_eq_zero.mp hzero).symm⟩, rfl⟩

/-- Homotopy invariance of `realFixedPointIndex`. -/
theorem realFixedPointIndex_homotopy {H : ℝ → ℝ → ℝ} {U : Set ℝ}
    (hH : IsIterateAdmissibleHomotopy 1 H U) :
    realFixedPointIndex (H 0) U = realFixedPointIndex (H 1) U := by
  let K := Prod.snd '' homotopyIterateFixedLocus 1 H U
  have hK_comp : IsCompact K := hH.isCompact.image continuous_snd
  have hKU : K ⊆ U := by rintro x ⟨p, hp, rfl⟩; exact (hH.subset hp).2
  obtain ⟨k, N, hN, hsub⟩ := exists_dyadicScale_and_bound hK_comp hH.isOpen hKU
  let M := dyadicActiveCells K k N
  have hcov (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsDyadicIndexCover (H t) U k M :=
    isDyadicIndexCover_dyadicActiveCells (fun x ⟨hx_fix, hxU⟩ ↦
      ⟨(t, x), mem_homotopyIterateFixedLocus _ _ _ _ |>.mpr ⟨ht, subset_closure hxU, hx_fix⟩,
        rfl⟩) hsub hN
  have hH1 : ContinuousOn (fun q : ℝ × ℝ ↦ H q.1 q.2) (Icc 0 1 ×ˢ closure U) := by
    simpa using hH.continuousOn
  have hcont (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousOn (H t) U :=
    hH1.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨ht, subset_closure hx⟩
  rw [realFixedPointIndex_eq_of_isDyadicIndexCover
      (hcont 0 (left_mem_Icc.mpr zero_le_one)) (hcov 0 (left_mem_Icc.mpr zero_le_one)),
    realFixedPointIndex_eq_of_isDyadicIndexCover
      (hcont 1 (right_mem_Icc.mpr zero_le_one)) (hcov 1 (right_mem_Icc.mpr zero_le_one)),
    dyadicIndexSum_def, dyadicIndexSum_def]
  simp_rw [dyadicCellIndex_def, intervalStepDiff_def]
  rw [finset_sum_sub_shift (fun m ↦ posStepSign (dyadicPt k m - H 0 (dyadicPt k m))) 1 M,
    finset_sum_sub_shift (fun m ↦ posStepSign (dyadicPt k m - H 1 (dyadicPt k m))) 1 M]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    refine posStepSign_homotopy_eq_of_notMem hH
      (hsub m ((mem_dyadicActiveCells_iff hN m).mp hm.1) (right_mem_dyadicIcc k m)) fun hpK ↦ ?_
    exact hm.2 ((mem_dyadicActiveCells_iff hN (m + 1)).mpr ⟨_, hpK, left_mem_dyadicIcc k (m + 1)⟩)
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    refine posStepSign_homotopy_eq_of_notMem hH
      (hsub m ((mem_dyadicActiveCells_iff hN m).mp hm.1) (left_mem_dyadicIcc k m)) fun hpK ↦ ?_
    have hmem : dyadicPt k m ∈ dyadicIcc k (m - 1) := by simp [sub_add_cancel]
    exact hm.2 ((mem_dyadicActiveCells_iff hN (m - 1)).mpr ⟨_, hpK, hmem⟩)

/-- `realFixedPointIndex` satisfies `IsFixedPointIndex` on $\mathbb{R}$. -/
theorem isFixedPointIndex_real : IsFixedPointIndex realFixedPointIndex :=
  ⟨realFixedPointIndex_norm_in, fun _ hc ↦ realFixedPointIndex_norm_out hc,
    realFixedPointIndex_additivity, realFixedPointIndex_homotopy⟩

/-- Canonical `FixedPointIndexTheory ℝ` instance induced by `realFixedPointIndex`. -/
noncomputable instance instFixedPointIndexTheoryReal : FixedPointIndexTheory ℝ :=
  FixedPointIndexTheory.ofIsFixedPointIndex realFixedPointIndex isFixedPointIndex_real

/-- The canonical fixed-point index on $\mathbb{R}$ equals `realFixedPointIndex`. -/
theorem fixedPointIndex_real_eq (f : ℝ → ℝ) (U : Set ℝ) :
    fixedPointIndex f U = realFixedPointIndex f U := rfl

/-- Concrete one-dimensional Brouwer topological degree on $\mathbb{R}$ induced from
`realFixedPointIndex` via `displacementTransfer`. -/
noncomputable def realTopologicalDegree : (ℝ → ℝ) → Set ℝ → ℤ :=
  displacementTransfer realFixedPointIndex

/-- Definitional equality for `Dynamics.realTopologicalDegree`. -/
theorem realTopologicalDegree_def :
    realTopologicalDegree = displacementTransfer realFixedPointIndex := rfl

/-- Evaluation formula for `Dynamics.realTopologicalDegree`. -/
@[simp, grind =]
theorem realTopologicalDegree_apply (f : ℝ → ℝ) (U : Set ℝ) :
    realTopologicalDegree f U = realFixedPointIndex (displacementMap f) U := rfl

/-- `realTopologicalDegree` satisfies `IsTopologicalDegree` on $\mathbb{R}$. -/
theorem isTopologicalDegree_real : IsTopologicalDegree realTopologicalDegree :=
  isFixedPointIndex_real.displacementTransfer

/-- Canonical `TopologicalDegreeTheory ℝ` instance induced by `realTopologicalDegree`. -/
noncomputable instance instTopologicalDegreeTheoryReal : TopologicalDegreeTheory ℝ :=
  TopologicalDegreeTheory.ofIsTopologicalDegree realTopologicalDegree isTopologicalDegree_real

/-- The canonical Brouwer topological degree on $\mathbb{R}$ equals `realTopologicalDegree`. -/
theorem brouwerTopologicalDegree_real_eq (f : ℝ → ℝ) (U : Set ℝ) :
    brouwerTopologicalDegree f U = realTopologicalDegree f U := rfl

/-- Telescoping evaluation of `dyadicIndexSum f k (Finset.Icc m₁ m₂)` for $m_1 \le m_2$. -/
theorem dyadicIndexSum_Icc (f : ℝ → ℝ) (k : ℕ) {m₁ m₂ : ℤ} (h : m₁ ≤ m₂) :
    dyadicIndexSum f k (Finset.Icc m₁ m₂) =
      intervalStepDiff f (dyadicPt k m₁) (dyadicPt k (m₂ + 1)) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
  have hm₂ : m₂ = m₁ + n := by omega
  subst hm₂
  induction n with
  | zero => simp [dyadicIndexSum_def, dyadicCellIndex_def]
  | succ n ih =>
    have hnot : m₁ + (n : ℤ) + 1 ∉ Finset.Icc m₁ (m₁ + n) := by rw [Finset.mem_Icc]; omega
    have hins : Finset.Icc m₁ (m₁ + ↑(n + 1)) =
        insert (m₁ + (n : ℤ) + 1) (Finset.Icc m₁ (m₁ + n)) := by
      ext m; simp only [Nat.cast_add, Nat.cast_one, Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep : m₁ + ↑(n + 1) + 1 = m₁ + (n : ℤ) + 1 + 1 := by push_cast; ring
    rw [hins, dyadicIndexSum_def, Finset.sum_insert hnot, ← dyadicIndexSum_def,
      ih (by omega) (by omega), add_comm, dyadicCellIndex_def, intervalStepDiff_add, ← hstep]

/-- If `a < dyadicPt k m₁`, `dyadicPt k (m₂ + 1) < b`, and all fixed points of $f$ in $(a, b)$ lie
in `Ioo (dyadicPt k m₁) (dyadicPt k (m₂ + 1))`, then `Finset.Icc m₁ m₂` is a dyadic index cover. -/
theorem isDyadicIndexCover_Icc_of_fixedPoints_subset {f : ℝ → ℝ} {a b : ℝ} {k : ℕ} {m₁ m₂ : ℤ}
    (ha : a < dyadicPt k m₁) (hb : dyadicPt k (m₂ + 1) < b)
    (hfix : fixedPoints f ∩ Ioo a b ⊆ Ioo (dyadicPt k m₁) (dyadicPt k (m₂ + 1))) :
    IsDyadicIndexCover f (Ioo a b) k (Finset.Icc m₁ m₂) := by
  refine ⟨fun m hm x hx ↦ ?_, fun m ⟨x, hx_fix, hx_cell⟩ ↦ ?_⟩
  · rw [Finset.mem_Icc] at hm
    exact ⟨ha.trans_le ((dyadicPt_le_dyadicPt hm.1).trans hx.1),
      (hx.2.trans (dyadicPt_le_dyadicPt (by omega))).trans_lt hb⟩
  · have hx_in := hfix hx_fix
    have h1 := (dyadicPt_lt_dyadicPt_iff k m₁ (m + 1)).mp (hx_in.1.trans_le hx_cell.2)
    have h2 := (dyadicPt_lt_dyadicPt_iff k m (m₂ + 1)).mp (hx_cell.1.trans_lt hx_in.2)
    rw [Finset.mem_Icc]; omega

/-- Enclosing a compact subset $K \subseteq (a, b)$ inside a dyadic open subinterval
`(dyadicPt k m₁, dyadicPt k (m₂ + 1))` with $m_1 \le m_2$. -/
theorem exists_dyadicIcc_cover_Ioo {K : Set ℝ} {a b : ℝ} (hab : a < b)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ioo a b) :
    ∃ (k : ℕ) (m₁ m₂ : ℤ), m₁ ≤ m₂ ∧ a < dyadicPt k m₁ ∧ dyadicPt k (m₂ + 1) < b ∧
      K ⊆ Ioo (dyadicPt k m₁) (dyadicPt k (m₂ + 1)) := by
  let K' := K ∪ {(a + b) / 2}
  have hK'_comp : IsCompact K' := hK_comp.union isCompact_singleton
  have hK'_ne : K'.Nonempty := union_nonempty.mpr (Or.inr (singleton_nonempty _))
  have hK'_sub : K' ⊆ Ioo a b :=
    union_subset hK_sub (singleton_subset_iff.mpr ⟨by linarith, by linarith⟩)
  have hc_mem : sInf K' ∈ Ioo a b := hK'_sub (hK'_comp.sInf_mem hK'_ne)
  have hd_mem : sSup K' ∈ Ioo a b := hK'_sub (hK'_comp.sSup_mem hK'_ne)
  obtain ⟨k₁, n₁, _, hn₁⟩ := exists_dyadicPair_mem_Ioo_subset (U := Ioo a (sInf K')) isOpen_Ioo
    (c := (a + sInf K') / 2) ⟨by linarith [hc_mem.1], by linarith [hc_mem.1]⟩
  obtain ⟨k₂, n₂, _, hn₂⟩ := exists_dyadicPair_mem_Ioo_subset (U := Ioo (sSup K') b) isOpen_Ioo
    (c := (sSup K' + b) / 2) ⟨by linarith [hd_mem.2], by linarith [hd_mem.2]⟩
  let k := k₁ + k₂
  let m₁ : ℤ := n₁ * (2 : ℤ) ^ k₂
  let m₂ : ℤ := n₂ * (2 : ℤ) ^ k₁
  have hm₁_in : dyadicPt k m₁ ∈ Ioo a (sInf K') :=
    dyadicPt_add_mul_two_pow k₁ k₂ n₁ ▸ hn₁ ⟨le_rfl, dyadicPt_le_dyadicPt (by omega)⟩
  have hm₂_lo : sSup K' < dyadicPt k m₂ := by
    have : dyadicPt k m₂ = dyadicPt k₂ n₂ := by
      rw [show k = k₂ + k₁ by omega]; exact dyadicPt_add_mul_two_pow k₂ k₁ n₂
    exact this ▸ (hn₂ ⟨le_rfl, dyadicPt_le_dyadicPt (by omega)⟩).1
  have hm₂_hi : dyadicPt k (m₂ + 1) < b := by
    have h1 : m₂ + 1 ≤ (n₂ + 1) * (2 : ℤ) ^ k₁ := by
      dsimp [m₂]; nlinarith [one_le_pow₀ (by omega : (1 : ℤ) ≤ 2) (n := k₁)]
    have h2 : dyadicPt k ((n₂ + 1) * (2 : ℤ) ^ k₁) = dyadicPt k₂ (n₂ + 1) := by
      rw [show k = k₂ + k₁ by omega]; exact dyadicPt_add_mul_two_pow k₂ k₁ (n₂ + 1)
    exact ((dyadicPt_le_dyadicPt h1).trans h2.le).trans_lt
      (hn₂ ⟨dyadicPt_le_dyadicPt (by omega), dyadicPt_le_dyadicPt (by omega)⟩).2
  have hK'_Ioo : K' ⊆ Ioo (dyadicPt k m₁) (dyadicPt k (m₂ + 1)) := fun x hx ↦
    ⟨hm₁_in.2.trans_le (csInf_le hK'_comp.bddBelow hx),
      (le_csSup hK'_comp.bddAbove hx).trans_lt (hm₂_lo.trans (dyadicPt_lt_dyadicPt (by omega)))⟩
  have hm_le : m₁ ≤ m₂ := by
    have := (dyadicPt_lt_dyadicPt_iff k m₁ (m₂ + 1)).mp
      ((hK'_Ioo (Or.inr rfl)).1.trans (hK'_Ioo (Or.inr rfl)).2)
    omega
  exact ⟨k, m₁, m₂, hm_le, hm₁_in.1, hm₂_hi, subset_union_left.trans hK'_Ioo⟩

/-- Closed-form evaluation of `realFixedPointIndex` on $(a, b)$ ($a < b$): for any $1$-admissible
pair `(f, Ioo a b)`, `realFixedPointIndex f (Ioo a b) = intervalStepDiff f a b`. -/
theorem realFixedPointIndex_Ioo_eq_intervalStepDiff {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : IsIterateAdmissiblePair 1 f (Ioo a b)) :
    realFixedPointIndex f (Ioo a b) = intervalStepDiff f a b := by
  obtain ⟨k, m₁, m₂, hm_le, hm₁_lo, hm₂_hi, hK_Ioo⟩ :=
    exists_dyadicIcc_cover_Ioo hab hf.isCompact hf.subset
  have hcov : IsDyadicIndexCover f (Ioo a b) k (Finset.Icc m₁ m₂) :=
    isDyadicIndexCover_Icc_of_fixedPoints_subset hm₁_lo hm₂_hi
      (hf.iterateFixedLocus_one_eq_fixedPoints_inter ▸ hK_Ioo)
  have hcont_Icc : ContinuousOn f (Icc a b) := by simpa [closure_Ioo hab.ne] using hf.continuousOn
  rw [realFixedPointIndex_eq_of_isDyadicIndexCover (hcont_Icc.mono Ioo_subset_Icc_self) hcov,
    dyadicIndexSum_Icc f k hm_le]
  have hlt : dyadicPt k m₁ < dyadicPt k (m₂ + 1) := dyadicPt_lt_dyadicPt (by omega)
  have hne_f : ∀ x ∈ Icc a b, x ∉ iterateFixedLocus 1 f (Ioo a b) → x - f x ≠ 0 :=
    fun x hx hxK h0 ↦ hxK (mem_iterateFixedLocus _ _ _ _ |>.mpr
      ⟨(sub_eq_zero.mp h0).symm, by rwa [closure_Ioo hab.ne]⟩)
  have hstep₁ : posStepSign (a - f a) = posStepSign (dyadicPt k m₁ - f (dyadicPt k m₁)) :=
    posStepSign_eq_of_continuousOn_ne_zero hm₁_lo.le
      (continuousOn_id.sub (hcont_Icc.mono (Icc_subset_Icc_right (hlt.trans hm₂_hi).le)))
      fun x hx ↦ hne_f x ⟨hx.1, hx.2.trans (hlt.trans hm₂_hi).le⟩
        fun hxK ↦ not_lt_of_ge hx.2 (hK_Ioo hxK).1
  have hstep₂ : posStepSign (dyadicPt k (m₂ + 1) - f (dyadicPt k (m₂ + 1))) =
      posStepSign (b - f b) :=
    posStepSign_eq_of_continuousOn_ne_zero hm₂_hi.le
      (continuousOn_id.sub (hcont_Icc.mono (Icc_subset_Icc_left (hm₁_lo.trans hlt).le)))
      fun x hx ↦ hne_f x ⟨(hm₁_lo.trans hlt).le.trans hx.1, hx.2⟩
        fun hxK ↦ not_lt_of_ge hx.1 (hK_Ioo hxK).2
  rw [intervalStepDiff_def, intervalStepDiff_def, hstep₁, hstep₂]

/-- Closed-form evaluation of the canonical `fixedPointIndex` on $(a, b) \subseteq \mathbb{R}$
($a < b$): `fixedPointIndex f (Ioo a b) = intervalStepDiff f a b`. -/
theorem fixedPointIndex_Ioo_eq_intervalStepDiff {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : IsIterateAdmissiblePair 1 f (Ioo a b)) :
    fixedPointIndex f (Ioo a b) = intervalStepDiff f a b :=
  realFixedPointIndex_Ioo_eq_intervalStepDiff hab hf

/-- Closed-form evaluation of `realTopologicalDegree` on $(a, b)$ ($a < b$). -/
theorem realTopologicalDegree_Ioo_eq {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : IsDegreeAdmissiblePair f (Ioo a b)) :
    realTopologicalDegree f (Ioo a b) = intervalStepDiff (displacementMap f) a b := by
  have hf' : IsIterateAdmissiblePair 1 (displacementMap f) (Ioo a b) := by
    rwa [isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair, displacementMap_involutive]
  exact realFixedPointIndex_Ioo_eq_intervalStepDiff hab hf'

/-- Closed-form evaluation of `brouwerTopologicalDegree` on $(a, b) \subseteq \mathbb{R}$ ($a < b$).
-/
theorem brouwerTopologicalDegree_Ioo_eq {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : IsDegreeAdmissiblePair f (Ioo a b)) :
    brouwerTopologicalDegree f (Ioo a b) = intervalStepDiff (displacementMap f) a b :=
  realTopologicalDegree_Ioo_eq hab hf

end RealFixedPointIndexAndDegree

section DyadicCoverWitnesses

/-- Satisfiability witness: for $x \mapsto 1 / 2$ on $(-1, 2) \subseteq \mathbb{R}$, the scale-$0$
singleton cover $\{0\}$ satisfies `IsDyadicIndexCover`. -/
theorem isDyadicIndexCover_zero_Ioo_singleton :
    IsDyadicIndexCover (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ioo (-1 : ℝ) 2) 0 {0} := by
  have hIcc : Finset.Icc (0 : ℤ) 0 = {0} := rfl
  rw [← hIcc]
  refine isDyadicIndexCover_Icc_of_fixedPoints_subset
    (by norm_num [dyadicPt]) (by norm_num [dyadicPt]) fun x ⟨hx_fix, _⟩ ↦ ?_
  have hx : (1 / 2 : ℝ) = x := hx_fix; subst hx
  exact ⟨by norm_num [dyadicPt], by norm_num [dyadicPt]⟩

/-- Non-tautology witness: $(0, \{0\})$ is not a dyadic index cover for $(\mathrm{id}, \emptyset)$.
-/
theorem not_isDyadicIndexCover_id_empty_singleton :
    ¬ IsDyadicIndexCover (id : ℝ → ℝ) ∅ 0 {0} := fun ⟨hsub, _⟩ ↦
  hsub 0 (Finset.mem_singleton_self 0) (left_mem_dyadicIcc 0 0)

end DyadicCoverWitnesses

end Dynamics
