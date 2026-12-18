module

public import PaperLib.Dynamics.FixedPoints.Defs
public import Mathlib.Basic.Sign.Defs

/-!
# Interval Brouwer Degree and One-Dimensional Axiomatic Uniqueness

This module defines the classical one-dimensional interval Brouwer topological degree
`Dynamics.intervalBrouwerDegree` on open real intervals `(a, b) ⊆ ℝ` via endpoint sign differences,
proves its telescoping additivity, intermediate-value solution property, endpoint sign evaluations,
normalization, excision, disjoint subinterval additivity, homotopy invariance, and the
one-dimensional Brouwer fixed-point theorem on `Set.Icc a b`. It then establishes agreement of any
axiomatic Brouwer degree on `ℝ` (`Dynamics.BrouwerDegreeTheory ℝ` or `Dynamics.IsBrouwerDegree`)
with `Dynamics.intervalBrouwerDegree` on open intervals and finite pairwise disjoint unions of open
intervals, and proves global uniqueness of the one-dimensional Brouwer degree on arbitrary
admissible triples `(f, V, y₀)` via maximal contiguous integer block decompositions.

## Main declarations

- `Dynamics.realSignInt`, `Dynamics.posSignInt`, `Dynamics.nonnegStepInt`,
  `Dynamics.intervalBrouwerDegree`: integer sign functions and the interval Brouwer degree
  `(posSignInt (f b - y₀) - posSignInt (f a - y₀)) / 2`.
- `Dynamics.intervalBrouwerDegree_add_adjacent`,
  `Dynamics.exists_mem_Ioo_eq_of_intervalBrouwerDegree_ne_zero`,
  `Dynamics.intervalBrouwerDegree_excision`, `Dynamics.intervalBrouwerDegree_add_of_disjoint_Ioo`,
  `Dynamics.intervalBrouwerDegree_homotopy_invariant`: core properties of
  `Dynamics.intervalBrouwerDegree`.
- `Dynamics.exists_fixedPoint_Icc_of_continuousOn`: one-dimensional Brouwer fixed-point theorem on
  `Set.Icc a b`.
- `Dynamics.brouwerDegree_Ioo_eq_intervalBrouwerDegree`,
  `Dynamics.brouwerDegree_biUnion_Ioo_eq_sum_intervalBrouwerDegree`,
  `Dynamics.isBrouwerDegree_Ioo_eq`, `Dynamics.isBrouwerDegree_eq_on_biUnion_Ioo`: agreement of
  axiomatic Brouwer degrees with `Dynamics.intervalBrouwerDegree` on open intervals and finite
  pairwise disjoint unions of open intervals.
- `Dynamics.activeGridSet`, `Dynamics.activeGrid`,
  `Dynamics.nonempty_Icc_inter_frontier_of_not_subset`,
  `Dynamics.exists_pos_lt_of_isCompact_of_forall_pos`,
  `Dynamics.exists_pos_forall_ne_of_isClosed_subset_closure`,
  `Dynamics.exists_pos_forall_ne_of_notMem_image_frontier`,
  `Dynamics.exists_frontier_dist_le_of_succ_not_mem_activeGrid`,
  `Dynamics.exists_frontier_dist_le_of_pred_not_mem_activeGrid`: active one-dimensional grid cells
  and frontier-separation helpers shared with `RealDegree`.
- `Dynamics.exists_contiguous_ico_decomp`,
  `Dynamics.exists_finset_pairwiseDisjoint_Ioo_subset_and_notMem_image_diff`,
  `Dynamics.isBrouwerDegree_unique`, `Dynamics.isBrouwerDegree_eq_of_isAdmissibleTriple`,
  `Dynamics.brouwerDegree_eq_of_isAdmissibleTriple`: maximal contiguous integer block decomposition
  and global uniqueness of the one-dimensional Brouwer degree across all bounded open subsets of
  `ℝ`.
-/

@[expose] public section

namespace Dynamics

section IntervalBrouwerDegree

/-- The three-valued integer sign of `u : ℝ`: `1` if `0 < u`, `-1` if `u < 0`, and `0` if
`u = 0`. -/
noncomputable def realSignInt (u : ℝ) : ℤ :=
  @ite ℤ (0 < u) (Classical.propDecidable _) 1
    (@ite ℤ (u < 0) (Classical.propDecidable _) (-1) 0)

/-- Definitional equality for `Dynamics.realSignInt`. -/
theorem realSignInt_def (u : ℝ) :
    realSignInt u =
      @ite ℤ (0 < u) (Classical.propDecidable _) 1
        (@ite ℤ (u < 0) (Classical.propDecidable _) (-1) 0) := rfl

/-- Evaluation of `Dynamics.realSignInt` on positive real numbers. -/
lemma realSignInt_of_pos {u : ℝ} (hu : 0 < u) : realSignInt u = 1 := by
  classical simp [realSignInt_def, hu]

/-- Evaluation of `Dynamics.realSignInt` on negative real numbers. -/
lemma realSignInt_of_neg {u : ℝ} (hu : u < 0) : realSignInt u = -1 := by
  classical simp [realSignInt_def, not_lt.mpr hu.le, hu]

/-- Evaluation of `Dynamics.realSignInt` at `0`. -/
lemma realSignInt_zero : realSignInt 0 = 0 := by classical simp [realSignInt_def]

/-- For every `u : ℝ`, `realSignInt u` equals the integer cast of `SignType.sign u`. -/
@[simp, grind =]
theorem realSignInt_eq_sign (u : ℝ) : realSignInt u = (SignType.sign u : ℤ) := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [realSignInt_of_neg h, sign_neg h]; rfl
  · rw [realSignInt_zero, sign_zero]; rfl
  · rw [realSignInt_of_pos h, sign_pos h]; rfl

/-- `Dynamics.realSignInt` commutes with negation. -/
theorem realSignInt_neg (u : ℝ) : realSignInt (-u) = -realSignInt u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [realSignInt_of_neg h, realSignInt_of_pos (neg_pos.mpr h)]; norm_num
  · simp
  · rw [realSignInt_of_pos h, realSignInt_of_neg (neg_neg_of_pos h)]

/-- Multiplicativity of `Dynamics.realSignInt` on `ℝ`. -/
theorem realSignInt_mul (u v : ℝ) : realSignInt (u * v) = realSignInt u * realSignInt v := by
  rcases lt_trichotomy u 0 with hu | rfl | hu <;> rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [realSignInt_of_neg hu, realSignInt_of_neg hv,
      realSignInt_of_pos (mul_pos_of_neg_of_neg hu hv)]; norm_num
  · simp
  · rw [realSignInt_of_neg hu, realSignInt_of_pos hv,
      realSignInt_of_neg (mul_neg_of_neg_of_pos hu hv)]; norm_num
  · simp
  · simp
  · simp
  · rw [realSignInt_of_pos hu, realSignInt_of_neg hv,
      realSignInt_of_neg (mul_neg_of_pos_of_neg hu hv)]; norm_num
  · simp
  · rw [realSignInt_of_pos hu, realSignInt_of_pos hv, realSignInt_of_pos (mul_pos hu hv)]; norm_num

/-- For every nonzero real number `u`, `realSignInt u` is nonzero. -/
theorem realSignInt_ne_zero {u : ℝ} (hu : u ≠ 0) : realSignInt u ≠ 0 := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [realSignInt_of_neg h]; decide
  · rw [realSignInt_of_pos h]; decide

/-- The two-valued integer sign of `u : ℝ`: `1` if `0 ≤ u` and `-1` if `u < 0`. -/
noncomputable def posSignInt (u : ℝ) : ℤ :=
  @ite ℤ (0 ≤ u) (Classical.propDecidable _) 1 (-1)

/-- Definitional equality for `Dynamics.posSignInt`. -/
theorem posSignInt_def (u : ℝ) :
    posSignInt u = @ite ℤ (0 ≤ u) (Classical.propDecidable _) 1 (-1) := rfl

/-- Evaluation of `Dynamics.posSignInt` on nonnegative real numbers. -/
@[simp, grind =] lemma posSignInt_of_nonneg {u : ℝ} (hu : 0 ≤ u) : posSignInt u = 1 := by
  classical simp [posSignInt_def, hu]

/-- Evaluation of `Dynamics.posSignInt` on positive real numbers. -/
lemma posSignInt_of_pos {u : ℝ} (hu : 0 < u) : posSignInt u = 1 := posSignInt_of_nonneg hu.le

/-- Evaluation of `Dynamics.posSignInt` on negative real numbers. -/
@[simp, grind =] lemma posSignInt_of_neg {u : ℝ} (hu : u < 0) : posSignInt u = -1 := by
  classical simp [posSignInt_def, not_le.mpr hu]

/-- Every value of `Dynamics.posSignInt` is either `1` or `-1`. -/
theorem posSignInt_eq_one_or_neg_one (u : ℝ) : posSignInt u = 1 ∨ posSignInt u = -1 := by
  by_cases hu : 0 ≤ u
  · exact Or.inl (posSignInt_of_nonneg hu)
  · exact Or.inr (posSignInt_of_neg (not_le.mp hu))

/-- For every nonzero real number `u`, `posSignInt u` equals `realSignInt u`. -/
theorem posSignInt_eq_realSignInt_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    posSignInt u = realSignInt u := by
  rcases lt_or_gt_of_ne hu with h | h
  · rw [posSignInt_of_neg h, realSignInt_of_neg h]
  · rw [posSignInt_of_pos h, realSignInt_of_pos h]

/-- The indicator step function on `ℝ`, equal to `1` if `0 ≤ u` and `0` if `u < 0`. -/
noncomputable def nonnegStepInt (u : ℝ) : ℤ :=
  @ite ℤ (0 ≤ u) (Classical.propDecidable _) 1 0

/-- Definitional equality for `Dynamics.nonnegStepInt`. -/
theorem nonnegStepInt_def (u : ℝ) :
    nonnegStepInt u = @ite ℤ (0 ≤ u) (Classical.propDecidable _) 1 0 := rfl

/-- Evaluation of `Dynamics.nonnegStepInt` on nonnegative real numbers. -/
@[simp, grind =] lemma nonnegStepInt_of_nonneg {u : ℝ} (hu : 0 ≤ u) : nonnegStepInt u = 1 := by
  classical simp [nonnegStepInt_def, hu]

/-- Evaluation of `Dynamics.nonnegStepInt` on negative real numbers. -/
@[simp, grind =] lemma nonnegStepInt_of_neg {u : ℝ} (hu : u < 0) : nonnegStepInt u = 0 := by
  classical simp [nonnegStepInt_def, not_le.mpr hu]

/-- Matching `posSignInt` values imply matching `nonnegStepInt` values. -/
theorem nonnegStepInt_eq_of_posSignInt_eq {u v : ℝ} (h : posSignInt u = posSignInt v) :
    nonnegStepInt u = nonnegStepInt v := by
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
  · rw [nonnegStepInt_of_nonneg hu, nonnegStepInt_of_nonneg hv]
  · rw [posSignInt_of_nonneg hu, posSignInt_of_neg hv] at h; omega
  · rw [posSignInt_of_neg hu, posSignInt_of_nonneg hv] at h; omega
  · rw [nonnegStepInt_of_neg hu, nonnegStepInt_of_neg hv]

/-- Half-difference identity relating `Dynamics.posSignInt` and `Dynamics.nonnegStepInt`. -/
theorem posSignInt_sub_div_two_eq_nonnegStepInt_sub (u v : ℝ) :
    (posSignInt v - posSignInt u) / 2 = nonnegStepInt v - nonnegStepInt u := by
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv <;> simp [hu, hv]

/-- Exact telescoping of half-differences of `Dynamics.posSignInt`. -/
theorem posSignInt_sub_div_two_add (u v w : ℝ) :
    (posSignInt v - posSignInt u) / 2 + (posSignInt w - posSignInt v) / 2 =
      (posSignInt w - posSignInt u) / 2 := by
  rcases posSignInt_eq_one_or_neg_one u with hu | hu <;>
    rcases posSignInt_eq_one_or_neg_one v with hv | hv <;>
    rcases posSignInt_eq_one_or_neg_one w with hw | hw <;> omega

/-- By the intermediate value theorem, a continuous function omitting `y₀` on `Set.Icc a b`
(`a ≤ b`) has constant `posSignInt (f x - y₀)` between `a` and `b`. -/
theorem posSignInt_sub_eq_of_continuousOn_ne {f : ℝ → ℝ} {a b y₀ : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f x ≠ y₀) :
    posSignInt (f b - y₀) = posSignInt (f a - y₀) := by
  rcases lt_or_gt_of_ne (hne a (Set.left_mem_Icc.mpr hab)) with hfa_lt | hfa_gt <;>
    rcases lt_or_gt_of_ne (hne b (Set.right_mem_Icc.mpr hab)) with hfb_lt | hfb_gt
  · rw [posSignInt_of_neg (sub_neg.mpr hfb_lt), posSignInt_of_neg (sub_neg.mpr hfa_lt)]
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf ⟨hfa_lt.le, hfb_gt.le⟩
    exact (hne x hx hfx).elim
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf ⟨hfb_lt.le, hfa_gt.le⟩
    exact (hne x hx hfx).elim
  · rw [posSignInt_of_pos (sub_pos.mpr hfb_gt), posSignInt_of_pos (sub_pos.mpr hfa_gt)]

/-- The one-dimensional Brouwer degree of `f : ℝ → ℝ` on `(a, b)` at `y₀ : ℝ`, given by
`(posSignInt (f b - y₀) - posSignInt (f a - y₀)) / 2` if `a < b` and `0` otherwise. -/
noncomputable def intervalBrouwerDegree (f : ℝ → ℝ) (a b y₀ : ℝ) : ℤ :=
  @ite ℤ (a < b) (Classical.propDecidable _)
    ((posSignInt (f b - y₀) - posSignInt (f a - y₀)) / 2) 0

/-- Definitional equality for `Dynamics.intervalBrouwerDegree`. -/
theorem intervalBrouwerDegree_def (f : ℝ → ℝ) (a b y₀ : ℝ) :
    intervalBrouwerDegree f a b y₀ =
      @ite ℤ (a < b) (Classical.propDecidable _)
        ((posSignInt (f b - y₀) - posSignInt (f a - y₀)) / 2) 0 := rfl

/-- Evaluation of `intervalBrouwerDegree` when `a < b`. -/
theorem intervalBrouwerDegree_of_lt (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (y₀ : ℝ) :
    intervalBrouwerDegree f a b y₀ = (posSignInt (f b - y₀) - posSignInt (f a - y₀)) / 2 := by
  classical simp [intervalBrouwerDegree_def, hab]

/-- Vanishing of `Dynamics.intervalBrouwerDegree` on a degenerate or empty interval `b ≤ a`. -/
@[simp, grind =]
lemma intervalBrouwerDegree_of_le (f : ℝ → ℝ) {a b : ℝ} (hba : b ≤ a) (y₀ : ℝ) :
    intervalBrouwerDegree f a b y₀ = 0 := by
  classical simp [intervalBrouwerDegree_def, not_lt.mpr hba]

/-- Vanishing of `Dynamics.intervalBrouwerDegree` for any constant map. -/
@[simp]
lemma intervalBrouwerDegree_const (c a b y₀ : ℝ) :
    intervalBrouwerDegree (fun _ ↦ c) a b y₀ = 0 := by
  by_cases hab : a < b
  · rw [intervalBrouwerDegree_of_lt _ hab, sub_self, Int.zero_ediv]
  · exact intervalBrouwerDegree_of_le _ (not_lt.mp hab) y₀

/-- Endpoint congruence for `Dynamics.intervalBrouwerDegree`. -/
theorem intervalBrouwerDegree_congr {f g : ℝ → ℝ} {a b y₀ : ℝ} (ha : f a = g a) (hb : f b = g b) :
    intervalBrouwerDegree f a b y₀ = intervalBrouwerDegree g a b y₀ := by
  classical simp [intervalBrouwerDegree_def, ha, hb]

/-- Telescoping additivity of `intervalBrouwerDegree` across an interior point `c ∈ (a, b)`. -/
theorem intervalBrouwerDegree_add_adjacent (f : ℝ → ℝ) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (y₀ : ℝ) : intervalBrouwerDegree f a c y₀ + intervalBrouwerDegree f c b y₀ =
      intervalBrouwerDegree f a b y₀ := by
  rw [intervalBrouwerDegree_of_lt f hac, intervalBrouwerDegree_of_lt f hcb,
    intervalBrouwerDegree_of_lt f (hac.trans hcb)]
  exact posSignInt_sub_div_two_add (f a - y₀) (f c - y₀) (f b - y₀)

/-- If `f` is continuous on `Set.Icc a b` and omits `y₀` on `Set.Icc a b`, then
`intervalBrouwerDegree` vanishes. -/
theorem intervalBrouwerDegree_eq_zero_of_forall_ne {f : ℝ → ℝ} {a b y₀ : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f x ≠ y₀) :
    intervalBrouwerDegree f a b y₀ = 0 := by
  by_cases hab : a < b
  · rw [intervalBrouwerDegree_of_lt f hab,
      posSignInt_sub_eq_of_continuousOn_ne hab.le hf hne, sub_self, Int.zero_ediv]
  · exact intervalBrouwerDegree_of_le f (not_lt.mp hab) y₀

/-- Solution property for `intervalBrouwerDegree`: if `f` is continuous on `Set.Icc a b`, omits
`y₀` at `a` and `b`, and has nonzero interval degree, then `f x = y₀` for some `x ∈ Set.Ioo a b`.
-/
theorem exists_mem_Ioo_eq_of_intervalBrouwerDegree_ne_zero {f : ℝ → ℝ} {a b y₀ : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hfa : f a ≠ y₀) (hfb : f b ≠ y₀)
    (hdeg : intervalBrouwerDegree f a b y₀ ≠ 0) : ∃ x ∈ Set.Ioo a b, f x = y₀ := by
  by_contra h_no_sol
  refine hdeg (intervalBrouwerDegree_eq_zero_of_forall_ne hf fun x hx hfx ↦ ?_)
  rcases eq_or_lt_of_le hx.1 with rfl | hax; · exact hfa hfx
  rcases eq_or_lt_of_le hx.2 with rfl | hxb; · exact hfb hfx
  exact h_no_sol ⟨x, ⟨hax, hxb⟩, hfx⟩

/-- If `a < b`, `f a < y₀`, and `y₀ < f b`, then `intervalBrouwerDegree` equals `1`. -/
theorem intervalBrouwerDegree_eq_one_of_lt_of_lt {f : ℝ → ℝ} {a b y₀ : ℝ} (hab : a < b)
    (hfa : f a < y₀) (hfb : y₀ < f b) : intervalBrouwerDegree f a b y₀ = 1 := by
  rw [intervalBrouwerDegree_of_lt f hab, posSignInt_of_pos (sub_pos.mpr hfb),
    posSignInt_of_neg (sub_neg.mpr hfa)]; decide

/-- If `a < b`, `y₀ < f a`, and `f b < y₀`, then `intervalBrouwerDegree` equals `-1`. -/
theorem intervalBrouwerDegree_eq_neg_one_of_gt_of_lt {f : ℝ → ℝ} {a b y₀ : ℝ} (hab : a < b)
    (hfa : y₀ < f a) (hfb : f b < y₀) : intervalBrouwerDegree f a b y₀ = -1 := by
  rw [intervalBrouwerDegree_of_lt f hab, posSignInt_of_neg (sub_neg.mpr hfb),
    posSignInt_of_pos (sub_pos.mpr hfa)]; decide

/-- If `f a < y₀` and `f b < y₀`, then `intervalBrouwerDegree` equals `0`. -/
theorem intervalBrouwerDegree_eq_zero_of_lt_of_lt {f : ℝ → ℝ} {a b y₀ : ℝ} (hfa : f a < y₀)
    (hfb : f b < y₀) : intervalBrouwerDegree f a b y₀ = 0 := by
  by_cases hab : a < b
  · rw [intervalBrouwerDegree_of_lt f hab, posSignInt_of_neg (sub_neg.mpr hfb),
      posSignInt_of_neg (sub_neg.mpr hfa)]; decide
  · exact intervalBrouwerDegree_of_le f (not_lt.mp hab) y₀

/-- If `y₀ < f a` and `y₀ < f b`, then `intervalBrouwerDegree` equals `0`. -/
theorem intervalBrouwerDegree_eq_zero_of_gt_of_gt {f : ℝ → ℝ} {a b y₀ : ℝ} (hfa : y₀ < f a)
    (hfb : y₀ < f b) : intervalBrouwerDegree f a b y₀ = 0 := by
  by_cases hab : a < b
  · rw [intervalBrouwerDegree_of_lt f hab, posSignInt_of_pos (sub_pos.mpr hfb),
      posSignInt_of_pos (sub_pos.mpr hfa)]; decide
  · exact intervalBrouwerDegree_of_le f (not_lt.mp hab) y₀

/-- Normalization of `intervalBrouwerDegree`: for `y₀ ∈ Set.Ioo a b`, the degree of `id` is `1`. -/
@[simp]
theorem intervalBrouwerDegree_id {a b y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioo a b) :
    intervalBrouwerDegree id a b y₀ = 1 :=
  intervalBrouwerDegree_eq_one_of_lt_of_lt (hy₀.1.trans hy₀.2) hy₀.1 hy₀.2

/-- Excision for `intervalBrouwerDegree` on a subinterval `Set.Ioo a₁ b₁ ⊆ Set.Ioo a b` when `f` is
continuous on `Set.Icc a b` and omits `y₀` on `Set.Icc a b \ Set.Ioo a₁ b₁`. -/
theorem intervalBrouwerDegree_excision {f : ℝ → ℝ} {a a₁ b₁ b y₀ : ℝ} (ha₁ : a ≤ a₁)
    (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hne : ∀ x ∈ Set.Icc a b \ Set.Ioo a₁ b₁, f x ≠ y₀) :
    intervalBrouwerDegree f a b y₀ = intervalBrouwerDegree f a₁ b₁ y₀ := by
  have h_l : posSignInt (f a₁ - y₀) = posSignInt (f a - y₀) :=
    posSignInt_sub_eq_of_continuousOn_ne ha₁
      (hf.mono (Set.Icc_subset_Icc_right (hab₁.le.trans hb₁))) fun x hx ↦
        hne x ⟨⟨hx.1, hx.2.trans (hab₁.le.trans hb₁)⟩, fun h ↦ not_lt.mpr hx.2 h.1⟩
  have h_r : posSignInt (f b - y₀) = posSignInt (f b₁ - y₀) :=
    posSignInt_sub_eq_of_continuousOn_ne hb₁
      (hf.mono (Set.Icc_subset_Icc_left (ha₁.trans hab₁.le))) fun x hx ↦
        hne x ⟨⟨(ha₁.trans hab₁.le).trans hx.1, hx.2⟩, fun h ↦ not_lt.mpr hx.1 h.2⟩
  rw [intervalBrouwerDegree_of_lt f ((ha₁.trans_lt hab₁).trans_le hb₁),
    intervalBrouwerDegree_of_lt f hab₁, h_l, h_r]

/-- Additivity of `intervalBrouwerDegree` over two disjoint open subintervals
`Set.Ioo a₁ b₁, Set.Ioo a₂ b₂ ⊆ Set.Ioo a b` with `a ≤ a₁ < b₁ ≤ a₂ < b₂ ≤ b`. -/
theorem intervalBrouwerDegree_add_of_disjoint_Ioo {f : ℝ → ℝ} {a a₁ b₁ a₂ b₂ b y₀ : ℝ}
    (ha₁ : a ≤ a₁) (hab₁ : a₁ < b₁) (hb₁a₂ : b₁ ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hne : ∀ x ∈ Set.Icc a b \ (Set.Ioo a₁ b₁ ∪ Set.Ioo a₂ b₂), f x ≠ y₀) :
    intervalBrouwerDegree f a b y₀ =
      intervalBrouwerDegree f a₁ b₁ y₀ + intervalBrouwerDegree f a₂ b₂ y₀ := by
  have h_l : intervalBrouwerDegree f a b₁ y₀ = intervalBrouwerDegree f a₁ b₁ y₀ :=
    intervalBrouwerDegree_excision ha₁ hab₁ le_rfl
      (hf.mono (Set.Icc_subset_Icc_right (hb₁a₂.trans (hab₂.le.trans hb₂)))) fun x ⟨hx, hx_n⟩ ↦
        hne x ⟨⟨hx.1, hx.2.trans (hb₁a₂.trans (hab₂.le.trans hb₂))⟩,
          fun h ↦ h.elim hx_n fun hx₂ ↦ not_lt.mpr (hx.2.trans hb₁a₂) hx₂.1⟩
  have h_r : intervalBrouwerDegree f b₁ b y₀ = intervalBrouwerDegree f a₂ b₂ y₀ :=
    intervalBrouwerDegree_excision hb₁a₂ hab₂ hb₂
      (hf.mono (Set.Icc_subset_Icc_left (ha₁.trans hab₁.le))) fun x ⟨hx, hx_n⟩ ↦
        hne x ⟨⟨(ha₁.trans hab₁.le).trans hx.1, hx.2⟩,
          fun h ↦ h.elim (fun hx₁ ↦ not_lt.mpr hx.1 hx₁.2) hx_n⟩
  rw [← intervalBrouwerDegree_add_adjacent f (ha₁.trans_lt hab₁)
    (hb₁a₂.trans_lt (hab₂.trans_le hb₂)) y₀, h_l, h_r]

/-- Homotopy invariance for `intervalBrouwerDegree` when `t ↦ H t a`, `t ↦ H t b`, and `y` are
continuous on `Set.Icc 0 1` and `H t a ≠ y t`, `H t b ≠ y t` on `Set.Icc 0 1`. -/
theorem intervalBrouwerDegree_homotopy_invariant {H : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {a b : ℝ}
    (ha_cont : ContinuousOn (fun t ↦ H t a) (Set.Icc 0 1))
    (hb_cont : ContinuousOn (fun t ↦ H t b) (Set.Icc 0 1))
    (hy_cont : ContinuousOn y (Set.Icc 0 1))
    (ha_ne : ∀ t ∈ Set.Icc 0 1, H t a ≠ y t) (hb_ne : ∀ t ∈ Set.Icc 0 1, H t b ≠ y t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    intervalBrouwerDegree (H t) a b (y t) = intervalBrouwerDegree (H 0) a b (y 0) := by
  by_cases hab : a < b
  · rw [intervalBrouwerDegree_of_lt (H t) hab, intervalBrouwerDegree_of_lt (H 0) hab]
    have h_sub : Set.Icc 0 t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht.2
    have ha_s : posSignInt (H t a - y t) = posSignInt (H 0 a - y 0) := by
      simpa using posSignInt_sub_eq_of_continuousOn_ne (f := fun s ↦ H s a - y s) (y₀ := 0) ht.1
        ((ha_cont.sub hy_cont).mono h_sub) fun s hs ↦ sub_ne_zero.mpr (ha_ne s (h_sub hs))
    have hb_s : posSignInt (H t b - y t) = posSignInt (H 0 b - y 0) := by
      simpa using posSignInt_sub_eq_of_continuousOn_ne (f := fun s ↦ H s b - y s) (y₀ := 0) ht.1
        ((hb_cont.sub hy_cont).mono h_sub) fun s hs ↦ sub_ne_zero.mpr (hb_ne s (h_sub hs))
    rw [ha_s, hb_s]
  · rw [intervalBrouwerDegree_of_le (H t) (not_lt.mp hab),
      intervalBrouwerDegree_of_le (H 0) (not_lt.mp hab)]

/-- One-dimensional Brouwer fixed-point theorem: every continuous self-map of `Set.Icc a b`
(`a ≤ b`) admits a fixed point `f x = x` in `Set.Icc a b`. -/
theorem exists_fixedPoint_Icc_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = x := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have ha := hmaps (Set.left_mem_Icc.mpr le_rfl)
    exact ⟨a, Set.left_mem_Icc.mpr le_rfl, le_antisymm ha.2 ha.1⟩
  · rcases eq_or_lt_of_le (hmaps (Set.left_mem_Icc.mpr hab)).1 with hfa_eq | hfa_gt
    · exact ⟨a, Set.left_mem_Icc.mpr hab, hfa_eq.symm⟩
    · rcases eq_or_lt_of_le (hmaps (Set.right_mem_Icc.mpr hab)).2 with hfb_eq | hfb_lt
      · exact ⟨b, Set.right_mem_Icc.mpr hab, hfb_eq⟩
      · have hdeg := intervalBrouwerDegree_eq_one_of_lt_of_lt (f := fun x ↦ x - f x) (y₀ := 0)
          hlt (by linarith) (by linarith)
        obtain ⟨x, hx, hgx⟩ := exists_mem_Ioo_eq_of_intervalBrouwerDegree_ne_zero
          (f := fun x ↦ x - f x) (continuousOn_id.sub hf) (sub_ne_zero.mpr hfa_gt.ne)
          (sub_ne_zero.mpr hfb_lt.ne') (by rw [hdeg]; decide)
        exact ⟨x, Set.Ioo_subset_Icc_self hx, (sub_eq_zero.mp hgx).symm⟩

end IntervalBrouwerDegree

section IntervalDegreeUniqueness

private lemma convex_ne_zero_of_posSignInt_eq {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hsign : posSignInt u = posSignInt v) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (1 - t) * u + t * v ≠ 0 := by
  rcases ht with ⟨ht0, ht1⟩; have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases lt_or_gt_of_ne hu with hu_n | hu_p <;> rcases lt_or_gt_of_ne hv with hv_n | hv_p
  · rcases eq_or_lt_of_le ht0 with rfl | htp; · simpa using hu_n.ne
    linarith [mul_nonpos_of_nonneg_of_nonpos ht1' hu_n.le, mul_neg_of_pos_of_neg htp hv_n]
  · rw [posSignInt_of_neg hu_n, posSignInt_of_pos hv_p] at hsign; omega
  · rw [posSignInt_of_pos hu_p, posSignInt_of_neg hv_n] at hsign; omega
  · rcases eq_or_lt_of_le ht0 with rfl | htp; · simpa using hu_p.ne'
    linarith [mul_nonneg ht1' hu_p.le, mul_pos htp hv_p]

private lemma isClosed_biUnion_of_isClosed {ι : Type*} (s : Finset ι) (K : ι → Set ℝ)
    (hK : ∀ i ∈ s, IsClosed (K i)) : IsClosed (⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hK a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_biUnion_of_isClosed {ι : Type*} (s : Finset ι) (K : ι → Set ℝ)
    {f : ℝ → ℝ} (hK : ∀ i ∈ s, IsClosed (K i)) (hf : ∀ i ∈ s, ContinuousOn f (K i)) :
    ContinuousOn f (⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union_of_isClosed
      (ih (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (hK a (Finset.mem_insert_self a s))
      (isClosed_biUnion_of_isClosed s K fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

variable {inst : BrouwerDegreeTheory ℝ}

/-- Two continuous maps `f, g : ℝ → ℝ` on `Set.Icc a b` (`a < b`) whose endpoint differences from
`y₀` and `w₀` are nonzero with matching signs have equal Brouwer degree on `Set.Ioo a b`. -/
theorem brouwerDegree_Ioo_eq_of_posSignInt_eq {f g : ℝ → ℝ} {a b y₀ w₀ : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hfa : f a ≠ y₀) (hfb : f b ≠ y₀) (hga : g a ≠ w₀) (hgb : g b ≠ w₀)
    (ha_sign : posSignInt (f a - y₀) = posSignInt (g a - w₀))
    (hb_sign : posSignInt (f b - y₀) = posSignInt (g b - w₀)) :
    @brouwerDegree ℝ _ _ inst f (Set.Ioo a b) y₀ =
      @brouwerDegree ℝ _ _ inst g (Set.Ioo a b) w₀ := by
  let _ : BrouwerDegreeTheory ℝ := inst
  let H : ℝ → ℝ → ℝ := fun t x ↦ (1 - t) * f x + t * g x
  let y : ℝ → ℝ := fun t ↦ (1 - t) * y₀ + t * w₀
  have hH : ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure (Set.Ioo a b)) := by
    rw [closure_Ioo hab.ne]
    have hf' : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2) (Set.Icc 0 1 ×ˢ Set.Icc a b) :=
      hf.comp continuousOn_snd fun _ hp ↦ hp.2
    have hg' : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Set.Icc 0 1 ×ˢ Set.Icc a b) :=
      hg.comp continuousOn_snd fun _ hp ↦ hp.2
    exact ((continuousOn_const.sub continuousOn_fst).mul hf').add (continuousOn_fst.mul hg')
  have hy : ContinuousOn y (Set.Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      (continuousOn_id.mul continuousOn_const)
  have h_front : ∀ t ∈ Set.Icc 0 1, y t ∉ H t '' frontier (Set.Ioo a b) := by
    rw [frontier_Ioo hab]; rintro t ht ⟨x, rfl | rfl, hEq⟩
    · exact convex_ne_zero_of_posSignInt_eq (sub_ne_zero.mpr hfa) (sub_ne_zero.mpr hga)
        ha_sign ht (by dsimp [H, y] at hEq; linarith)
    · exact convex_ne_zero_of_posSignInt_eq (sub_ne_zero.mpr hfb) (sub_ne_zero.mpr hgb)
        hb_sign ht (by dsimp [H, y] at hEq; linarith)
  have h1 :=
    brouwerDegree_homotopy_invariant_one isOpen_Ioo (Metric.isBounded_Ioo a b) hH hy h_front
  have hH0 : H 0 = f := by ext x; simp [H]
  have hH1 : H 1 = g := by ext x; simp [H]
  simpa [y, hH0, hH1] using h1.symm

/-- If `a < b`, `f` is continuous on `Set.Icc a b`, `f a < y₀`, and `f b < y₀`, then
`brouwerDegree` on `Set.Ioo a b` at `y₀` equals `0`. -/
theorem brouwerDegree_Ioo_eq_zero_of_lt_of_lt {f : ℝ → ℝ} {a b y₀ : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hfa : f a < y₀) (hfb : f b < y₀) :
    @brouwerDegree ℝ _ _ inst f (Set.Ioo a b) y₀ = 0 := by
  let _ : BrouwerDegreeTheory ℝ := inst
  rw [brouwerDegree_Ioo_eq_of_posSignInt_eq hab hf continuousOn_const hfa.ne hfb.ne
    (w₀ := 0) (g := fun _ ↦ -1) (by norm_num) (by norm_num)
    (by rw [posSignInt_of_neg (sub_neg.mpr hfa), posSignInt_of_neg (by norm_num)])
    (by rw [posSignInt_of_neg (sub_neg.mpr hfb), posSignInt_of_neg (by norm_num)])]
  exact brouwerDegree_eq_zero_of_notMem_image isOpen_Ioo (Metric.isBounded_Ioo a b)
    continuousOn_const (by rintro ⟨_, _, hEq⟩; norm_num at hEq)
    (by rintro ⟨_, _, hEq⟩; norm_num at hEq)

/-- If `a < b`, `f` is continuous on `Set.Icc a b`, `y₀ < f a`, and `y₀ < f b`, then
`brouwerDegree` on `Set.Ioo a b` at `y₀` equals `0`. -/
theorem brouwerDegree_Ioo_eq_zero_of_gt_of_gt {f : ℝ → ℝ} {a b y₀ : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hfa : y₀ < f a) (hfb : y₀ < f b) :
    @brouwerDegree ℝ _ _ inst f (Set.Ioo a b) y₀ = 0 := by
  let _ : BrouwerDegreeTheory ℝ := inst
  rw [brouwerDegree_Ioo_eq_of_posSignInt_eq hab hf continuousOn_const hfa.ne' hfb.ne'
    (w₀ := 0) (g := fun _ ↦ 1) (by norm_num) (by norm_num)
    (by rw [posSignInt_of_pos (sub_pos.mpr hfa), posSignInt_of_pos (by norm_num)])
    (by rw [posSignInt_of_pos (sub_pos.mpr hfb), posSignInt_of_pos (by norm_num)])]
  exact brouwerDegree_eq_zero_of_notMem_image isOpen_Ioo (Metric.isBounded_Ioo a b)
    continuousOn_const (by rintro ⟨_, _, hEq⟩; norm_num at hEq)
    (by rintro ⟨_, _, hEq⟩; norm_num at hEq)

/-- If `a < b`, `f` is continuous on `Set.Icc a b`, `f a < y₀`, and `y₀ < f b`, then
`brouwerDegree` on `Set.Ioo a b` at `y₀` equals `1`. -/
theorem brouwerDegree_Ioo_eq_one_of_lt_of_lt {f : ℝ → ℝ} {a b y₀ : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hfa : f a < y₀) (hfb : y₀ < f b) :
    @brouwerDegree ℝ _ _ inst f (Set.Ioo a b) y₀ = 1 := by
  let _ : BrouwerDegreeTheory ℝ := inst
  have ham : a < (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 < b := by linarith
  rw [brouwerDegree_Ioo_eq_of_posSignInt_eq hab hf (g := fun x ↦ x) continuousOn_id
    hfa.ne hfb.ne' (w₀ := (a + b) / 2) ham.ne hmb.ne'
    (by rw [posSignInt_of_neg (sub_neg.mpr hfa), posSignInt_of_neg (sub_neg.mpr ham)])
    (by rw [posSignInt_of_pos (sub_pos.mpr hfb), posSignInt_of_pos (sub_pos.mpr hmb)])]
  exact brouwerDegree_id isOpen_Ioo (Metric.isBounded_Ioo a b) ⟨ham, hmb⟩

/-- If `a < b`, `f` is continuous on `Set.Icc a b`, `y₀ < f a`, and `f b < y₀`, then
`brouwerDegree` on `Set.Ioo a b` at `y₀` equals `-1`. -/
theorem brouwerDegree_Ioo_eq_neg_one_of_gt_of_lt {f : ℝ → ℝ} {a b y₀ : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hfa : y₀ < f a) (hfb : f b < y₀) :
    @brouwerDegree ℝ _ _ inst f (Set.Ioo a b) y₀ = -1 := by
  let _ : BrouwerDegreeTheory ℝ := inst
  let c : ℝ := 2 * b - a; let v : ℝ → ℝ := fun x ↦ |x - b| - (b - a) / 2
  have hbc : b < c := by dsimp [c]; linarith
  have hac : a < c := hab.trans hbc
  have hv_c : Continuous v := (continuous_id.sub continuous_const).abs.sub continuous_const
  have hva : 0 < v a := by dsimp [v]; rw [abs_of_neg (by linarith)]; linarith
  have hvb : v b < 0 := by dsimp [v]; rw [sub_self, abs_zero]; linarith
  have hvc : 0 < v c := by
    dsimp [v, c]; rw [show 2 * b - a - b = b - a by ring, abs_of_pos (sub_pos.mpr hab)]; linarith
  have h_tot := brouwerDegree_Ioo_eq_zero_of_gt_of_gt (inst := inst) hac hv_c.continuousOn hva hvc
  have h_r := brouwerDegree_Ioo_eq_one_of_lt_of_lt (inst := inst) hbc hv_c.continuousOn hvb hvc
  have h_add : brouwerDegree v (Set.Ioo a c) 0 =
      brouwerDegree v (Set.Ioo a b) 0 + brouwerDegree v (Set.Ioo b c) 0 := by
    apply brouwerDegree_add_of_disjoint isOpen_Ioo (Metric.isBounded_Ioo a c) hv_c.continuousOn
      isOpen_Ioo isOpen_Ioo (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt.mpr hx₁.2.le hx₂.1)
      (Set.Ioo_subset_Ioo_right hbc.le) (Set.Ioo_subset_Ioo_left hab.le)
    rw [closure_Ioo hac.ne]; rintro ⟨x, ⟨⟨hax, hxc⟩, hx_not⟩, hvx⟩; dsimp [v] at hvx
    rcases le_or_gt x b with hxb | hbx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxb)] at hvx
      exact hx_not (Or.inl ⟨by linarith, by linarith⟩)
    · rw [abs_of_pos (sub_pos.mpr hbx)] at hvx
      exact hx_not (Or.inr ⟨by linarith, by dsimp [c]; linarith⟩)
  have h_eq :=
    brouwerDegree_Ioo_eq_of_posSignInt_eq (inst := inst) hab hf hv_c.continuousOn hfa.ne' hfb.ne
    (w₀ := 0) hva.ne' hvb.ne
    (by rw [posSignInt_of_pos (sub_pos.mpr hfa), posSignInt_of_pos (sub_pos.mpr hva)])
    (by rw [posSignInt_of_neg (sub_neg.mpr hfb), posSignInt_of_neg (sub_neg.mpr hvb)])
  omega

/-- On any open interval `Set.Ioo a b`, `brouwerDegree` agrees with `intervalBrouwerDegree`
whenever `f` is continuous on `Set.Icc a b` and omits `y₀` at `a` and `b`. -/
theorem brouwerDegree_Ioo_eq_intervalBrouwerDegree {f : ℝ → ℝ} {a b y₀ : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hfa : f a ≠ y₀) (hfb : f b ≠ y₀) :
    @brouwerDegree ℝ _ _ inst f (Set.Ioo a b) y₀ = intervalBrouwerDegree f a b y₀ := by
  let _ : BrouwerDegreeTheory ℝ := inst
  by_cases hab : a < b
  · rcases lt_or_gt_of_ne hfa with hfa_lt | hfa_gt <;>
      rcases lt_or_gt_of_ne hfb with hfb_lt | hfb_gt
    · rw [brouwerDegree_Ioo_eq_zero_of_lt_of_lt hab hf hfa_lt hfb_lt,
        intervalBrouwerDegree_eq_zero_of_lt_of_lt hfa_lt hfb_lt]
    · rw [brouwerDegree_Ioo_eq_one_of_lt_of_lt hab hf hfa_lt hfb_gt,
        intervalBrouwerDegree_eq_one_of_lt_of_lt hab hfa_lt hfb_gt]
    · rw [brouwerDegree_Ioo_eq_neg_one_of_gt_of_lt hab hf hfa_gt hfb_lt,
        intervalBrouwerDegree_eq_neg_one_of_gt_of_lt hab hfa_gt hfb_lt]
    · rw [brouwerDegree_Ioo_eq_zero_of_gt_of_gt hab hf hfa_gt hfb_gt,
        intervalBrouwerDegree_eq_zero_of_gt_of_gt hfa_gt hfb_gt]
  · rw [Set.Ioo_eq_empty_of_le (not_lt.mp hab), brouwerDegree_empty,
      intervalBrouwerDegree_of_le f (not_lt.mp hab) y₀]

/-- On a finite union of pairwise disjoint open intervals `Set.Ioo (a i) (b i)`, `brouwerDegree`
equals the sum of `intervalBrouwerDegree` over `i ∈ s`. -/
theorem brouwerDegree_biUnion_Ioo_eq_sum_intervalBrouwerDegree {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) {f : ℝ → ℝ} {y₀ : ℝ}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)))
    (hf : ∀ i ∈ s, ContinuousOn f (Set.Icc (a i) (b i)))
    (hfa : ∀ i ∈ s, f (a i) ≠ y₀) (hfb : ∀ i ∈ s, f (b i) ≠ y₀) :
    @brouwerDegree ℝ _ _ inst f (⋃ i ∈ s, Set.Ioo (a i) (b i)) y₀ =
      ∑ i ∈ s, intervalBrouwerDegree f (a i) (b i) y₀ := by
  let _ : BrouwerDegreeTheory ℝ := inst
  have hf_u : ContinuousOn f (closure (⋃ i ∈ s, Set.Ioo (a i) (b i))) := by
    rw [Finset.closure_biUnion]; refine continuousOn_biUnion_of_isClosed s
      (fun i ↦ closure (Set.Ioo (a i) (b i))) (fun _ _ ↦ isClosed_closure) fun i hi ↦ ?_
    by_cases hab : a i < b i
    · rw [closure_Ioo hab.ne]; exact hf i hi
    · rw [Set.Ioo_eq_empty_of_le (not_lt.mp hab), closure_empty]; exact continuousOn_empty f
  have hy_fr : ∀ i ∈ s, y₀ ∉ f '' frontier (Set.Ioo (a i) (b i)) := fun i hi ↦ by
    by_cases hab : a i < b i
    · rw [frontier_Ioo hab]; rintro ⟨x, rfl | rfl, hEq⟩
      · exact hfa i hi hEq
      · exact hfb i hi hEq
    · rw [Set.Ioo_eq_empty_of_le (not_lt.mp hab), frontier_empty]; simp
  rw [brouwerDegree_biUnion_of_pairwiseDisjoint s (fun i ↦ Set.Ioo (a i) (b i))
    (fun _ _ ↦ isOpen_Ioo) (fun i _ ↦ Metric.isBounded_Ioo (a i) (b i)) hdisj hf_u hy_fr]
  exact Finset.sum_congr rfl fun i hi ↦
    brouwerDegree_Ioo_eq_intervalBrouwerDegree (hf i hi) (hfa i hi) (hfb i hi)

end IntervalDegreeUniqueness

section IntervalDegreeAxiomaticUniqueness

/-- Any function `d` satisfying `IsBrouwerDegree` agrees with `intervalBrouwerDegree` on open
intervals `Set.Ioo a b`. -/
theorem isBrouwerDegree_Ioo_eq {d : (ℝ → ℝ) → Set ℝ → ℝ → ℤ} (hd : IsBrouwerDegree d)
    {f : ℝ → ℝ} {a b y₀ : ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hfa : f a ≠ y₀)
    (hfb : f b ≠ y₀) : d f (Set.Ioo a b) y₀ = intervalBrouwerDegree f a b y₀ :=
  @brouwerDegree_Ioo_eq_intervalBrouwerDegree (BrouwerDegreeTheory.ofIsBrouwerDegree d hd)
    f a b y₀ hf hfa hfb

/-- Any two functions `d₁, d₂` satisfying `IsBrouwerDegree` assign the same degree on
`Set.Ioo a b`. -/
theorem isBrouwerDegree_eq_on_Ioo {d₁ d₂ : (ℝ → ℝ) → Set ℝ → ℝ → ℤ} (hd₁ : IsBrouwerDegree d₁)
    (hd₂ : IsBrouwerDegree d₂) {f : ℝ → ℝ} {a b y₀ : ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hfa : f a ≠ y₀) (hfb : f b ≠ y₀) : d₁ f (Set.Ioo a b) y₀ = d₂ f (Set.Ioo a b) y₀ := by
  rw [isBrouwerDegree_Ioo_eq hd₁ hf hfa hfb, isBrouwerDegree_Ioo_eq hd₂ hf hfa hfb]

/-- Any function `d` satisfying `IsBrouwerDegree` on a finite union of pairwise disjoint open
intervals `Set.Ioo (a i) (b i)` equals the sum of `intervalBrouwerDegree`. -/
theorem isBrouwerDegree_biUnion_Ioo_eq {d : (ℝ → ℝ) → Set ℝ → ℝ → ℤ} (hd : IsBrouwerDegree d)
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {f : ℝ → ℝ} {y₀ : ℝ}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)))
    (hf : ∀ i ∈ s, ContinuousOn f (Set.Icc (a i) (b i)))
    (hfa : ∀ i ∈ s, f (a i) ≠ y₀) (hfb : ∀ i ∈ s, f (b i) ≠ y₀) :
    d f (⋃ i ∈ s, Set.Ioo (a i) (b i)) y₀ = ∑ i ∈ s, intervalBrouwerDegree f (a i) (b i) y₀ :=
  @brouwerDegree_biUnion_Ioo_eq_sum_intervalBrouwerDegree
    (BrouwerDegreeTheory.ofIsBrouwerDegree d hd) ι s a b f y₀ hdisj hf hfa hfb

/-- Any two functions `d₁, d₂` satisfying `IsBrouwerDegree` agree on any finite union of pairwise
disjoint open intervals `Set.Ioo (a i) (b i)`. -/
theorem isBrouwerDegree_eq_on_biUnion_Ioo {d₁ d₂ : (ℝ → ℝ) → Set ℝ → ℝ → ℤ}
    (hd₁ : IsBrouwerDegree d₁) (hd₂ : IsBrouwerDegree d₂) {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {f : ℝ → ℝ} {y₀ : ℝ} (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)))
    (hf : ∀ i ∈ s, ContinuousOn f (Set.Icc (a i) (b i)))
    (hfa : ∀ i ∈ s, f (a i) ≠ y₀) (hfb : ∀ i ∈ s, f (b i) ≠ y₀) :
    d₁ f (⋃ i ∈ s, Set.Ioo (a i) (b i)) y₀ = d₂ f (⋃ i ∈ s, Set.Ioo (a i) (b i)) y₀ := by
  rw [isBrouwerDegree_biUnion_Ioo_eq hd₁ s a b hdisj hf hfa hfb,
    isBrouwerDegree_biUnion_Ioo_eq hd₂ s a b hdisj hf hfa hfb]

end IntervalDegreeAxiomaticUniqueness

section GlobalOneDimUniqueness

/-- The set of integer indices `k : ℤ` whose closed cell `Set.Icc (k * h) ((k + 1) * h)` lies in
`V`. -/
def activeGridSet (V : Set ℝ) (h : ℝ) : Set ℤ :=
  {k : ℤ | Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆ V}

/-- Definitional equality for `Dynamics.activeGridSet`. -/
theorem activeGridSet_def (V : Set ℝ) (h : ℝ) :
    activeGridSet V h = {k : ℤ | Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆ V} := rfl

/-- Membership characterization for `Dynamics.activeGridSet`. -/
@[simp, grind =]
lemma mem_activeGridSet_iff {V : Set ℝ} {h : ℝ} {k : ℤ} :
    k ∈ activeGridSet V h ↔ Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆ V := Iff.rfl

/-- The finite set of active grid cells `Set.Icc (k * h) ((k + 1) * h) ⊆ V` (or `∅` when
`activeGridSet V h` is infinite). -/
noncomputable def activeGrid (V : Set ℝ) (h : ℝ) : Finset ℤ :=
  @dite (Finset ℤ) (activeGridSet V h).Finite (Classical.propDecidable _)
    (fun hfin ↦ hfin.toFinset) (fun _ ↦ ∅)

/-- Definitional equality for `Dynamics.activeGrid`. -/
theorem activeGrid_def (V : Set ℝ) (h : ℝ) :
    activeGrid V h =
      @dite (Finset ℤ) (activeGridSet V h).Finite (Classical.propDecidable _)
        (fun hfin ↦ hfin.toFinset) (fun _ ↦ ∅) := rfl

/-- Membership characterization for `Dynamics.activeGrid` when `V` is bounded and `0 < h`. -/
theorem mem_activeGrid_iff {V : Set ℝ} {h : ℝ} (hV : Bornology.IsBounded V) (hh : 0 < h) {k : ℤ} :
    k ∈ activeGrid V h ↔ Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) ⊆ V := by
  classical
  have hfin : (activeGridSet V h).Finite := by
    obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : ℝ)
    let N : ℤ := ⌈|R| / h⌉ + 1
    refine (Set.finite_Icc (-N) N).subset fun j hj ↦ ?_
    have h_ball := hR (hj ⟨le_rfl, by linarith⟩)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at h_ball
    have h_N : |(j : ℝ)| ≤ (N : ℝ) := ((le_div_iff₀ hh).mpr (h_ball.trans (le_abs_self R))).trans
      (by dsimp [N]; push_cast; linarith [Int.le_ceil (|R| / h)])
    rw [abs_le] at h_N; exact ⟨by exact_mod_cast h_N.1, by exact_mod_cast h_N.2⟩
  simp only [activeGrid_def, hfin, ↓reduceDIte, Set.Finite.mem_toFinset, mem_activeGridSet_iff]

/-- The active grid of the empty set is empty for every `0 ≤ h`. -/
@[simp, grind =]
lemma activeGrid_empty {h : ℝ} (hh : 0 ≤ h) : activeGrid ∅ h = ∅ := by
  classical
  have hempty : activeGridSet ∅ h = ∅ := by
    ext k; simp only [mem_activeGridSet_iff, Set.subset_empty_iff, Set.mem_empty_iff_false,
      iff_false]
    exact (Set.nonempty_Icc.mpr (by linarith)).ne_empty
  simp [activeGrid_def, hempty]

/-- If a closed interval `Set.Icc a b` meets an open set `V ⊆ ℝ` but is not contained in `V`, then
it meets `frontier V`. -/
theorem nonempty_Icc_inter_frontier_of_not_subset {V : Set ℝ} {a b : ℝ} (hV : IsOpen V)
    (h_meet : (Set.Icc a b ∩ V).Nonempty) (h_not_sub : ¬ Set.Icc a b ⊆ V) :
    (Set.Icc a b ∩ frontier V).Nonempty := by
  by_contra h_empty; refine h_not_sub (isPreconnected_Icc.subset_of_closure_inter_subset hV h_meet
    fun x ⟨hx_cl, hx_Icc⟩ ↦ by
      by_contra h; exact h_empty ⟨x, hx_Icc, hx_cl, by rwa [hV.interior_eq]⟩)

/-- A continuous real-valued function that is strictly positive on a compact set `K` has a strict
positive lower bound on `K`. -/
theorem exists_pos_lt_of_isCompact_of_forall_pos {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {F : α → ℝ} (hF : ContinuousOn F K)
    (hpos : ∀ p ∈ K, 0 < F p) : ∃ δ > 0, ∀ p ∈ K, δ < F p := by
  by_cases hne : K.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hF
    exact ⟨F p₀ / 2, half_pos (hpos p₀ hp₀),
      fun p hp ↦ (half_lt_self (hpos p₀ hp₀)).trans_le (isMinOn_iff.mp hmin p hp)⟩
  · exact ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩

/-- If `f` is continuous on `closure V` (`V` bounded) and omits `y₀` on a closed subset
`K ⊆ closure V`, then `f x ≠ y₀` for all `x ∈ closure V` within some positive distance `δ` of `K`.
-/
theorem exists_pos_forall_ne_of_isClosed_subset_closure {f : ℝ → ℝ} {V K : Set ℝ} {y₀ : ℝ}
    (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    (hK_closed : IsClosed K) (hK_sub : K ⊆ closure V) (hy₀ : y₀ ∉ f '' K) :
    ∃ δ > 0, ∀ x ∈ closure V, ∀ z ∈ K, |x - z| ≤ δ → f x ≠ y₀ := by
  have h_cl : IsCompact (closure V) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hV_bdd.closure⟩
  have hK : IsCompact K := h_cl.of_isClosed_subset hK_closed hK_sub
  have hZ : IsCompact (closure V ∩ f ⁻¹' {y₀}) := h_cl.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) Set.inter_subset_left
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_lt_of_isCompact_of_forall_pos (hZ.prod hK)
    (continuous_fst.sub continuous_snd).abs.continuousOn fun ⟨x, z⟩ ⟨⟨_, hfx⟩, hz⟩ ↦ by
      dsimp; rw [abs_pos, sub_ne_zero]; rintro rfl
      exact hy₀ ⟨x, hz, Set.mem_singleton_iff.mp hfx⟩
  exact ⟨δ, hδ_pos, fun x hx z hz hle hfx ↦
    not_lt_of_ge hle (hδ (x, z) ⟨⟨hx, Set.mem_singleton_iff.mpr hfx⟩, hz⟩)⟩

/-- If `f` is continuous on `closure V` (`V` bounded) and `y₀ ∉ f '' frontier V`, then `f x ≠ y₀`
for all `x ∈ closure V` within some positive distance `δ` of `frontier V`. -/
theorem exists_pos_forall_ne_of_notMem_image_frontier {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ}
    (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    (hy₀ : y₀ ∉ f '' frontier V) :
    ∃ δ > 0, ∀ x ∈ closure V, ∀ z ∈ frontier V, |x - z| ≤ δ → f x ≠ y₀ :=
  exists_pos_forall_ne_of_isClosed_subset_closure hV_bdd hf isClosed_frontier
    frontier_subset_closure hy₀

/-- If cell `k` lies in `activeGrid V h` while `k + 1` does not, then the right endpoint
`((k + 1 : ℤ) : ℝ) * h` lies in `V` and within distance `h` of `frontier V`. -/
theorem exists_frontier_dist_le_of_succ_not_mem_activeGrid {V : Set ℝ} {h : ℝ}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hh : 0 < h)
    {k : ℤ} (hk : k ∈ activeGrid V h) (hk_succ : k + 1 ∉ activeGrid V h) :
    ((k + 1 : ℤ) : ℝ) * h ∈ V ∧ ∃ z ∈ frontier V, |((k + 1 : ℤ) : ℝ) * h - z| ≤ h := by
  rw [mem_activeGrid_iff hV_bdd hh] at hk hk_succ
  have hx_V : ((k + 1 : ℤ) : ℝ) * h ∈ V :=
    hk (by rw [show ((k + 1 : ℤ) : ℝ) * h = ((k : ℝ) + 1) * h by push_cast; ring]
           exact ⟨by linarith, le_rfl⟩)
  obtain ⟨z, hz_Icc, hz_fr⟩ := nonempty_Icc_inter_frontier_of_not_subset hV_open
    ⟨((k + 1 : ℤ) : ℝ) * h, ⟨le_rfl, by linarith⟩, hx_V⟩ hk_succ
  exact ⟨hx_V, z, hz_fr, abs_le.mpr ⟨by linarith [hz_Icc.2], by linarith [hz_Icc.1]⟩⟩

/-- If cell `k` lies in `activeGrid V h` while `k - 1` does not, then the left endpoint
`(k : ℝ) * h` lies in `V` and within distance `h` of `frontier V`. -/
theorem exists_frontier_dist_le_of_pred_not_mem_activeGrid {V : Set ℝ} {h : ℝ}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hh : 0 < h)
    {k : ℤ} (hk : k ∈ activeGrid V h) (hk_pred : k - 1 ∉ activeGrid V h) :
    (k : ℝ) * h ∈ V ∧ ∃ z ∈ frontier V, |(k : ℝ) * h - z| ≤ h := by
  rw [mem_activeGrid_iff hV_bdd hh] at hk hk_pred
  have hx_eq : (k : ℝ) * h = (((k - 1 : ℤ) : ℝ) + 1) * h := by push_cast; ring
  have hx_V : (k : ℝ) * h ∈ V := hk ⟨le_rfl, by linarith⟩
  obtain ⟨z, hz_Icc, hz_fr⟩ := nonempty_Icc_inter_frontier_of_not_subset hV_open
    ⟨(k : ℝ) * h, ⟨by rw [hx_eq]; linarith, by rw [hx_eq]⟩, hx_V⟩ hk_pred
  exact ⟨hx_V, z, hz_fr, abs_le.mpr ⟨by linarith [hz_Icc.2, hx_eq], by linarith [hz_Icc.1, hx_eq]⟩⟩

/-- Every finite set `S : Finset ℤ` decomposes into a finite family of pairwise disjoint maximal
contiguous integer intervals `Finset.Ico p.1 p.2` (`p.1 < p.2`) with `p.1 - 1 ∉ S` and `p.2 ∉ S`.
-/
theorem exists_contiguous_ico_decomp (S : Finset ℤ) :
    ∃ B : Finset (ℤ × ℤ),
      (∀ p ∈ B, p.1 < p.2 ∧ Finset.Ico p.1 p.2 ⊆ S ∧ p.1 - 1 ∉ S ∧ p.2 ∉ S) ∧
      (B : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ Finset.Ico p.1 p.2) ∧
      (∀ k ∈ S, ∃ p ∈ B, k ∈ Finset.Ico p.1 p.2) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn; by_cases hS : S.Nonempty
    · let a := S.min' hS
      have ha_mem : a ∈ S := S.min'_mem hS
      have ha_le : ∀ x ∈ S, a ≤ x := fun x hx ↦ S.min'_le x hx
      have ha_pred : a - 1 ∉ S := fun h ↦ by linarith [ha_le (a - 1) h]
      let S' := S.filter (fun m ↦ Finset.Ico a (m + 1) ⊆ S)
      have ha_S' : a ∈ S' := Finset.mem_filter.mpr ⟨ha_mem, fun x hx ↦ by
        rw [Finset.mem_Ico] at hx; rwa [show x = a by omega]⟩
      let b := S'.max' ⟨a, ha_S'⟩ + 1
      have hab : a < b := by have := S'.le_max' a ha_S'; omega
      have hIco_sub : Finset.Ico a b ⊆ S := (Finset.mem_filter.mp (S'.max'_mem ⟨a, ha_S'⟩)).2
      have hb_not_mem : b ∉ S := fun hb_S ↦ by
        have hb_S' : b ∈ S' := Finset.mem_filter.mpr ⟨hb_S, fun x hx ↦ by
          rw [Finset.mem_Ico] at hx; rcases eq_or_lt_of_le (by omega : x ≤ b) with rfl | hlt
          · exact hb_S
          · exact hIco_sub (Finset.mem_Ico.mpr ⟨hx.1, hlt⟩)⟩
        have := S'.le_max' b hb_S'; omega
      let S_rest := S \ Finset.Ico a b
      have h_gt_b : ∀ x ∈ S_rest, b < x := fun x hx ↦ by
        rw [Finset.mem_sdiff, Finset.mem_Ico] at hx; have hax : a ≤ x := ha_le x hx.1
        exact (eq_or_lt_of_le (by omega : b ≤ x)).resolve_left fun hbx ↦ hb_not_mem (hbx ▸ hx.1)
      have h_card_lt : S_rest.card < S.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h_eq ↦ by
          have := h_gt_b a (h_eq.symm ▸ ha_mem); omega⟩)
      obtain ⟨B_rest, hB_props, hB_disj, hB_cov⟩ := ih S_rest.card h_card_lt S_rest rfl
      refine ⟨insert (a, b) B_rest, fun p hp ↦ ?_, ?_, fun k hk ↦ ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp_rest
        · exact ⟨hab, hIco_sub, ha_pred, hb_not_mem⟩
        · obtain ⟨hp_lt, hp_sub, hp_pred, hp_end⟩ := hB_props p hp_rest
          have hb_lt_p1 : b < p.1 := h_gt_b p.1 (hp_sub (Finset.mem_Ico.mpr ⟨le_rfl, hp_lt⟩))
          exact ⟨hp_lt, hp_sub.trans Finset.sdiff_subset,
            fun h_in ↦ hp_pred (Finset.mem_sdiff.mpr ⟨h_in, by rw [Finset.mem_Ico]; omega⟩),
            fun h_in ↦ hp_end (Finset.mem_sdiff.mpr ⟨h_in, by rw [Finset.mem_Ico]; omega⟩)⟩
      · rw [Finset.coe_insert]
        exact hB_disj.insert fun p hp_rest _ ↦ Finset.disjoint_left.mpr fun x hx_ab hx_p ↦
          (Finset.mem_sdiff.mp ((hB_props p hp_rest).2.1 hx_p)).2 hx_ab
      · by_cases hk_ab : k ∈ Finset.Ico a b
        · exact ⟨(a, b), Finset.mem_insert_self _ _, hk_ab⟩
        · obtain ⟨p, hp, hkp⟩ := hB_cov k (Finset.mem_sdiff.mpr ⟨hk, hk_ab⟩)
          exact ⟨p, Finset.mem_insert_of_mem hp, hkp⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS; exact ⟨∅, by simp, by simp, by simp⟩

private lemma mem_Icc_floor_div_mul {h : ℝ} (hh : 0 < h) (x : ℝ) :
    x ∈ Set.Icc ((⌊x / h⌋ : ℝ) * h) (((⌊x / h⌋ : ℝ) + 1) * h) :=
  ⟨(le_div_iff₀ hh).mp (Int.floor_le (x / h)),
   ((div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))).le⟩

private lemma floor_div_mem_Ico_of_mem_Ico {a b : ℤ} {h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Ico ((a : ℝ) * h) ((b : ℝ) * h)) : ⌊x / h⌋ ∈ Finset.Ico a b :=
  Finset.mem_Ico.mpr ⟨Int.le_floor.mpr ((le_div_iff₀ hh).mpr hx.1), not_le.mp fun h_le ↦
    not_lt_of_ge ((mul_le_mul_of_nonneg_right (by exact_mod_cast h_le) hh.le).trans
      (mem_Icc_floor_div_mul hh x).1) hx.2⟩

private lemma Icc_mul_subset_and_endpoints_ne_of_ico_sub_activeGrid {f : ℝ → ℝ} {V : Set ℝ}
    {y₀ h : ℝ} {p : ℤ × ℤ} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hh : 0 < h)
    (h_sep_h : ∀ x ∈ closure V, ∀ z ∈ frontier V, |x - z| ≤ h → f x ≠ y₀)
    (hp_lt : p.1 < p.2) (hp_sub : Finset.Ico p.1 p.2 ⊆ activeGrid V h)
    (hp_pred : p.1 - 1 ∉ activeGrid V h) (hp_end : p.2 ∉ activeGrid V h) :
    Set.Icc ((p.1 : ℝ) * h) ((p.2 : ℝ) * h) ⊆ V ∧
      f ((p.1 : ℝ) * h) ≠ y₀ ∧ f ((p.2 : ℝ) * h) ≠ y₀ := by
  have hp2_s : (p.2 - 1) + 1 ∉ activeGrid V h := by rwa [sub_add_cancel]
  obtain ⟨hp1_V, z₁, hz₁_fr, hz₁_d⟩ := exists_frontier_dist_le_of_pred_not_mem_activeGrid
    hV_open hV_bdd hh (hp_sub (Finset.mem_Ico.mpr ⟨le_rfl, hp_lt⟩)) hp_pred
  obtain ⟨hp2_V, z₂, hz₂_fr, hz₂_d⟩ := exists_frontier_dist_le_of_succ_not_mem_activeGrid
    hV_open hV_bdd hh (hp_sub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) hp2_s
  rw [sub_add_cancel] at hp2_V hz₂_d
  refine ⟨fun x hx ↦ ?_, h_sep_h _ (subset_closure hp1_V) z₁ hz₁_fr hz₁_d,
    h_sep_h _ (subset_closure hp2_V) z₂ hz₂_fr hz₂_d⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact ((mem_activeGrid_iff (k := p.2 - 1) hV_bdd hh).mp
      (hp_sub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)))
      ⟨by push_cast; linarith, by push_cast; linarith⟩
  · exact ((mem_activeGrid_iff hV_bdd hh).mp
      (hp_sub (floor_div_mem_Ico_of_mem_Ico hh ⟨hx.1, hlt⟩))) (mem_Icc_floor_div_mul hh x)

/-- For any admissible triple `(f, V, y₀)` on `ℝ`, there exist a finite family `B` of integer
endpoint pairs and a step size `h > 0` such that the open intervals `Set.Ioo (p.1 * h) (p.2 * h)`
(`p ∈ B`) are pairwise disjoint, have closures inside `V`, omit `y₀` at their endpoints under `f`,
and cover `{x ∈ closure V | f x = y₀}`. -/
theorem exists_finset_pairwiseDisjoint_Ioo_subset_and_notMem_image_diff
    {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hf : ContinuousOn f (closure V)) (hy₀ : y₀ ∉ f '' frontier V) :
    ∃ (B : Finset (ℤ × ℤ)) (h : ℝ), 0 < h ∧
      (B : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ Set.Ioo ((p.1 : ℝ) * h) ((p.2 : ℝ) * h)) ∧
      (∀ p ∈ B, p.1 < p.2 ∧ Set.Icc ((p.1 : ℝ) * h) ((p.2 : ℝ) * h) ⊆ V ∧
        f ((p.1 : ℝ) * h) ≠ y₀ ∧ f ((p.2 : ℝ) * h) ≠ y₀) ∧
      y₀ ∉ f '' (closure V \ ⋃ p ∈ B, Set.Ioo ((p.1 : ℝ) * h) ((p.2 : ℝ) * h)) := by
  obtain ⟨δ, hδ_pos, h_sep⟩ := exists_pos_forall_ne_of_notMem_image_frontier hV_bdd hf hy₀
  let h : ℝ := δ / 2
  have hh : 0 < h := half_pos hδ_pos
  have h_sep_h : ∀ x ∈ closure V, ∀ z ∈ frontier V, |x - z| ≤ h → f x ≠ y₀ :=
    fun x hx z hz hle ↦ h_sep x hx z hz (hle.trans (half_lt_self hδ_pos).le)
  obtain ⟨B, hB_props, hB_disj, hB_cov⟩ := exists_contiguous_ico_decomp (activeGrid V h)
  have h_ends : ∀ p ∈ B, p.1 < p.2 ∧ Set.Icc ((p.1 : ℝ) * h) ((p.2 : ℝ) * h) ⊆ V ∧
      f ((p.1 : ℝ) * h) ≠ y₀ ∧ f ((p.2 : ℝ) * h) ≠ y₀ := fun p hp ↦ by
    obtain ⟨hp_lt, hp_sub, hp_pred, hp_end⟩ := hB_props p hp
    exact ⟨hp_lt, Icc_mul_subset_and_endpoints_ne_of_ico_sub_activeGrid hV_open hV_bdd hh h_sep_h
      hp_lt hp_sub hp_pred hp_end⟩
  have h_pdisj : (B : Set (ℤ × ℤ)).PairwiseDisjoint
      (fun p ↦ Set.Ioo ((p.1 : ℝ) * h) ((p.2 : ℝ) * h)) :=
    fun _ hp _ hq hpq ↦ Set.disjoint_left.mpr fun _ hxp hxq ↦
      Finset.disjoint_left.mp (hB_disj hp hq hpq)
        (floor_div_mem_Ico_of_mem_Ico hh ⟨hxp.1.le, hxp.2⟩)
        (floor_div_mem_Ico_of_mem_Ico hh ⟨hxq.1.le, hxq.2⟩)
  refine ⟨B, h, hh, h_pdisj, h_ends, ?_⟩; rintro ⟨x, ⟨hx_cl, hx_not_u⟩, hfx⟩
  let k := ⌊x / h⌋
  have hx_cell : x ∈ Set.Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) := mem_Icc_floor_div_mul hh x
  by_cases hk : k ∈ activeGrid V h
  · obtain ⟨p, hpB, hkp⟩ := hB_cov k hk; rw [Finset.mem_Ico] at hkp
    have hp1_le : (p.1 : ℝ) * h ≤ x :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hkp.1) hh.le).trans hx_cell.1
    have hxp2_le : x ≤ (p.2 : ℝ) * h :=
      hx_cell.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkp.2) hh.le)
    rcases eq_or_lt_of_le hp1_le with h_eq_l | h_gt_l
    · exact (h_ends p hpB).2.2.1 (h_eq_l ▸ hfx)
    · rcases eq_or_lt_of_le hxp2_le with rfl | h_lt_r
      · exact (h_ends p hpB).2.2.2 hfx
      · exact hx_not_u (Set.mem_biUnion hpB ⟨h_gt_l, h_lt_r⟩)
  · by_cases hx_V : x ∈ V
    · obtain ⟨z, hz_Icc, hz_fr⟩ := nonempty_Icc_inter_frontier_of_not_subset hV_open
        ⟨x, hx_cell, hx_V⟩ (by rwa [mem_activeGrid_iff hV_bdd hh] at hk)
      exact h_sep_h x hx_cl z hz_fr
        (abs_le.mpr ⟨by linarith [hx_cell.1, hz_Icc.2], by linarith [hx_cell.2, hz_Icc.1]⟩) hfx
    · exact hy₀ ⟨x, ⟨hx_cl, by rwa [hV_open.interior_eq]⟩, hfx⟩

/-- On any bounded open set `V ⊆ ℝ`, if pairwise disjoint open subintervals
`Set.Ioo (a i) (b i) ⊆ V` (`i ∈ s`) cover `{x ∈ closure V | f x = y₀}` and `f` is continuous on
`Set.Icc (a i) (b i)` omitting `y₀` at `a i` and `b i`, then `brouwerDegree` on `V` equals the sum
of `intervalBrouwerDegree`. -/
theorem brouwerDegree_eq_sum_intervalBrouwerDegree_of_subset {inst : BrouwerDegreeTheory ℝ}
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    (hUV : ∀ i ∈ s, Set.Ioo (a i) (b i) ⊆ V)
    (hf_Icc : ∀ i ∈ s, ContinuousOn f (Set.Icc (a i) (b i)))
    (hfa : ∀ i ∈ s, f (a i) ≠ y₀) (hfb : ∀ i ∈ s, f (b i) ≠ y₀)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)))
    (hy₀ : y₀ ∉ f '' (closure V \ ⋃ i ∈ s, Set.Ioo (a i) (b i))) :
    @brouwerDegree ℝ _ _ inst f V y₀ = ∑ i ∈ s, intervalBrouwerDegree f (a i) (b i) y₀ := by
  let _ : BrouwerDegreeTheory ℝ := inst
  rw [brouwerDegree_eq_sum_of_pairwiseDisjoint s (fun i ↦ Set.Ioo (a i) (b i)) hV_open hV_bdd hf
    (fun _ _ ↦ isOpen_Ioo) hUV hdisj hy₀]
  exact Finset.sum_congr rfl fun i hi ↦
    brouwerDegree_Ioo_eq_intervalBrouwerDegree (hf_Icc i hi) (hfa i hi) (hfb i hi)

/-- Global uniqueness of the one-dimensional Brouwer degree: any two functions satisfying
`IsBrouwerDegree` agree on every bounded open subset `V ⊆ ℝ`, continuous map `f` on `closure V`,
and target value `y₀ ∉ f '' frontier V`. -/
theorem isBrouwerDegree_unique {d₁ d₂ : (ℝ → ℝ) → Set ℝ → ℝ → ℤ} (hd₁ : IsBrouwerDegree d₁)
    (hd₂ : IsBrouwerDegree d₂) {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hf : ContinuousOn f (closure V))
    (hy₀ : y₀ ∉ f '' frontier V) : d₁ f V y₀ = d₂ f V y₀ := by
  obtain ⟨B, h, _, hB_disj, hB_props, hy₀_diff⟩ :=
    exists_finset_pairwiseDisjoint_Ioo_subset_and_notMem_image_diff hV_open hV_bdd hf hy₀
  have hUV : ∀ p ∈ B, Set.Ioo ((p.1 : ℝ) * h) ((p.2 : ℝ) * h) ⊆ V :=
    fun p hp ↦ Set.Ioo_subset_Icc_self.trans (hB_props p hp).2.1
  have hf_Icc : ∀ p ∈ B, ContinuousOn f (Set.Icc ((p.1 : ℝ) * h) ((p.2 : ℝ) * h)) :=
    fun p hp ↦ hf.mono ((hB_props p hp).2.1.trans subset_closure)
  exact (@brouwerDegree_eq_sum_intervalBrouwerDegree_of_subset
      (BrouwerDegreeTheory.ofIsBrouwerDegree d₁ hd₁) (ℤ × ℤ) B (fun p ↦ (p.1 : ℝ) * h)
      (fun p ↦ (p.2 : ℝ) * h) f V y₀ hV_open hV_bdd hf hUV hf_Icc
      (fun p hp ↦ (hB_props p hp).2.2.1) (fun p hp ↦ (hB_props p hp).2.2.2) hB_disj hy₀_diff).trans
    (@brouwerDegree_eq_sum_intervalBrouwerDegree_of_subset
      (BrouwerDegreeTheory.ofIsBrouwerDegree d₂ hd₂) (ℤ × ℤ) B (fun p ↦ (p.1 : ℝ) * h)
      (fun p ↦ (p.2 : ℝ) * h) f V y₀ hV_open hV_bdd hf hUV hf_Icc
      (fun p hp ↦ (hB_props p hp).2.2.1) (fun p hp ↦ (hB_props p hp).2.2.2) hB_disj hy₀_diff).symm

/-- Global uniqueness of the one-dimensional Brouwer degree on any `IsAdmissibleTriple`. -/
theorem isBrouwerDegree_eq_of_isAdmissibleTriple {d₁ d₂ : (ℝ → ℝ) → Set ℝ → ℝ → ℤ}
    (hd₁ : IsBrouwerDegree d₁) (hd₂ : IsBrouwerDegree d₂) {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ}
    (ht : IsAdmissibleTriple f V y₀) : d₁ f V y₀ = d₂ f V y₀ :=
  isBrouwerDegree_unique hd₁ hd₂ ht.isOpen ht.isBounded ht.continuousOn ht.notMem_image_frontier

/-- Any two `BrouwerDegreeTheory ℝ` instances assign the same `brouwerDegree` to every admissible
triple `(f, V, y₀)` on `ℝ`. -/
theorem brouwerDegree_eq_of_isAdmissibleTriple (inst₁ inst₂ : BrouwerDegreeTheory ℝ)
    {f : ℝ → ℝ} {V : Set ℝ} {y₀ : ℝ} (ht : IsAdmissibleTriple f V y₀) :
    @brouwerDegree ℝ _ _ inst₁ f V y₀ = @brouwerDegree ℝ _ _ inst₂ f V y₀ :=
  isBrouwerDegree_eq_of_isAdmissibleTriple
    (@BrouwerDegreeTheory.isBrouwerDegree_deg ℝ _ _ inst₁)
    (@BrouwerDegreeTheory.isBrouwerDegree_deg ℝ _ _ inst₂) ht

end GlobalOneDimUniqueness

end Dynamics
