module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# McShane–Whitney Lipschitz Extensions on Pseudometric Spaces

This module formalizes the classical McShane lower extension $F^M$, Whitney upper extension $F^W$,
and convex-combination extension $F_\alpha = (1 - \alpha) F^M + \alpha F^W$ for real-valued
$K$-Lipschitz functions defined on a nonempty subset $S$ of a pseudometric space $M$, together with
exact extension on $S$, $K$-Lipschitz continuity on $M$ for $\alpha \in [0, 1]$, and the
extremal sandwich inequality $F^M(x) \le F(x) \le F^W(x)$ for every $K$-Lipschitz extension $F$ of
$\varphi_0$.

## Main declarations

- `Metric.mcShaneExt`: $F^M(x) = \sup_{u \in S} (\varphi_0(u) - K \, d(x, u))$.
- `Metric.whitneyExt`: $F^W(x) = \inf_{u \in S} (\varphi_0(u) + K \, d(x, u))$.
- `Metric.mcShaneWhitneyExt`: $F_\alpha(x) = (1 - \alpha) F^M(x) + \alpha F^W(x)$.
- `Metric.mcShaneExt_eq_on`, `Metric.whitneyExt_eq_on`, `Metric.mcShaneWhitneyExt_eq_on`:
  exact agreement with $\varphi_0$ on $S$.
- `Metric.mcShaneExt_abs_sub_le`, `Metric.whitneyExt_abs_sub_le`,
  `Metric.mcShaneWhitneyExt_abs_sub_le`, `Metric.lipschitzWith_mcShaneExt`,
  `Metric.lipschitzWith_whitneyExt`, `Metric.lipschitzWith_mcShaneWhitneyExt`:
  $K$-Lipschitz continuity on $M$.
- `Metric.mcShaneExt_le_of_lipschitz_of_eqOn`, `Metric.le_whitneyExt_of_lipschitz_of_eqOn`,
  `Metric.mcShaneWhitneyExt_sandwich`: extremal sandwich inequality $F^M \le F \le F^W$.
-/

public section

namespace Metric

open scoped NNReal

section McShaneWhitney

variable {M : Type*} [PseudoMetricSpace M]

/-- McShane lower $K$-Lipschitz extension
$F^M(x) = \sup_{u \in S} (\varphi_0(u) - K \, d(x, u))$ of $\varphi_0 : S \to \mathbb{R}$. -/
noncomputable def mcShaneExt (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) : ℝ :=
  ⨆ u : S, (φ₀ u - K * dist x u.1)

/-- Definitional unfolding of `Metric.mcShaneExt`. -/
theorem mcShaneExt_def (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) :
    mcShaneExt S φ₀ K x = ⨆ u : S, (φ₀ u - K * dist x u.1) := by
  unfold mcShaneExt; rfl

/-- Whitney upper $K$-Lipschitz extension
$F^W(x) = \inf_{u \in S} (\varphi_0(u) + K \, d(x, u))$ of $\varphi_0 : S \to \mathbb{R}$. -/
noncomputable def whitneyExt (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) : ℝ :=
  ⨅ u : S, (φ₀ u + K * dist x u.1)

/-- Definitional unfolding of `Metric.whitneyExt`. -/
theorem whitneyExt_def (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) :
    whitneyExt S φ₀ K x = ⨅ u : S, (φ₀ u + K * dist x u.1) := by
  unfold whitneyExt; rfl

/-- Convex combination $F_\alpha(x) = (1 - \alpha) F^M(x) + \alpha F^W(x)$ of the McShane and
Whitney extensions. -/
noncomputable def mcShaneWhitneyExt (S : Set M) (φ₀ : S → ℝ) (K α : ℝ) (x : M) : ℝ :=
  (1 - α) * mcShaneExt S φ₀ K x + α * whitneyExt S φ₀ K x

/-- Definitional unfolding of `Metric.mcShaneWhitneyExt`. -/
theorem mcShaneWhitneyExt_def (S : Set M) (φ₀ : S → ℝ) (K α : ℝ) (x : M) :
    mcShaneWhitneyExt S φ₀ K α x =
      (1 - α) * mcShaneExt S φ₀ K x + α * whitneyExt S φ₀ K x := by
  unfold mcShaneWhitneyExt; rfl

/-- Upper boundedness of the defining McShane supremum range at any `x : M`. -/
theorem bddAbove_mcShaneExt_range {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x : M) :
    BddAbove (Set.range fun u : S ↦ φ₀ u - K * dist x u.1) := by
  obtain ⟨u₀, hu₀⟩ := hS
  refine ⟨φ₀ ⟨u₀, hu₀⟩ + K * dist x u₀, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 : φ₀ u - φ₀ ⟨u₀, hu₀⟩ ≤ K * dist u.1 u₀ := (le_abs_self _).trans (hlip u ⟨u₀, hu₀⟩)
  have htri := mul_le_mul_of_nonneg_left (dist_triangle_left u.1 u₀ x) hK
  linarith

/-- Lower boundedness of the defining Whitney infimum range at any `x : M`. -/
theorem bddBelow_whitneyExt_range {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x : M) :
    BddBelow (Set.range fun u : S ↦ φ₀ u + K * dist x u.1) := by
  obtain ⟨u₀, hu₀⟩ := hS
  refine ⟨φ₀ ⟨u₀, hu₀⟩ - K * dist x u₀, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 : φ₀ ⟨u₀, hu₀⟩ - φ₀ u ≤ K * dist u.1 u₀ := by
    rw [dist_comm]
    exact (le_abs_self _).trans (hlip ⟨u₀, hu₀⟩ u)
  have htri := mul_le_mul_of_nonneg_left (dist_triangle_left u.1 u₀ x) hK
  linarith

/-- Ordering $F^M(x) \le F^W(x)$ between McShane and Whitney extensions. -/
theorem mcShaneExt_le_whitneyExt {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x : M) :
    mcShaneExt S φ₀ K x ≤ whitneyExt S φ₀ K x := by
  have : Nonempty S := hS.to_subtype
  rw [mcShaneExt_def, whitneyExt_def]
  refine ciSup_le fun u ↦ le_ciInf fun w ↦ ?_
  have h1 : φ₀ u - φ₀ w ≤ K * dist u.1 w.1 := (le_abs_self _).trans (hlip u w)
  have htri := mul_le_mul_of_nonneg_left (dist_triangle_left u.1 w.1 x) hK
  linarith

/-- Exact agreement of `Metric.mcShaneExt` with `φ₀` on `S`. -/
theorem mcShaneExt_eq_on {S : Set M} {φ₀ : S → ℝ} {K : ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (u : S) :
    mcShaneExt S φ₀ K u.1 = φ₀ u := by
  have : Nonempty S := ⟨u⟩
  have hle : ∀ w : S, φ₀ w - K * dist u.1 w.1 ≤ φ₀ u := fun w ↦ by
    have h1 : φ₀ w - φ₀ u ≤ K * dist u.1 w.1 := by
      rw [dist_comm]
      exact (le_abs_self _).trans (hlip w u)
    linarith
  rw [mcShaneExt_def]
  exact le_antisymm (ciSup_le hle) (by simpa using le_ciSup ⟨φ₀ u, Set.forall_mem_range.mpr hle⟩ u)

/-- Exact agreement of `Metric.whitneyExt` with `φ₀` on `S`. -/
theorem whitneyExt_eq_on {S : Set M} {φ₀ : S → ℝ} {K : ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (u : S) :
    whitneyExt S φ₀ K u.1 = φ₀ u := by
  have : Nonempty S := ⟨u⟩
  have hge : ∀ w : S, φ₀ u ≤ φ₀ w + K * dist u.1 w.1 := fun w ↦ by
    have h1 : φ₀ u - φ₀ w ≤ K * dist u.1 w.1 := (le_abs_self _).trans (hlip u w)
    linarith
  rw [whitneyExt_def]
  exact le_antisymm (by simpa using ciInf_le ⟨φ₀ u, Set.forall_mem_range.mpr hge⟩ u) (le_ciInf hge)

/-- Exact agreement of `Metric.mcShaneWhitneyExt` with `φ₀` on `S`. -/
theorem mcShaneWhitneyExt_eq_on {S : Set M} {φ₀ : S → ℝ} {K : ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (α : ℝ) (u : S) :
    mcShaneWhitneyExt S φ₀ K α u.1 = φ₀ u := by
  rw [mcShaneWhitneyExt_def, mcShaneExt_eq_on hlip u, whitneyExt_eq_on hlip u]
  ring

/-- At `α = 0`, `Metric.mcShaneWhitneyExt` reduces to `Metric.mcShaneExt`. -/
@[simp]
theorem mcShaneWhitneyExt_zero (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) :
    mcShaneWhitneyExt S φ₀ K 0 x = mcShaneExt S φ₀ K x := by
  rw [mcShaneWhitneyExt_def]
  ring

/-- At `α = 1`, `Metric.mcShaneWhitneyExt` reduces to `Metric.whitneyExt`. -/
@[simp]
theorem mcShaneWhitneyExt_one (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) :
    mcShaneWhitneyExt S φ₀ K 1 x = whitneyExt S φ₀ K x := by
  rw [mcShaneWhitneyExt_def]
  ring

private theorem mcShaneExt_sub_le {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x y : M) :
    mcShaneExt S φ₀ K x - mcShaneExt S φ₀ K y ≤ K * dist x y := by
  have : Nonempty S := hS.to_subtype
  rw [sub_le_iff_le_add, mcShaneExt_def]
  refine ciSup_le fun u ↦ ?_
  have htri := mul_le_mul_of_nonneg_left (dist_triangle_left y u.1 x) hK
  have hle : φ₀ u - K * dist y u.1 ≤ mcShaneExt S φ₀ K y := by
    rw [mcShaneExt_def]
    exact le_ciSup (bddAbove_mcShaneExt_range hK hlip hS y) u
  linarith

/-- $K$-Lipschitz difference bound for `Metric.mcShaneExt`. -/
theorem mcShaneExt_abs_sub_le {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x y : M) :
    |mcShaneExt S φ₀ K x - mcShaneExt S φ₀ K y| ≤ K * dist x y :=
  abs_le.mpr ⟨by have := mcShaneExt_sub_le hK hlip hS y x; rw [dist_comm] at this; linarith,
    mcShaneExt_sub_le hK hlip hS x y⟩

private theorem whitneyExt_sub_le {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x y : M) :
    whitneyExt S φ₀ K x - whitneyExt S φ₀ K y ≤ K * dist x y := by
  have : Nonempty S := hS.to_subtype
  have h : whitneyExt S φ₀ K x - K * dist x y ≤ whitneyExt S φ₀ K y := by
    rw [whitneyExt_def]
    refine le_ciInf fun u ↦ ?_
    have htri := mul_le_mul_of_nonneg_left (dist_triangle x y u.1) hK
    have hle := ciInf_le (bddBelow_whitneyExt_range hK hlip hS x) u
    linarith
  linarith

/-- $K$-Lipschitz difference bound for `Metric.whitneyExt`. -/
theorem whitneyExt_abs_sub_le {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x y : M) :
    |whitneyExt S φ₀ K x - whitneyExt S φ₀ K y| ≤ K * dist x y :=
  abs_le.mpr ⟨by have := whitneyExt_sub_le hK hlip hS y x; rw [dist_comm] at this; linarith,
    whitneyExt_sub_le hK hlip hS x y⟩

/-- $K$-Lipschitz difference bound for `Metric.mcShaneWhitneyExt` whenever `0 ≤ α ≤ 1`. -/
theorem mcShaneWhitneyExt_abs_sub_le {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : M) :
    |mcShaneWhitneyExt S φ₀ K α x - mcShaneWhitneyExt S φ₀ K α y| ≤ K * dist x y := by
  have heq : mcShaneWhitneyExt S φ₀ K α x - mcShaneWhitneyExt S φ₀ K α y =
      (1 - α) * (mcShaneExt S φ₀ K x - mcShaneExt S φ₀ K y) +
        α * (whitneyExt S φ₀ K x - whitneyExt S φ₀ K y) := by
    simp only [mcShaneWhitneyExt_def]
    ring
  rw [heq]
  calc |(1 - α) * (mcShaneExt S φ₀ K x - mcShaneExt S φ₀ K y) +
        α * (whitneyExt S φ₀ K x - whitneyExt S φ₀ K y)|
    _ ≤ |(1 - α) * (mcShaneExt S φ₀ K x - mcShaneExt S φ₀ K y)| +
          |α * (whitneyExt S φ₀ K x - whitneyExt S φ₀ K y)| := abs_add_le _ _
    _ = (1 - α) * |mcShaneExt S φ₀ K x - mcShaneExt S φ₀ K y| +
          α * |whitneyExt S φ₀ K x - whitneyExt S φ₀ K y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
    _ ≤ (1 - α) * (K * dist x y) + α * (K * dist x y) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (mcShaneExt_abs_sub_le hK hlip hS x y) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left (whitneyExt_abs_sub_le hK hlip hS x y) hα0)
    _ = K * dist x y := by ring

/-- `LipschitzWith` statement for `Metric.mcShaneExt`. -/
theorem lipschitzWith_mcShaneExt {S : Set M} {φ₀ : S → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K φ₀) (hS : S.Nonempty) :
    LipschitzWith K (mcShaneExt S φ₀ K) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  exact mcShaneExt_abs_sub_le K.coe_nonneg
    (fun u w ↦ by simpa [Real.dist_eq, Subtype.dist_eq] using hlip.dist_le_mul u w) hS x y

/-- `LipschitzWith` statement for `Metric.whitneyExt`. -/
theorem lipschitzWith_whitneyExt {S : Set M} {φ₀ : S → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K φ₀) (hS : S.Nonempty) :
    LipschitzWith K (whitneyExt S φ₀ K) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  exact whitneyExt_abs_sub_le K.coe_nonneg
    (fun u w ↦ by simpa [Real.dist_eq, Subtype.dist_eq] using hlip.dist_le_mul u w) hS x y

/-- `LipschitzWith` statement for `Metric.mcShaneWhitneyExt` when `0 ≤ α ≤ 1`. -/
theorem lipschitzWith_mcShaneWhitneyExt {S : Set M} {φ₀ : S → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K φ₀) (hS : S.Nonempty) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    LipschitzWith K (mcShaneWhitneyExt S φ₀ K α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  exact mcShaneWhitneyExt_abs_sub_le K.coe_nonneg
    (fun u w ↦ by simpa [Real.dist_eq, Subtype.dist_eq] using hlip.dist_le_mul u w) hS hα0 hα1 x y

/-- Lower extremal property: any $K$-Lipschitz extension $F$ of $\varphi_0$ satisfies
$F^M(x) \le F(x)$ for all $x \in M$. -/
theorem mcShaneExt_le_of_lipschitz_of_eqOn {S : Set M} {φ₀ : S → ℝ} {K : ℝ} {F : M → ℝ}
    (hF_eq : ∀ u : S, F u.1 = φ₀ u) (hF_lip : ∀ x y : M, |F x - F y| ≤ K * dist x y)
    (hS : S.Nonempty) (x : M) : mcShaneExt S φ₀ K x ≤ F x := by
  have : Nonempty S := hS.to_subtype
  rw [mcShaneExt_def]
  refine ciSup_le fun u ↦ ?_
  have h1 : φ₀ u - F x ≤ K * dist x u.1 := by
    rw [← hF_eq u, dist_comm]
    exact (le_abs_self _).trans (hF_lip u.1 x)
  linarith

/-- Upper extremal property: any $K$-Lipschitz extension $F$ of $\varphi_0$ satisfies
$F(x) \le F^W(x)$ for all $x \in M$. -/
theorem le_whitneyExt_of_lipschitz_of_eqOn {S : Set M} {φ₀ : S → ℝ} {K : ℝ} {F : M → ℝ}
    (hF_eq : ∀ u : S, F u.1 = φ₀ u) (hF_lip : ∀ x y : M, |F x - F y| ≤ K * dist x y)
    (hS : S.Nonempty) (x : M) : F x ≤ whitneyExt S φ₀ K x := by
  have : Nonempty S := hS.to_subtype
  rw [whitneyExt_def]
  refine le_ciInf fun u ↦ ?_
  have h1 : F x - φ₀ u ≤ K * dist x u.1 := by
    rw [← hF_eq u]
    exact (le_abs_self _).trans (hF_lip x u.1)
  linarith

/-- Extremal sandwich theorem: every $K$-Lipschitz extension $F$ of $\varphi_0$ satisfies
$F^M(x) \le F(x) \le F^W(x)$ for all $x \in M$. -/
theorem mcShaneWhitneyExt_sandwich {S : Set M} {φ₀ : S → ℝ} {K : ℝ} {F : M → ℝ}
    (hF_eq : ∀ u : S, F u.1 = φ₀ u) (hF_lip : ∀ x y : M, |F x - F y| ≤ K * dist x y)
    (hS : S.Nonempty) (x : M) :
    mcShaneExt S φ₀ K x ≤ F x ∧ F x ≤ whitneyExt S φ₀ K x :=
  ⟨mcShaneExt_le_of_lipschitz_of_eqOn hF_eq hF_lip hS x,
   le_whitneyExt_of_lipschitz_of_eqOn hF_eq hF_lip hS x⟩

end McShaneWhitney

end Metric
