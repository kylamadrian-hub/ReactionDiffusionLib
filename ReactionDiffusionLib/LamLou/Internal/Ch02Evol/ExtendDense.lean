/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Extension of a bounded linear map from a submodule of `C(S)` to its closure (internal)

For a compact space `S`, a submodule `E ⊆ C(S, ℝ)` and a linear map `f : E → C(S, ℝ)` with
`‖f x‖ ≤ C ‖x‖`, `absExt E f` is the continuous extension of `f` to the closure `absSpace E`.
It inherits the bound (`norm_absExt_le`), a lower bound property giving positivity
(`absExt_nonneg`), and invariance of the closure (`absExt_mem`).

Used for the evolution operator (`EvolOp.lean`), with `S = Ω̄`.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open Set Filter Topology

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] (E : Submodule ℝ C(S, ℝ))

/-- The closure of `E`. -/
def absSpace : Submodule ℝ C(S, ℝ) := E.topologicalClosure

/-- The inclusion `E → closure E`. -/
def absIncl : E →ₗ[ℝ] absSpace E := Submodule.inclusion (Submodule.le_topologicalClosure _)

@[simp] theorem coe_absIncl (x : E) : ((absIncl E x : absSpace E) : C(S, ℝ)) = x := rfl

instance : IsBoundedSMul ℝ (absSpace E) :=
  IsBoundedSMul.of_norm_smul_le fun r x => NormedSpace.norm_smul_le r x

theorem exists_dist_absIncl_lt (y : absSpace E) {r : ℝ} (hr : 0 < r) :
    ∃ x : E, dist y (absIncl E x) < r := by
  have h : (y : C(S, ℝ)) ∈ closure (E : Set C(S, ℝ)) := y.2
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.1 h r hr
  exact ⟨⟨f, hf⟩, hd⟩

theorem denseRange_absIncl : DenseRange (absIncl E) :=
  Metric.denseRange_iff.2 fun y _ hr => exists_dist_absIncl_lt E y hr

/-- The continuous extension of `f` to the closure of `E`. -/
def absExt (f : E →ₗ[ℝ] C(S, ℝ)) : absSpace E →L[ℝ] C(S, ℝ) := f.extendOfNorm (absIncl E)

variable {E}

theorem absExt_coe {f : E →ₗ[ℝ] C(S, ℝ)} {C : ℝ} (hC : ∀ x : E, ‖f x‖ ≤ C * ‖x‖) (x : E) :
    absExt E f (absIncl E x) = f x :=
  LinearMap.extendOfNorm_eq (denseRange_absIncl E) ⟨C, hC⟩ x

theorem norm_absExt_le {f : E →ₗ[ℝ] C(S, ℝ)} {C : ℝ} (hC : ∀ x : E, ‖f x‖ ≤ C * ‖x‖)
    (y : absSpace E) : ‖absExt E f y‖ ≤ C * ‖y‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_absIncl E) C hC y

/-- **Positivity of the extension.** If `x ≥ −ε` implies `f x ≥ −C ε`, then `y ≥ 0` in the
closure implies `absExt y ≥ 0`. -/
theorem absExt_nonneg {f : E →ₗ[ℝ] C(S, ℝ)} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : E, ‖f x‖ ≤ C * ‖x‖)
    (hlow : ∀ (x : E) (ε : ℝ), 0 ≤ ε → (∀ z, -ε ≤ (x : C(S, ℝ)) z) → ∀ z, -(C * ε) ≤ f x z)
    (y : absSpace E) (hy : ∀ z, 0 ≤ (y : C(S, ℝ)) z) (z : S) : 0 ≤ absExt E f y z := by
  by_contra hneg
  push Not at hneg
  set m := -absExt E f y z with hm
  have hm0 : 0 < m := by linarith
  set r := m / (2 * (C + 1)) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨x, hx⟩ := exists_dist_absIncl_lt E y hr0
  have hxz : ∀ w, -r ≤ (x : C(S, ℝ)) w := by
    intro w
    have h1 : ‖((y : C(S, ℝ)) - x) w‖ ≤ dist y (absIncl E x) := by
      refine (((y : C(S, ℝ)) - x).norm_coe_le_norm w).trans (le_of_eq ?_)
      rw [← dist_eq_norm, Subtype.dist_eq, coe_absIncl]
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at h1
    have h3 := (abs_le.mp h1).2
    have h4 := hy w
    linarith
  rw [dist_eq_norm] at hx
  have h2 := hlow x r hr0.le hxz z
  rw [← absExt_coe hC] at h2
  have h3 : ‖absExt E f (y - absIncl E x)‖ ≤ C * ‖y - absIncl E x‖ := norm_absExt_le hC _
  have h4 : |absExt E f y z - absExt E f (absIncl E x) z| ≤ C * ‖y - absIncl E x‖ := by
    rw [← ContinuousMap.sub_apply, ← map_sub, ← Real.norm_eq_abs]
    exact ((absExt E f (y - absIncl E x)).norm_coe_le_norm z).trans h3
  have h5 : C * ‖y - absIncl E x‖ ≤ C * r := mul_le_mul_of_nonneg_left hx.le hC0
  have h6 : C * r + C * r < m := by
    have : C * r + C * r = m * (C / (C + 1)) := by rw [hr]; field_simp; ring
    rw [this]
    have : C / (C + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  linarith [neg_abs_le (absExt E f y z - absExt E f (absIncl E x) z)]

/-- If `f` maps `E` into the closure, so does the extension. -/
theorem absExt_mem {f : E →ₗ[ℝ] C(S, ℝ)} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : E, ‖f x‖ ≤ C * ‖x‖) (hmaps : ∀ x : E, f x ∈ absSpace E) (y : absSpace E) :
    absExt E f y ∈ absSpace E := by
  have hcl : (absExt E f y) ∈ closure (absSpace E : Set C(S, ℝ)) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨x, hx⟩ := exists_dist_absIncl_lt E y (r := ε / (C + 1)) (by positivity)
    refine ⟨f x, hmaps x, ?_⟩
    rw [dist_eq_norm, ← absExt_coe hC, ← map_sub]
    rw [dist_eq_norm] at hx
    calc ‖absExt E f (y - absIncl E x)‖ ≤ C * ‖y - absIncl E x‖ := norm_absExt_le hC _
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hx.le hC0
      _ < ε := by
        rw [mul_div_assoc']
        exact (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  have hclosed : IsClosed (absSpace E : Set C(S, ℝ)) := Submodule.isClosed_topologicalClosure _
  exact hclosed.closure_subset hcl

/-- **Compactness of the extension.** If `f` maps the unit ball of `E` into a compact set `K`,
then the extension maps the ball of radius `1/2` of the closure into `K`, so it is a compact
operator. -/
theorem isCompactOperator_absExt {f : E →ₗ[ℝ] C(S, ℝ)} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : E, ‖f x‖ ≤ C * ‖x‖) {K : Set C(S, ℝ)} (hK : IsCompact K)
    (hball : ∀ x : E, ‖x‖ ≤ 1 → f x ∈ K) : IsCompactOperator (absExt E f) := by
  have hKc : IsClosed K := hK.isClosed
  refine ⟨K, hK, Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  refine hKc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set r := min (1 / 2) (ε / (C + 1)) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  obtain ⟨x, hx⟩ := exists_dist_absIncl_lt E y hr0
  rw [dist_eq_norm] at hx
  have hxn : ‖x‖ ≤ 1 := by
    have h1 : ‖absIncl E x‖ ≤ ‖y‖ + ‖y - absIncl E x‖ := by
      have := norm_sub_le y (y - absIncl E x)
      simpa using this
    have h2 : ‖absIncl E x‖ = ‖x‖ := rfl
    have hr1 : r ≤ 1 / 2 := min_le_left _ _
    calc ‖x‖ = ‖absIncl E x‖ := h2.symm
      _ ≤ ‖y‖ + ‖y - absIncl E x‖ := h1
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hy.le (hx.le.trans hr1)
      _ = 1 := by norm_num
  refine ⟨f x, hball x hxn, ?_⟩
  rw [dist_eq_norm, ← absExt_coe hC, ← map_sub]
  calc ‖absExt E f (y - absIncl E x)‖ ≤ C * ‖y - absIncl E x‖ := norm_absExt_le hC _
    _ ≤ C * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_left (hx.le.trans (min_le_right _ _)) hC0
    _ < ε := by
        rw [mul_div_assoc']
        exact (div_lt_iff₀ (by linarith)).2 (by nlinarith)

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol
