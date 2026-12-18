/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# Half-space geometry and `W^{2,2}` odd reflection

This file provides the upper half-space `halfSpace n = {x | 0 < x 0}` in `ℝ^{n + 1}`, its
coordinate reflection `halfSpaceReflection n`, uniform lower Lebesgue density of half-balls,
boundary limits of Hölder functions, and `W^{2,2}` odd reflection across `{x 0 = 0}` for
compactly supported `C²` functions vanishing on the hyperplane.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace Laplacian
open scoped NNReal ENNReal ContDiff Gradient InnerProductSpace

namespace TauCeti.PDE

/-! ### Part A: Half-space geometry, coordinate splitting, measure density, and boundary limits -/

/-- The upper half-space `{x | 0 < x 0}` in `ℝ^{n + 1}`. -/
def halfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | 0 < x 0}

@[simp]
theorem mem_halfSpace {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ halfSpace n ↔ 0 < x 0 := Iff.rfl

theorem isOpen_halfSpace (n : ℕ) : IsOpen (halfSpace n) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous

theorem closure_halfSpace (n : ℕ) :
    closure (halfSpace n) = {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : 0 < x 0) => hx.le)
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
  · intro x (hx : 0 ≤ x 0)
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨x + (ε / 2) • EuclideanSpace.single (0 : Fin (n + 1)) 1, ?_, ?_⟩
    · rw [mem_halfSpace]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
        Pi.single_eq_same, mul_one]
      linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      simp only [PiLp.norm_single, norm_one, mul_one]
      linarith

theorem frontier_halfSpace (n : ℕ) :
    frontier (halfSpace n) = {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 = 0} := by
  rw [frontier, closure_halfSpace, (isOpen_halfSpace n).interior_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_halfSpace, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩

theorem convex_halfSpace (n : ℕ) : Convex ℝ (halfSpace n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfSpace] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using hy
  · nlinarith

/-- Linear isometry splitting off the `0`-th coordinate of `ℝ^{n + 1}`. -/
private def halfSpaceSplitEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin n => x i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp (WithLp.ofLp p).2))
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    obtain ⟨⟨t, y⟩⟩ := p
    apply WithLp.ofLp_injective
    ext <;> simp
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    ext <;> simp
  norm_map' x := by
    have h1 : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin n => x i.succ)‖ ^ 2 =
        ‖x 0‖ ^ 2 + ‖WithLp.toLp 2 (fun i : Fin n => x i.succ)‖ ^ 2 := by
      simp [WithLp.prod_norm_sq_eq_of_L2]
    have h2 : ‖WithLp.toLp 2 (fun i : Fin n => x i.succ)‖ ^ 2 = ∑ i : Fin n, ‖x i.succ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have h3 : ‖x‖ ^ 2 = ∑ i : Fin (n + 1), ‖x i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hsq : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin n => x i.succ)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [h1, h2, h3, Fin.sum_univ_succ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem halfSpaceSplitEquiv_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    halfSpaceSplitEquiv n x = WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin n => x i.succ) := rfl

private theorem halfSpaceSplitEquiv_symm_apply {n : ℕ}
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (halfSpaceSplitEquiv n).symm p =
      WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp (WithLp.ofLp p).2)) := rfl

private theorem halfSpaceSplitEquiv_preimage_normalHalfSpace (n : ℕ) :
    halfSpaceSplitEquiv n ⁻¹'
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 : Set _) = halfSpace n := by
  ext x
  simp [mem_preimage, SetLike.mem_coe, mem_normalHalfSpace, halfSpaceSplitEquiv_apply,
    mem_halfSpace]

/-- The reflection across `{x 0 = 0}` in `ℝ^{n + 1}`. -/
def halfSpaceReflection (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (halfSpaceSplitEquiv n).trans
    ((normalLinearReflection (EuclideanSpace ℝ (Fin n))).trans (halfSpaceSplitEquiv n).symm)

theorem halfSpaceReflection_apply_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    halfSpaceReflection n x 0 = -(x 0) := by
  simp [halfSpaceReflection, halfSpaceSplitEquiv_apply, normalLinearReflection_apply,
    halfSpaceSplitEquiv_symm_apply]

theorem halfSpaceReflection_apply_succ {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin n) : halfSpaceReflection n x i.succ = x i.succ := by
  simp [halfSpaceReflection, halfSpaceSplitEquiv_apply, normalLinearReflection_apply,
    halfSpaceSplitEquiv_symm_apply]

theorem halfSpaceReflection_self {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    halfSpaceReflection n (halfSpaceReflection n x) = x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [halfSpaceReflection_apply_zero]
  · simp [halfSpaceReflection_apply_succ]

theorem halfSpaceReflection_single_zero (n : ℕ) :
    halfSpaceReflection n (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [halfSpaceReflection_apply_zero]
  · simp [halfSpaceReflection_apply_succ]

theorem halfSpaceReflection_single_succ {n : ℕ} (j : Fin n) :
    halfSpaceReflection n (EuclideanSpace.single j.succ 1) = EuclideanSpace.single j.succ 1 := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [halfSpaceReflection_apply_zero]
  · simp [halfSpaceReflection_apply_succ]

theorem halfSpaceReflection_inner_left {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪halfSpaceReflection n x, y⟫_ℝ = ⟪x, halfSpaceReflection n y⟫_ℝ := by
  rw [← (halfSpaceReflection n).inner_map_map, halfSpaceReflection_self]

theorem halfSpaceReflection_eq_self_of_mem_frontier {n : ℕ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ frontier (halfSpace n)) :
    halfSpaceReflection n z = z := by
  rw [frontier_halfSpace] at hz
  have hz0 : z 0 = 0 := hz
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [halfSpaceReflection_apply_zero, hz0, neg_zero]
  · exact halfSpaceReflection_apply_succ z j

/-- Uniform measure density `1/2` of the upper half-space in every closed ball centered in it. -/
theorem volume_closedBall_inter_halfSpace_ge {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ halfSpace n) {r : ℝ} :
    ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (closedBall x r) ≤
      volume (closedBall x r ∩ halfSpace n) := by
  rw [mem_halfSpace] at hx
  set B := closedBall x r
  set B₁ := B ∩ {y : EuclideanSpace ℝ (Fin (n + 1)) | x 0 ≤ y 0}
  set B₂ := B ∩ {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 ≤ x 0}
  have hcov : B ⊆ B₁ ∪ B₂ := by
    intro y hy
    rcases le_total (x 0) (y 0) with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  have hB₁sub : B₁ ⊆ B ∩ halfSpace n := fun y ⟨hyB, hy0⟩ =>
    ⟨hyB, mem_halfSpace.mpr (lt_of_lt_of_le hx hy0)⟩
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin (n + 1)) => (2 : ℝ) • x - y)
      volume volume :=
    Measure.measurePreserving_sub_left volume ((2 : ℝ) • x)
  have hB₂sub : B₂ ⊆ (fun y => (2 : ℝ) • x - y) ⁻¹' B₁ := by
    intro y ⟨hyB, hy0⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hyB ⊢
      have hsub : (2 : ℝ) • x - y - x = -(y - x) := by module
      rw [hsub, norm_neg]
      exact hyB
    · change x 0 ≤ ((2 : ℝ) • x - y) 0
      change y 0 ≤ x 0 at hy0
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  have hB₂le : volume B₂ ≤ volume B₁ := by
    calc volume B₂ ≤ volume ((fun y => (2 : ℝ) • x - y) ⁻¹' B₁) := measure_mono hB₂sub
      _ = volume B₁ := by
          have hB₁m : MeasurableSet B₁ :=
            measurableSet_closedBall.inter
              (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
                |>.measurableSet)
          exact hmp.measure_preimage hB₁m.nullMeasurableSet
  have hsum : volume B ≤ 2 * volume (B ∩ halfSpace n) := by
    calc volume B ≤ volume (B₁ ∪ B₂) := measure_mono hcov
      _ ≤ volume B₁ + volume B₂ := measure_union_le B₁ B₂
      _ ≤ volume B₁ + volume B₁ := by gcongr
      _ = 2 * volume B₁ := by rw [two_mul]
      _ ≤ 2 * volume (B ∩ halfSpace n) := by gcongr
  calc ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume B
      ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * (2 * volume (B ∩ halfSpace n)) := by gcongr
    _ = volume (B ∩ halfSpace n) := by
        rw [← mul_assoc]
        have h2 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * 2 = 1 := by
          rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, ENNReal.inv_mul_cancel
            (by norm_num) (by norm_num)]
        rw [h2, one_mul]

/-- Every `α`-Hölder function on the half-space has a limit at each boundary point, satisfying the
same Hölder bound from that boundary point. -/
theorem exists_limit_halfSpace_of_holderOnWith {n : ℕ} {α K : ℝ≥0} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : HolderOnWith K α f (halfSpace n))
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ closure (halfSpace n)) :
    ∃ c : ℝ, ∀ y ∈ halfSpace n, |f y - c| ≤ K * dist y z ^ (α : ℝ) := by
  rw [closure_halfSpace] at hz
  have hz0 : 0 ≤ z 0 := hz
  let seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k => z + ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single 0 1
  have hseq_mem : ∀ k, seq k ∈ halfSpace n := fun k => by
    rw [mem_halfSpace]
    simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
      Pi.single_eq_same, mul_one]
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 z) := by
    have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single (0 : Fin (n + 1))
        (1 : ℝ)) atTop (𝓝 0) := by
      simpa using h0.smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    simpa [seq] using tendsto_const_nhds.add h1
  have hcauchy : CauchySeq (fun k => f (seq k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
    · refine ⟨0, fun m _ k _ => ?_⟩
      have hd := hf.dist_le (hseq_mem m) (hseq_mem k)
      rw [← hK0, zero_mul] at hd
      exact hd.trans_lt hε
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_tendsto
        (((ε / (2 * K)) ^ (α : ℝ)⁻¹) / 2) (by positivity)
      refine ⟨N, fun m hm k hk => ?_⟩
      have hdm : dist (seq m) z < ((ε / (2 * K)) ^ (α : ℝ)⁻¹) / 2 := hN m hm
      have hdk : dist (seq k) z < ((ε / (2 * K)) ^ (α : ℝ)⁻¹) / 2 := hN k hk
      have hmk : dist (seq m) (seq k) ≤ (ε / (2 * K)) ^ (α : ℝ)⁻¹ := by
        have := dist_triangle_right (seq m) (seq k) z
        linarith
      calc dist (f (seq m)) (f (seq k))
          ≤ K * dist (seq m) (seq k) ^ (α : ℝ) := hf.dist_le (hseq_mem m) (hseq_mem k)
        _ ≤ K * ((ε / (2 * K)) ^ (α : ℝ)⁻¹) ^ (α : ℝ) := by gcongr
        _ = K * (ε / (2 * K)) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hα).ne',
              Real.rpow_one]
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, fun y hy => ?_⟩
  have hlim_lhs : Tendsto (fun k => dist (f y) (f (seq k))) atTop (𝓝 (dist (f y) c)) :=
    tendsto_const_nhds.dist hc
  have hlim_rhs : Tendsto (fun k => (K : ℝ) * dist y (seq k) ^ (α : ℝ)) atTop
      (𝓝 ((K : ℝ) * dist y z ^ (α : ℝ))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.dist hseq_tendsto).rpow_const (Or.inr (NNReal.coe_nonneg α)))
  have hle : dist (f y) c ≤ K * dist y z ^ (α : ℝ) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun k => hf.dist_le hy (hseq_mem k))
  simpa [Real.dist_eq] using hle

/-- Boundary limit at the origin for an `α`-Hölder function on a half-ball `H ∩ B_R`. -/
theorem exists_limit_zero_halfBall_of_holderOnWith {n : ℕ} {α K : ℝ≥0} {R : ℝ}
    (hα : 0 < α) (hR : 0 < R) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : HolderOnWith K α f (halfSpace n ∩ ball 0 R)) :
    ∃ c : ℝ, Tendsto (fun k : ℕ => f ((R / ((k : ℝ) + 2)) • EuclideanSpace.single 0 1)) atTop
        (𝓝 c) ∧
      ∀ y ∈ halfSpace n ∩ ball 0 R, |f y - c| ≤ K * ‖y‖ ^ (α : ℝ) := by
  let seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun k => (R / ((k : ℝ) + 2)) • EuclideanSpace.single 0 1
  have hseq_mem : ∀ k, seq k ∈ halfSpace n ∩ ball 0 R := fun k => by
    refine ⟨?_, ?_⟩
    · rw [mem_halfSpace]
      simp only [seq, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_eq_same, mul_one]
      positivity
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      simp only [PiLp.norm_single, norm_one, mul_one]
      rw [div_lt_iff₀ (by positivity)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => R / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ => R * ((k : ℝ) + 2)⁻¹) atTop (𝓝 (R * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa only [div_eq_mul_inv, mul_zero] using hmul
    simpa [seq] using h0.smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
  have hcauchy : CauchySeq (fun k => f (seq k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
    · refine ⟨0, fun m _ k _ => ?_⟩
      have hd := hf.dist_le (hseq_mem m) (hseq_mem k)
      rw [← hK0, zero_mul] at hd
      exact hd.trans_lt hε
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_tendsto
        (((ε / (2 * K)) ^ (α : ℝ)⁻¹) / 2) (by positivity)
      refine ⟨N, fun m hm k hk => ?_⟩
      have hdm : dist (seq m) 0 < ((ε / (2 * K)) ^ (α : ℝ)⁻¹) / 2 := hN m hm
      have hdk : dist (seq k) 0 < ((ε / (2 * K)) ^ (α : ℝ)⁻¹) / 2 := hN k hk
      have hmk : dist (seq m) (seq k) ≤ (ε / (2 * K)) ^ (α : ℝ)⁻¹ := by
        have := dist_triangle_right (seq m) (seq k) 0
        linarith
      calc dist (f (seq m)) (f (seq k))
          ≤ K * dist (seq m) (seq k) ^ (α : ℝ) := hf.dist_le (hseq_mem m) (hseq_mem k)
        _ ≤ K * ((ε / (2 * K)) ^ (α : ℝ)⁻¹) ^ (α : ℝ) := by gcongr
        _ = K * (ε / (2 * K)) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (NNReal.coe_pos.mpr hα).ne',
              Real.rpow_one]
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, hc, fun y hy => ?_⟩
  have hlim_lhs : Tendsto (fun k => dist (f y) (f (seq k))) atTop (𝓝 (dist (f y) c)) :=
    tendsto_const_nhds.dist hc
  have hlim_rhs : Tendsto (fun k => (K : ℝ) * dist y (seq k) ^ (α : ℝ)) atTop
      (𝓝 ((K : ℝ) * dist y 0 ^ (α : ℝ))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.dist hseq_tendsto).rpow_const (Or.inr (NNReal.coe_nonneg α)))
  have hle : dist (f y) c ≤ K * dist y 0 ^ (α : ℝ) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun k => hf.dist_le hy (hseq_mem k))
  simpa [Real.dist_eq, dist_zero_right] using hle

/-! ### Part B: `W^{2,2}` odd reflection on `ℝ^{n + 1}` -/

/-- Pull back a whole-space `W^{2,2}` function along a linear isometry equivalence. -/
private theorem exists_wkp_two_comp_linearIsometryEquiv
    {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') (u : Wkp (volume : Measure E') ⊤ 2 2) :
    ∃ v : Wkp (volume : Measure E) ⊤ 2 2,
      (Wkp.value 2 v : E → ℝ) =ᵐ[volume] (fun x => Wkp.value 2 u (e x)) ∧
      (Wkp.iteratedGradient 1 v : E → E →L[ℝ] E) =ᵐ[volume]
        fun x => (e.symm : E' →L[ℝ] E).comp
          ((Wkp.iteratedGradient 1 u (e x)).comp (e : E →L[ℝ] E')) := by
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have htop : ((⊤ : Opens E) : Set E) = e ⁻¹' ((⊤ : Opens E') : Set E') := by simp
  have he_lip : LocallyLipschitzOn ((⊤ : Opens E) : Set E) e :=
    (e : E →L[ℝ] E').lipschitzWith.locallyLipschitz.locallyLipschitzOn
  have he_fderiv : ∀ x, fderiv ℝ (e : E → E') x = (e : E →L[ℝ] E') := fun x =>
    (e : E →L[ℝ] E').hasFDerivAt.fderiv
  have he_bound : ∀ x ∈ ((⊤ : Opens E) : Set E), ‖fderiv ℝ (e : E → E') x‖ ≤ 1 := fun x _ => by
    rw [he_fderiv x]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  let v₁ : W1p (volume : Measure E) ⊤ 2 :=
    W1p.compMeasurePreservingL he_mp htop he_lip he_bound (Wkp.lowerOrder 1 u)
  have hv₁_val : (W1p.value v₁ : E → ℝ) =ᵐ[volume] fun x => Wkp.value 2 u (e x) := by
    have h := W1p.value_compMeasurePreservingL_ae he_mp htop he_lip he_bound (Wkp.lowerOrder 1 u)
    simpa only [Opens.coe_top, Measure.restrict_univ, Wkp.value_lowerOrder_one] using h
  have hv₁_grad : (W1p.gradient v₁ : E → E) =ᵐ[volume]
      fun x => e.symm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (e x)) := by
    have h := W1p.gradient_compMeasurePreservingL_ae he_mp htop he_lip he_bound (Wkp.lowerOrder 1 u)
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    rw [hx, he_fderiv x, Wkp.iteratedGradient_zero]
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪W1p.gradient (Wkp.lowerOrder 1 u) (e x), e y⟫_ℝ =
      ⟪e.symm (W1p.gradient (Wkp.lowerOrder 1 u) (e x)), y⟫_ℝ
    rw [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  let conjCLM : (E' →L[ℝ] E') →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E E' E).flip (e : E →L[ℝ] E') ∘L
      (ContinuousLinearMap.compL ℝ E' E' E (e.symm : E' →L[ℝ] E))
  have hconj : ∀ T : E' →L[ℝ] E',
      conjCLM T = (e.symm : E' →L[ℝ] E).comp (T.comp (e : E →L[ℝ] E')) := fun T => by
    ext v
    rfl
  have hvol_top : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by simp
  have hD_memLp : MemLp (fun x => conjCLM (Wkp.iteratedGradient 1 u (e x))) 2
      (volume.restrict ((⊤ : Opens E) : Set E)) := by
    rw [hvol_top]
    have hcomp : MemLp (fun x => Wkp.iteratedGradient 1 u (e x)) 2 volume := by
      have h0 : MemLp (Wkp.iteratedGradient 1 u) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (Wkp.iteratedGradient 1 u)
      exact h0.comp_measurePreserving he_mp
    exact conjCLM.comp_memLp' hcomp
  have hweak : HasWeakFDerivOn volume ⊤ (Wkp.iteratedGradient 0 (v₁ : Wkp volume ⊤ 2 1))
      (hD_memLp.toLp _) := by
    have h0 : HasWeakFDerivOn volume ⊤
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) (Wkp.iteratedGradient 1 u) :=
      Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    have h1 := (h0.comp_continuousLinearEquiv (U := ⊤) e.toContinuousLinearEquiv he_mp
      (mapsTo_univ _ ((⊤ : Opens E) : Set E))).clm_comp (e.symm : E' →L[ℝ] E)
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · rw [Wkp.iteratedGradient_zero (v₁ : Wkp volume ⊤ 2 1)]
      have hg := hv₁_grad
      rw [Wkp.iteratedGradient_zero] at hg ⊢
      filter_upwards [ae_restrict_of_ae hg] with x hx
      simpa [Function.comp_apply] using hx.symm
    · filter_upwards [hD_memLp.coeFn_toLp] with x hx
      rw [hx, hconj]
      rfl
  let v : Wkp (volume : Measure E) ⊤ 2 2 := Wkp.mk 0 v₁ (hD_memLp.toLp _) hweak
  refine ⟨v, ?_, ?_⟩
  · have hv_eq : Wkp.value 2 v = W1p.value v₁ := by
      dsimp only [v]
      exact (Wkp.value_mk 0 v₁ (hD_memLp.toLp _) hweak).trans (Wkp.value_one v₁)
    rw [hv_eq]
    exact hv₁_val
  · dsimp only [v]
    rw [Wkp.iteratedGradient_mk 0 v₁ (hD_memLp.toLp _) hweak]
    have hcoe := hD_memLp.coeFn_toLp
    simp only [Opens.coe_top, Measure.restrict_univ] at hcoe
    filter_upwards [hcoe] with x hx
    rw [hx, hconj]

/-- Pointwise inner product of `iteratedGradientChain u 1` equals the second Fréchet derivative. -/
theorem inner_iteratedGradientChain_one_eq_fderiv_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    ⟪iteratedGradientChain u 1 x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ u) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let dualInv : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad : gradient u = dualInv ∘ fderiv ℝ u := rfl
  have hfcomp : fderiv ℝ (dualInv ∘ fderiv ℝ u) x = dualInv.comp (fderiv ℝ (fderiv ℝ u) x) :=
    (dualInv.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [iteratedGradientChain_succ, iteratedGradientChain_zero, hgrad, hfcomp,
    ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

/-- Relation between `iteratedGradientChain` of `u ∘ e` and `iteratedGradientChain` of `u` for a
linear isometry equivalence `e`. -/
private theorem iteratedGradientChain_one_comp_linearIsometryEquiv
    {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {u : E' → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u (e x)) :
    iteratedGradientChain (u ∘ e) 1 x =
      (e.symm : E' →L[ℝ] E).comp
        ((iteratedGradientChain u 1 (e x)).comp (e : E →L[ℝ] E')) := by
  ext v
  refine ext_inner_right ℝ fun w => ?_
  have hcomp : ContDiffAt ℝ 2 (u ∘ e) x := hu.comp x (e : E →L[ℝ] E').contDiff.contDiffAt
  rw [inner_iteratedGradientChain_one_eq_fderiv_fderiv hcomp v w,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fderiv ℝ (u ∘ e)) x v w =
    ⟪e.symm (iteratedGradientChain u 1 (e x) (e v)), w⟫_ℝ
  rw [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    inner_iteratedGradientChain_one_eq_fderiv_fderiv hu (e v) (e w)]
  have h2 := fderiv_fderiv_comp_apply (φ := (e : E → E')) hu
    (e : E →L[ℝ] E').contDiff.contDiffAt v w
  have hf1 : fderiv ℝ (e : E → E') x = (e : E →L[ℝ] E') :=
    (e : E →L[ℝ] E').hasFDerivAt.fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (e : E → E')) x = 0 := by
    have hconst : fderiv ℝ (e : E → E') = fun _ => (e : E →L[ℝ] E') :=
      funext fun _ => (e : E →L[ℝ] E').hasFDerivAt.fderiv
    rw [hconst, fderiv_const_apply]
  rw [h2, hf1, hf2]
  simp

/-- The difference norm of `iteratedGradientChain w 1` equals the difference norm of
`iteratedFDeriv ℝ 2 w` on any set where `w` is `C²`. -/
theorem norm_iteratedGradientChain_one_sub_eq_iteratedFDeriv_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {w : E → ℝ} {x y : E} (hx : ContDiffAt ℝ 2 w x) (hy : ContDiffAt ℝ 2 w y) :
    ‖iteratedGradientChain w 1 x - iteratedGradientChain w 1 y‖ =
      ‖iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 w y‖ := by
  rw [← norm_fderiv_fderiv_sub w x y]
  let dualInv : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : ∀ z, ContDiffAt ℝ 2 w z →
      iteratedGradientChain w 1 z = dualInv.comp (fderiv ℝ (fderiv ℝ w) z) := fun z hz => by
    ext v
    refine ext_inner_right ℝ fun u => ?_
    rw [inner_iteratedGradientChain_one_eq_fderiv_fderiv hz v u,
      ContinuousLinearMap.comp_apply]
    exact InnerProductSpace.toDual_symm_apply.symm
  rw [heq x hx, heq y hy, ← ContinuousLinearMap.comp_sub]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [ContinuousLinearMap.comp_apply]
    change ‖(InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y) v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y).le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have h1 := (dualInv.comp
      (fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y)).le_opNorm v
    rw [ContinuousLinearMap.comp_apply] at h1
    change ‖(InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y) v)‖ ≤ _ at h1
    rwa [LinearIsometryEquiv.norm_map] at h1

/-- Odd reflection across `{x 0 = 0}` produces a whole-space `W^{2,2}` function for any compactly
supported `C²` function on the upper half-space vanishing on the boundary hyperplane. -/
theorem exists_wkp_two_odd_reflection {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u (halfSpace n))
    (hcont : ContinuousOn u (closure (halfSpace n)))
    (hbdry : ∀ x ∈ frontier (halfSpace n), u x = 0)
    {R₀ : ℝ}
    (hsupp : ∀ x ∈ closure (halfSpace n), x ∉ closedBall 0 R₀ → u x = 0)
    {B : ℝ}
    (hbound : ∀ x ∈ halfSpace n,
      |u x| ≤ B ∧ ‖fderiv ℝ u x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ B) :
    ∃ U : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ 2 2,
      (Wkp.iteratedGradient 1 U : _ → _) =ᵐ[volume.restrict (halfSpace n)]
        iteratedGradientChain u 1 ∧
      (Wkp.iteratedGradient 1 U : _ → _) =ᵐ[volume.restrict
          (halfSpaceReflection n ⁻¹' halfSpace n)]
        fun x => -((halfSpaceReflection n : _ →L[ℝ] _).comp
          ((iteratedGradientChain u 1 (halfSpaceReflection n x)).comp
            (halfSpaceReflection n : _ →L[ℝ] _))) := by
  let e := halfSpaceSplitEquiv n
  let P := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))
  let H : Opens P := normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0
  let uP : P → ℝ := u ∘ e.symm
  have he_pre : e.symm ⁻¹' halfSpace n = (H : Set P) := by
    ext p
    rw [mem_preimage, SetLike.mem_coe, mem_halfSpace]
    change 0 < (e.symm p) 0 ↔ p ∈ normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0
    rw [mem_normalHalfSpace]
    rfl
  have he_maps : MapsTo e.symm (H : Set P) (halfSpace n) := fun p hp => by rwa [← he_pre] at hp
  have he_cl : closure (H : Set P) = e.symm ⁻¹' closure (halfSpace n) := by
    rw [← he_pre]
    exact (e.symm.toHomeomorph.preimage_closure (halfSpace n)).symm
  have he_fr : frontier (H : Set P) = e.symm ⁻¹' frontier (halfSpace n) := by
    rw [← he_pre]
    exact (e.symm.toHomeomorph.preimage_frontier (halfSpace n)).symm
  have he_maps_cl : MapsTo e.symm (closure (H : Set P)) (closure (halfSpace n)) := fun p hp => by
    rwa [he_cl] at hp
  have he_symm_cd : ContDiffOn ℝ 2 (e.symm : P → _) (H : Set P) :=
    e.symm.contDiff.contDiffOn
  have huP_cd : ContDiffOn ℝ 2 uP (H : Set P) :=
    hu.comp he_symm_cd he_maps
  have huP_cont : ContinuousOn uP (closure (H : Set P)) :=
    hcont.comp e.symm.continuous.continuousOn he_maps_cl
  have huP_supp : ∀ p ∈ closure (H : Set P), p ∉ closedBall 0 R₀ → uP p = 0 := by
    intro p hp hball
    apply hsupp (e.symm p) (he_maps_cl hp)
    simpa [mem_closedBall_zero_iff] using hball
  have huP_supp_deriv : ∀ i ≤ 2, ∀ p ∈ (H : Set P), p ∉ closedBall 0 R₀ →
      iteratedFDeriv ℝ i uP p = 0 := by
    intro i _ p hp hball
    have hopen : IsOpen ((H : Set P) ∩ (closedBall (0 : P) R₀)ᶜ) :=
      H.isOpen.inter isClosed_closedBall.isOpen_compl
    have hev : uP =ᶠ[𝓝 p] (0 : P → ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hp, hball⟩) fun q hq =>
        huP_supp q (subset_closure hq.1) hq.2
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev i).eq_of_nhds]
    simp
  have huP_memLp : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i uP) 2 (volume.restrict (H : Set P)) := by
    intro i hi
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i uP) (volume.restrict (H : Set P)) :=
      (ContinuousOn.continuousOn_iteratedFDeriv huP_cd H.isOpen (by exact_mod_cast hi)
        ).aestronglyMeasurable H.isOpen.measurableSet
    have hfin : volume.restrict (H : Set P) (closedBall (0 : P) R₀) ≠ (⊤ : ℝ≥0∞) :=
      (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_closedBall_lt_top).ne
    have hdom : MemLp ((closedBall (0 : P) R₀).indicator (fun _ => B)) 2
        (volume.restrict (H : Set P)) :=
      memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet B (Or.inr hfin)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with p hp
    by_cases hpb : p ∈ closedBall (0 : P) R₀
    · rw [indicator_of_mem hpb]
      have hnorm : ‖iteratedFDeriv ℝ i uP p‖ = ‖iteratedFDeriv ℝ i u (e.symm p)‖ := by
        simpa [uP] using e.symm.norm_iteratedFDeriv_comp_right u p i
      rw [hnorm]
      have hb := hbound (e.symm p) (he_maps hp)
      interval_cases i
      · simpa [norm_iteratedFDeriv_zero] using hb.1
      · simpa [norm_iteratedFDeriv_one] using hb.2.1
      · exact hb.2.2
    · rw [indicator_of_notMem hpb, huP_supp_deriv i hi p hp hpb, norm_zero]
  obtain ⟨wP, hwP_val⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := (volume : Measure P))
    (Omega := H) (p := 2) 2 huP_cd huP_memLp
  have hwP_grad2 : (Wkp.iteratedGradient 1 wP : P → P →L[ℝ] P) =ᵐ[volume.restrict (H : Set P)]
      iteratedGradientChain uP 1 :=
    Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 wP huP_cd hwP_val
  -- Show `Wkp.firstOrder 1 wP ∈ w1p0Submodule volume H 2` via bounded half-ball restriction.
  have hwP_zero : Wkp.firstOrder 1 wP ∈ w1p0Submodule volume H 2 := by
    let V : Opens P := H ⊓ ⟨ball 0 (R₀ + 1), isOpen_ball⟩
    have hVH : V ≤ H := inf_le_left
    have hVb : Bornology.IsBounded (V : Set P) := isBounded_ball.subset Set.inter_subset_right
    have hVcl : closure (V : Set P) ⊆ closure (H : Set P) := closure_mono Set.inter_subset_left
    have hVbdry : ∀ p ∈ frontier (V : Set P), uP p = 0 := by
      intro p hp
      have hp_clH : p ∈ closure (H : Set P) := hVcl hp.1
      by_cases hpB : p ∈ ball (0 : P) (R₀ + 1)
      · have hpH : p ∉ (H : Set P) := fun hH => by
          have hpV : p ∈ (V : Set P) := ⟨hH, hpB⟩
          exact hp.2 (by rwa [V.isOpen.interior_eq])
        have hpF : p ∈ frontier (H : Set P) := ⟨hp_clH, by rwa [H.isOpen.interior_eq]⟩
        have heF : e.symm p ∈ frontier (halfSpace n) := by rwa [he_fr] at hpF
        exact hbdry (e.symm p) heF
      · apply huP_supp p hp_clH
        intro hle
        exact hpB (mem_ball.2 ((mem_closedBall.1 hle).trans_lt (by linarith)))
    let v₁ : W1p (volume : Measure P) V 2 := W1p.restrictL hVH (Wkp.firstOrder 1 wP)
    have hv₁_val : (W1p.value v₁ : P → ℝ) =ᵐ[volume.restrict (V : Set P)] uP := by
      have h1 := W1p.value_restrictL_ae hVH (Wkp.firstOrder 1 wP)
      rw [Wkp.value_firstOrder] at h1
      exact h1.trans (ae_restrict_of_ae_restrict_of_subset hVH hwP_val)
    have hv₁_mem : v₁ ∈ w1p0Submodule volume V 2 :=
      W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top hVb
        (huP_cont.mono hVcl) hVbdry hv₁_val
    let ext₁ := W1p0.extendByZeroL hVH ⟨v₁, hv₁_mem⟩
    have heq : (ext₁ : W1p volume H 2) = Wkp.firstOrder 1 wP := by
      refine W1p.ext_value (Lp.ext ?_)
      have h_ext_val : (W1p.value (ext₁ : W1p volume H 2) : P → ℝ) =ᵐ[volume.restrict (H : Set P)]
          (V : Set P).indicator (W1p.value v₁) := by
        rw [W1p0.value_extendByZeroL]
        exact coeFn_extendByZeroLpₗᵢ ℝ V.isOpen.nullMeasurableSet hVH (W1p.value v₁)
      have h_ind : (V : Set P).indicator (W1p.value v₁) =ᵐ[volume.restrict (H : Set P)]
          (V : Set P).indicator uP := by
        have hVae := (ae_restrict_iff' V.isOpen.measurableSet).1 hv₁_val
        filter_upwards [ae_restrict_of_ae hVae] with p hp
        by_cases hpV : p ∈ (V : Set P)
        · rw [indicator_of_mem hpV, indicator_of_mem hpV, hp hpV]
        · rw [indicator_of_notMem hpV, indicator_of_notMem hpV]
      filter_upwards [h_ext_val, h_ind, hwP_val, ae_restrict_mem H.isOpen.measurableSet]
        with p h1 h2 h3 hpH
      rw [h1, h2, Wkp.value_firstOrder, h3]
      by_cases hpB : p ∈ ball (0 : P) (R₀ + 1)
      · have hpV : p ∈ (V : Set P) := ⟨hpH, hpB⟩
        rw [indicator_of_mem hpV]
      · have hpV : p ∉ (V : Set P) := fun h => hpB h.2
        rw [indicator_of_notMem hpV]
        symm
        apply huP_supp p (subset_closure hpH)
        intro hle
        exact hpB (mem_ball.2 ((mem_closedBall.1 hle).trans_lt (by linarith)))
    rw [← heq]
    exact ext₁.2
  -- Apply odd reflection on `P` and pull back along `e : E ≃ₗᵢ[ℝ] P`.
  obtain ⟨UP, -, hUP_grad2⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection wP hwP_zero
  obtain ⟨U, -, hU_grad2⟩ := exists_wkp_two_comp_linearIsometryEquiv e UP
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have hUP_on_E : ∀ᵐ x ∂volume, Wkp.iteratedGradient 1 UP (e x) =
      (H : Set P).indicator (Wkp.iteratedGradient 1 wP) (e x) -
        (normalLinearReflection (EuclideanSpace ℝ (Fin n)) : P →L[ℝ] P) ∘L
          (H : Set P).indicator (Wkp.iteratedGradient 1 wP)
            (normalReflection (EuclideanSpace ℝ (Fin n)) 0 (e x)) ∘L
          (normalLinearReflection (EuclideanSpace ℝ (Fin n)) : P →L[ℝ] P) :=
    he_mp.quasiMeasurePreserving.ae hUP_grad2
  have hrefl_eq : ∀ x, normalReflection (EuclideanSpace ℝ (Fin n)) 0 (e x) =
      e (halfSpaceReflection n x) := fun x => by
    rw [normalReflection_apply]
    simp only [halfSpaceReflection, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, normalLinearReflection_apply, e,
      halfSpaceSplitEquiv_apply, mul_zero, zero_sub]
  have hgrad_e : ∀ x ∈ halfSpace n,
      (e.symm : P →L[ℝ] _).comp
        ((iteratedGradientChain uP 1 (e x)).comp (e : _ →L[ℝ] P)) =
        iteratedGradientChain u 1 x := fun x hx => by
    have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt ((isOpen_halfSpace n).mem_nhds hx)
    have hcd' : ContDiffAt ℝ 2 u (e.symm (e x)) := by simpa using hcd
    rw [iteratedGradientChain_one_comp_linearIsometryEquiv e.symm hcd']
    ext v
    simp
  have hwP_on_H : ∀ᵐ x ∂volume.restrict (halfSpace n),
      Wkp.iteratedGradient 1 wP (e x) = iteratedGradientChain uP 1 (e x) := by
    have hmpH : MeasurePreserving e (volume.restrict (halfSpace n))
        (volume.restrict (H : Set P)) := by
      have hpre := halfSpaceSplitEquiv_preimage_normalHalfSpace n
      exact hpre ▸ he_mp.restrict_preimage H.isOpen.measurableSet
    exact hmpH.quasiMeasurePreserving.ae hwP_grad2
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hU_grad2, ae_restrict_of_ae hUP_on_E, hwP_on_H,
        ae_restrict_mem (isOpen_halfSpace n).measurableSet] with x h1 h2 h3 hx
    have hexH : e x ∈ (H : Set P) := by
      rw [← halfSpaceSplitEquiv_preimage_normalHalfSpace n] at hx
      exact hx
    have hrefl_notH : normalReflection (EuclideanSpace ℝ (Fin n)) 0 (e x) ∉ (H : Set P) := by
      rw [hrefl_eq, SetLike.mem_coe, mem_normalHalfSpace]
      have h0 : (e (halfSpaceReflection n x)).fst = -(x 0) :=
        halfSpaceReflection_apply_zero x
      rw [h0]
      linarith [mem_halfSpace.mp hx]
    rw [h1, h2, indicator_of_mem hexH, indicator_of_notMem hrefl_notH,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero, h3, hgrad_e x hx]
  · have hopen_neg : IsOpen (halfSpaceReflection n ⁻¹' halfSpace n) :=
      (isOpen_halfSpace n).preimage (halfSpaceReflection n).continuous
    have hwP_on_negH : ∀ᵐ x ∂volume.restrict (halfSpaceReflection n ⁻¹' halfSpace n),
        Wkp.iteratedGradient 1 wP (e (halfSpaceReflection n x)) =
          iteratedGradientChain uP 1 (e (halfSpaceReflection n x)) := by
      have hmp : MeasurePreserving (halfSpaceReflection n)
          (volume.restrict (halfSpaceReflection n ⁻¹' halfSpace n))
          (volume.restrict (halfSpace n)) :=
        (halfSpaceReflection n).measurePreserving.restrict_preimage
          (isOpen_halfSpace n).measurableSet
      exact hmp.quasiMeasurePreserving.ae hwP_on_H
    filter_upwards [ae_restrict_of_ae hU_grad2, ae_restrict_of_ae hUP_on_E, hwP_on_negH,
        ae_restrict_mem hopen_neg.measurableSet] with x h1 h2 h3 hx
    have hx' : halfSpaceReflection n x ∈ halfSpace n := hx
    have hex_notH : e x ∉ (H : Set P) := by
      rw [SetLike.mem_coe, mem_normalHalfSpace]
      have h0 : (e x).fst = x 0 := rfl
      rw [h0]
      have hpos : 0 < -(x 0) := by
        simpa [mem_halfSpace, halfSpaceReflection_apply_zero] using hx'
      linarith
    have hrefl_H : normalReflection (EuclideanSpace ℝ (Fin n)) 0 (e x) ∈ (H : Set P) := by
      rw [hrefl_eq]
      have hpre := halfSpaceSplitEquiv_preimage_normalHalfSpace n
      rw [← hpre] at hx'
      exact hx'
    rw [h1, h2, indicator_of_notMem hex_notH, indicator_of_mem hrefl_H, zero_sub,
      hrefl_eq, h3]
    refine ContinuousLinearMap.ext fun v => ?_
    have hR : ∀ y, e.symm (normalLinearReflection (EuclideanSpace ℝ (Fin n)) y) =
        halfSpaceReflection n (e.symm y) := fun y => by
      simp [halfSpaceReflection, e]
    have hR' : ∀ y, normalLinearReflection (EuclideanSpace ℝ (Fin n)) (e y) =
        e (halfSpaceReflection n y) := fun y => by
      simp [halfSpaceReflection, e]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      LinearIsometryEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, map_neg, hR, hR']
    congr 1
    have hge := congrArg (fun T : _ →L[ℝ] _ => T (halfSpaceReflection n v))
      (hgrad_e (halfSpaceReflection n x) hx')
    simpa [ContinuousLinearMap.comp_apply] using
      congrArg (halfSpaceReflection n) hge


end TauCeti.PDE
