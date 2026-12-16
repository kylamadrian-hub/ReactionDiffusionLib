/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Shape
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Grid
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Topology.MetricSpace.Holder

/-!
# Boundary values on a flat portion

* A real function which is `α`-Hölder on `s` has an `α`-Hölder extension to `closure s` with
  the same constant and the same sup bound (`exists_holder_ext`).
* If `W` is continuous on `G ∪ ι(T)` (`G = B_ρ(x₀) ∩ ℝⁿ₊`, `x₀ₙ = 0`, `T = ι⁻¹ B_ρ(x₀)`),
  differentiable on `G` with derivative `W'` continuous on `G ∪ ι(T)`, then `W ∘ ι` is
  differentiable on `T` with derivative `W'(ι x') ∘ ι` (`hasFDerivAt_comp_flatEmbed`).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.exists_holder_ext`
* `ReactionDiffusionLib.ObliqueProblem.Lemma629.hasFDerivAt_comp_flatEmbed`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric Filter Topology
open scoped NNReal

variable {m : ℕ}

/-- **Hölder extension to the closure**, with the sup bound. -/
theorem exists_holder_ext {X : Type*} [MetricSpace X] {f : X → ℝ} {s : Set X} {H U : ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hH : 0 ≤ H)
    (hf : ∀ y ∈ s, ∀ z ∈ s, |f y - f z| ≤ H * dist y z ^ (α : ℝ))
    (hU : ∀ y ∈ s, |f y| ≤ U) :
    ∃ g : X → ℝ, EqOn g f s ∧ ContinuousOn g (closure s) ∧
      (∀ y ∈ closure s, ∀ z ∈ closure s, |g y - g z| ≤ H * dist y z ^ (α : ℝ)) ∧
      ∀ y ∈ closure s, |g y| ≤ U := by
  classical
  set Y := closure s
  have hfY : HolderOnWith H.toNNReal α (fun y : Y ↦ f y) ((↑) ⁻¹' s) :=
    HolderOnWith.of_dist_le fun y hy z hz ↦ by
      rw [Real.coe_toNNReal _ hH, Real.dist_eq]
      exact hf y hy z hz
  have hd : Dense ((↑) ⁻¹' s : Set Y) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe, inter_eq_right.2 subset_closure]
  obtain ⟨g, hg, heq⟩ := hfY.extend_of_dense hd
  have hgc : Continuous g := hg.continuous hα
  refine ⟨fun x ↦ if hx : x ∈ Y then g ⟨x, hx⟩ else 0, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · change (if hx' : x ∈ Y then g ⟨x, hx'⟩ else 0) = f x
    rw [dite_eq_left (subset_closure hx)]
    exact (heq (show (⟨x, subset_closure hx⟩ : Y) ∈ (↑) ⁻¹' s from hx)).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hgc using 1
    ext ⟨x, hx⟩
    simp only [domRestrict_apply]
    rw [dite_eq_left hx]
  · intro y hy z hz
    simp only
    rw [dite_eq_left hy, dite_eq_left hz]
    have := hg.dist_le (x := ⟨y, hy⟩) (y := ⟨z, hz⟩)
    rw [Real.coe_toNNReal _ hH, Real.dist_eq] at this
    exact this
  · have hcl : IsClosed {y : Y | |g y| ≤ U} :=
      isClosed_le (continuous_abs.comp hgc) continuous_const
    have hsub : ((↑) ⁻¹' s : Set Y) ⊆ {y : Y | |g y| ≤ U} := fun y hy ↦ by
      change |g y| ≤ U
      rw [← heq hy]
      exact hU y hy
    intro y hy
    simp only
    rw [dite_eq_left hy]
    exact (hcl.closure_subset_iff.2 hsub) (hd.closure_eq ▸ mem_univ _)

/-- The embedding `x' ↦ (x', 0)` as a continuous linear map. -/
@[expose] noncomputable def flatL (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := Lemma627.flatEmbed m
      map_add' := fun x y ↦ by
        ext i
        induction i using Fin.lastCases with
        | last => simp
        | cast j => simp
      map_smul' := fun c x ↦ by
        ext i
        induction i using Fin.lastCases with
        | last => simp
        | cast j => simp }

@[simp] theorem flatL_apply (x : EuclideanSpace ℝ (Fin m)) :
    flatL m x = Lemma627.flatEmbed m x := rfl

theorem flatEmbed_add (x y : EuclideanSpace ℝ (Fin m)) :
    Lemma627.flatEmbed m (x + y) = Lemma627.flatEmbed m x + Lemma627.flatEmbed m y :=
  (flatL m).map_add x y

theorem flatEmbed_single (j : Fin m) :
    Lemma627.flatEmbed m (EuclideanSpace.single j 1) = EuclideanSpace.single j.castSucc 1 := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last j).ne]
  | cast k => simp [Fin.castSucc_inj]

/-- **Differentiability along the flat portion.** -/
theorem hasFDerivAt_comp_flatEmbed {W : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {W' : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {ρ : ℝ}
    (hW : ContinuousOn W
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)))
    (hW' : ContinuousOn W'
      (ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)))
    (hd : ∀ x ∈ ball x₀ ρ ∩ upper m, HasFDerivAt W (W' x) x)
    {x' : EuclideanSpace ℝ (Fin m)} (hx' : x' ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ) :
    HasFDerivAt (fun y' ↦ W (Lemma627.flatEmbed m y'))
      ((W' (Lemma627.flatEmbed m x')).comp (flatL m)) x' := by
  set p := Lemma627.flatEmbed m x' with hp
  set D := ball x₀ ρ ∩ upper m ∪ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ)
  have hpD : p ∈ D := Or.inr ⟨x', hx', rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hr'⟩ := Metric.continuousWithinAt_iff.1 (hW' p hpD) ε hε
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 isOpen_ball p hx'
  set r₂ := min r r₁ / 2 with hr₂
  have hr₂0 : 0 < r₂ := by have := lt_min hr hr₁; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m)) hr₂0] with h hh
  rw [mem_ball, dist_zero_right] at hh
  have hplast : p (Fin.last m) = 0 := by simp [hp]
  -- the points `p + t eₙ + s ι h`
  have hinG : ∀ t ∈ Ioo 0 r₂, ∀ z ∈ segment ℝ (p + t • eN m) (p + t • eN m + flatL m h),
      z ∈ ball x₀ ρ ∩ upper m ∧ dist z p < r := by
    intro t ht z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hz' : a • (p + t • eN m) + b • (p + t • eN m + flatL m h) =
        p + t • eN m + b • flatL m h := by
      have : a • (p + t • eN m) + b • (p + t • eN m + flatL m h) =
          (a + b) • (p + t • eN m) + b • flatL m h := by
        simp only [smul_add, add_smul]
        abel
      rw [this, hab, one_smul]
    rw [hz']
    have hdist : dist (p + t • eN m + b • flatL m h) p < 2 * r₂ := by
      rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, flatL_apply, norm_flatEmbed, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos ht.1, abs_of_nonneg hb, norm_single_last, abs_one]
      have := ht.2
      have : b * ‖h‖ ≤ ‖h‖ := by nlinarith [norm_nonneg h]
      linarith
    have h2r : 2 * r₂ ≤ min r r₁ := by rw [hr₂]; linarith
    refine ⟨⟨hball (by rw [mem_ball]; linarith [min_le_right r r₁]), ?_⟩, by
      linarith [min_le_left r r₁]⟩
    change 0 < (p + t • eN m + b • flatL m h) (Fin.last m)
    simp [hplast, ht.1]
  -- the mean value inequality at height `t`
  have hmv : ∀ t ∈ Ioo 0 r₂, ‖W (p + t • eN m + flatL m h) - W (p + t • eN m) -
      W' p (flatL m h)‖ ≤ ε * ‖h‖ := by
    intro t ht
    have := (convex_segment (p + t • eN m)
      (p + t • eN m + flatL m h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z ↦ W z - W' p z) (f' := fun z ↦ W' z - W' p) (C := ε)
      (fun z hz ↦ ((hd z (hinG t ht z hz).1).sub (W' p).hasFDerivAt).hasFDerivWithinAt)
      (fun z hz ↦ by
        have h1 := hinG t ht z hz
        have := hr' (Or.inl h1.1) h1.2
        rw [dist_eq_norm] at this
        exact this.le)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have e : W (p + t • eN m + flatL m h) - W' p (p + t • eN m + flatL m h) -
        (W (p + t • eN m) - W' p (p + t • eN m)) =
        W (p + t • eN m + flatL m h) - W (p + t • eN m) - W' p (flatL m h) := by
      rw [map_add]; ring
    rw [add_sub_cancel_left, e, flatL_apply, norm_flatEmbed] at this
    exact this
  -- let `t → 0`
  have hxh : x' + h ∈ Lemma627.flatEmbed m ⁻¹' ball x₀ ρ := by
    rw [mem_preimage, flatEmbed_add]
    refine hball ?_
    rw [mem_ball, dist_eq_norm, ← hp, add_sub_cancel_left, norm_flatEmbed]
    linarith [min_le_right r r₁]
  have hlim : ∀ q : EuclideanSpace ℝ (Fin (m + 1)),
      q ∈ Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball x₀ ρ) →
      (∀ t ∈ Ioo 0 r₂, q + t • eN m ∈ D) →
      Tendsto (fun t : ℝ ↦ W (q + t • eN m)) (𝓝[>] 0) (𝓝 (W q)) := by
    intro q hq hmaps
    have hcw : ContinuousWithinAt (fun t : ℝ ↦ q + t • eN m) (Ioo 0 r₂) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
    have := (hW q (Or.inr hq)).comp_of_eq hcw hmaps (by simp)
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hr₂0] at this
    have e0 : (W ∘ fun t : ℝ ↦ q + t • eN m) 0 = W q := by simp
    rw [e0] at this
    exact this
  have h1 := hlim p ⟨x', hx', rfl⟩ fun t ht ↦ by
    have := (hinG t ht _ (left_mem_segment ℝ _ _)).1
    exact Or.inl this
  have h2 := hlim (p + flatL m h) ⟨x' + h, hxh, by rw [flatEmbed_add, flatL_apply]⟩
    fun t ht ↦ by
      have := (hinG t ht _ (right_mem_segment ℝ _ _)).1
      rw [add_right_comm] at this
      exact Or.inl this
  have hT := (h2.sub h1).sub_const (W' p (flatL m h))
  have hT' := hT.norm
  have eg : ‖W (Lemma627.flatEmbed m (x' + h)) - W (Lemma627.flatEmbed m x') -
      ((W' p).comp (flatL m)) h‖ = ‖W (p + flatL m h) - W p - W' p (flatL m h)‖ := by
    rw [flatEmbed_add, ← hp]
    rfl
  rw [eg]
  refine le_of_tendsto hT' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₂0] with t ht
  have := hmv t ht
  rw [add_right_comm] at this
  simpa [flatEmbed_add] using this

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
