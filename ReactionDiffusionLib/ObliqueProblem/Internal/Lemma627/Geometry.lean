/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Half-balls inside a domain with a flat boundary portion

Let `Ω ⊆ ℝⁿ₊ = {xₙ > 0}` be open and `T ⊆ ℝ^m` (`n = m + 1`), embedded by `ι x' = (x', 0)`.
If every boundary point of `Ω` within distance `δ` of `x ∈ Ω` lies in `ι(T)`, then a ball
`B_R(x)` (when `xₙ ≥ δ/8`) or a half-ball centred at `(x', 0)` (when `xₙ < δ/8`), with
`δ/16 ≤ R ≤ δ`, has its doubled half-ball inside `Ω` and its doubled flat part inside `T`. This
is the covering step that reduces GT Lemma 6.27 to GT Theorem 6.26.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma627.exists_center_radius`: the choice of `x₀`, `R`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma627

open Set Metric

variable {m : ℕ}

/-- The embedding `x' ↦ (x', 0)` of `ℝ^m` into `ℝ^{m+1}`. -/
@[expose] def flatEmbed (m : ℕ) (x' : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)

/-- The tangential part `x'` of `x = (x', xₙ)`. -/
@[expose] def tangential (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ x j.castSucc

@[simp] theorem flatEmbed_last (x' : EuclideanSpace ℝ (Fin m)) :
    flatEmbed m x' (Fin.last m) = 0 := by
  simp [flatEmbed]

@[simp] theorem flatEmbed_castSucc (x' : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    flatEmbed m x' j.castSucc = x' j := by
  simp [flatEmbed]

theorem flatEmbed_injective : Function.Injective (flatEmbed m) := by
  intro x' y' h
  ext j
  simpa using congrArg (fun z ↦ z j.castSucc) h

theorem sub_flatEmbed_tangential (x : EuclideanSpace ℝ (Fin (m + 1))) :
    x - flatEmbed m (tangential x) = EuclideanSpace.single (Fin.last m) (x (Fin.last m)) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp [tangential, (Fin.castSucc_lt_last j).ne]

theorem dist_flatEmbed_tangential (x : EuclideanSpace ℝ (Fin (m + 1))) :
    dist x (flatEmbed m (tangential x)) = |x (Fin.last m)| := by
  rw [dist_eq_norm, sub_flatEmbed_tangential, EuclideanSpace.single, PiLp.norm_single,
    Real.norm_eq_abs]

theorem convex_halfSpace_last :
    Convex ℝ {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 < x (Fin.last m)} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases hs.eq_or_lt with rfl | hs'
  · simp only [zero_add] at hst
    subst hst
    simpa using hy
  · nlinarith [mul_pos hs' hx, mul_nonneg ht hy.le]

/-- A half-ball `B_r(x₀) ∩ ℝⁿ₊` through `x ∈ Ω`, all of whose points are within `δ` of `x`,
lies in `Ω`, and its flat part lies in `T`, provided the boundary of `Ω` within `δ` of `x` is in
`ι(T)`. -/
theorem halfBall_subset {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {T : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩH : Ω ⊆ {x | 0 < x (Fin.last m)})
    {x x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r δ : ℝ} (hx : x ∈ Ω) (hxr : dist x x₀ < r)
    (hrδ : dist x x₀ + r ≤ δ) (hfr : ∀ z ∈ frontier Ω, dist x z < δ → z ∈ flatEmbed m '' T) :
    ball x₀ r ∩ {x | 0 < x (Fin.last m)} ⊆ Ω ∧ flatEmbed m ⁻¹' ball x₀ r ⊆ T := by
  have hfr' : ∀ z ∈ frontier Ω, z ∈ ball x₀ r → z ∈ flatEmbed m '' T := fun z hz hzb ↦
    hfr z hz (by
      have := dist_triangle x x₀ z
      rw [mem_ball, dist_comm] at hzb
      linarith)
  have hS : ball x₀ r ∩ {x | 0 < x (Fin.last m)} ⊆ Ω := by
    refine ((convex_ball x₀ r).inter convex_halfSpace_last).isPreconnected
      |>.subset_left_of_subset_union hΩ (isClosed_closure (s := Ω)).isOpen_compl ?_ ?_ ?_
    · exact disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)
    · intro z ⟨hzb, hzH⟩
      by_cases hz : z ∈ Ω
      · exact Or.inl hz
      · refine Or.inr fun hzc ↦ ?_
        obtain ⟨z', -, rfl⟩ := hfr' z (by rw [hΩ.frontier_eq]; exact ⟨hzc, hz⟩) hzb
        simp at hzH
    · exact ⟨x, ⟨by rw [mem_ball]; exact hxr, hΩH hx⟩, hx⟩
  refine ⟨hS, fun y' hy' ↦ ?_⟩
  rw [mem_preimage, mem_ball] at hy'
  have hcl : flatEmbed m y' ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t := min ε (r - dist (flatEmbed m y') x₀) / 2 with ht
    have ht0 : 0 < t := by
      have := lt_min hε (sub_pos.2 hy')
      positivity
    have htε : t < ε := by
      have := min_le_left ε (r - dist (flatEmbed m y') x₀)
      linarith
    have htr : t < r - dist (flatEmbed m y') x₀ := by
      have := min_le_right ε (r - dist (flatEmbed m y') x₀)
      have := sub_pos.2 hy'
      linarith
    have hdist : dist (flatEmbed m y') (flatEmbed m y' + EuclideanSpace.single (Fin.last m) t) =
        t := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, EuclideanSpace.single, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos ht0]
    refine ⟨_, hS ⟨?_, ?_⟩, hdist.trans_lt htε⟩
    · rw [mem_ball]
      have := dist_triangle (flatEmbed m y' + EuclideanSpace.single (Fin.last m) t)
        (flatEmbed m y') x₀
      rw [dist_comm] at hdist
      linarith
    · simpa using ht0
  have hfront : flatEmbed m y' ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨hcl, fun h ↦ by simpa using hΩH h⟩
  obtain ⟨z', hz', he⟩ := hfr' _ hfront (by rw [mem_ball]; exact hy')
  rwa [← flatEmbed_injective he]

/-- **Choice of centre and radius.** For `x ∈ Ω` such that the boundary of `Ω` within `δ` of
`x` lies in `ι(T)`, there are `x₀ ∈ ℝ̄ⁿ₊` and `δ/16 ≤ R ≤ δ` such that
`B_{2R}(x₀) ∩ ℝⁿ₊ ⊆ Ω`, `ι⁻¹(B_{2R}(x₀)) ⊆ T`, and `B_R(x₀) ∩ ℝⁿ₊` contains every point of `Ω`
within `δ/16` of `x`. -/
theorem exists_center_radius {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {T : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hΩH : Ω ⊆ {x | 0 < x (Fin.last m)})
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) {δ : ℝ} (hδ : 0 < δ)
    (hfr : ∀ z ∈ frontier Ω, dist x z < δ → z ∈ flatEmbed m '' T) :
    ∃ x₀ : EuclideanSpace ℝ (Fin (m + 1)), ∃ R : ℝ, 0 ≤ x₀ (Fin.last m) ∧ 0 < R ∧
      δ ≤ 16 * R ∧ R ≤ δ ∧ ball x₀ (2 * R) ∩ {x | 0 < x (Fin.last m)} ⊆ Ω ∧
      flatEmbed m ⁻¹' ball x₀ (2 * R) ⊆ T ∧
      ∀ y ∈ Ω, dist y x < δ / 16 → y ∈ ball x₀ R ∩ {x | 0 < x (Fin.last m)} := by
  have hxn : 0 < x (Fin.last m) := hΩH hx
  by_cases hcase : δ / 8 ≤ x (Fin.last m)
  · obtain ⟨h1, h2⟩ := halfBall_subset (x₀ := x) (r := 2 * (δ / 16)) hΩ hΩH hx
      (by rw [dist_self]; positivity) (by rw [dist_self]; linarith) hfr
    exact ⟨x, δ / 16, hxn.le, by positivity, by linarith, by linarith, h1, h2,
      fun y hy hyx ↦ ⟨by rw [mem_ball]; exact hyx, hΩH hy⟩⟩
  · push Not at hcase
    have hd := dist_flatEmbed_tangential x
    rw [abs_of_pos hxn] at hd
    obtain ⟨h1, h2⟩ := halfBall_subset (x₀ := flatEmbed m (tangential x)) (r := 2 * (δ / 4))
      hΩ hΩH hx (by rw [hd]; linarith) (by rw [hd]; linarith) hfr
    refine ⟨_, δ / 4, by simp, by positivity, by linarith, by linarith, h1, h2,
      fun y hy hyx ↦ ⟨?_, hΩH hy⟩⟩
    rw [mem_ball]
    have := dist_triangle y x (flatEmbed m (tangential x))
    linarith

end ReactionDiffusionLib.ObliqueProblem.Lemma627

end
