/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The model domains `B₁(c) ∩ ℝⁿ₊`

For `c` with `cₙ ≥ 0` let `S = B₁(c) ∩ ℝⁿ₊` with flat portion `T_S = ι⁻¹ B₁(c)`. Then
`ι(T_S) ⊆ ∂S`, every point of `∂S - ι(T_S)` has distance `1` from `c`, and
`dist (y, ∂S - ι(T_S)) ≥ 1/3` for `y ∈ B_{2/3}(c)`. These are the domains on which Lemma 6.28 is
applied after a dilation.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.flatEmbed_mem_frontier_shape`
* `ReactionDiffusionLib.ObliqueProblem.Lemma629.third_le_infDist_shape`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric

variable {m : ℕ}

theorem dist_flatEmbed (x' y' : EuclideanSpace ℝ (Fin m)) :
    dist (Lemma627.flatEmbed m x') (Lemma627.flatEmbed m y') = dist x' y' := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp

theorem isometry_flatEmbed : Isometry (Lemma627.flatEmbed m) :=
  Isometry.of_dist_eq dist_flatEmbed

theorem continuous_flatEmbed : Continuous (Lemma627.flatEmbed m) :=
  isometry_flatEmbed.continuous

/-- The unit vector `eₙ`. -/
noncomputable abbrev eN (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single (Fin.last m) 1

theorem norm_single_last (t : ℝ) :
    ‖(EuclideanSpace.single (Fin.last m) t : EuclideanSpace ℝ (Fin (m + 1)))‖ = |t| := by
  rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

theorem eq_flatEmbed_of_last_eq_zero {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z (Fin.last m) = 0) : z = Lemma627.flatEmbed m (Lemma627.tangential z) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [hz]
  | cast j => simp [Lemma627.tangential]

theorem closure_upper_subset :
    closure (upper m) ⊆ {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ z (Fin.last m)} :=
  closure_minimal (fun z hz ↦ show 0 ≤ z (Fin.last m) from le_of_lt hz)
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ (Fin.last m))))

variable {c : EuclideanSpace ℝ (Fin (m + 1))}

/-- Flat boundary points of `S = B₁(c) ∩ ℝⁿ₊` lie on its frontier. -/
theorem flatEmbed_mem_frontier_shape {y' : EuclideanSpace ℝ (Fin m)}
    (hy : Lemma627.flatEmbed m y' ∈ ball c 1) :
    Lemma627.flatEmbed m y' ∈ frontier (ball c 1 ∩ upper m) := by
  rw [(isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _))).frontier_eq]
  refine ⟨?_, fun h ↦ by simpa using h.2⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  rw [mem_ball] at hy
  set t := min ε (1 - dist (Lemma627.flatEmbed m y') c) / 2 with ht
  have ht0 : 0 < t := by
    have := lt_min hε (sub_pos.2 hy)
    positivity
  have htε : t < ε := by
    have := min_le_left ε (1 - dist (Lemma627.flatEmbed m y') c)
    linarith
  have htr : t < 1 - dist (Lemma627.flatEmbed m y') c := by
    have := min_le_right ε (1 - dist (Lemma627.flatEmbed m y') c)
    have := sub_pos.2 hy
    linarith
  have hdist : dist (Lemma627.flatEmbed m y')
      (Lemma627.flatEmbed m y' + EuclideanSpace.single (Fin.last m) t) = t := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_single_last, abs_of_pos ht0]
  refine ⟨_, ⟨?_, ?_⟩, hdist.trans_lt htε⟩
  · rw [mem_ball]
    have := dist_triangle (Lemma627.flatEmbed m y' + EuclideanSpace.single (Fin.last m) t)
      (Lemma627.flatEmbed m y') c
    rw [dist_comm] at hdist
    linarith
  · simpa using ht0

/-- Points of `∂S - ι(T_S)` have distance at least `1` from `c`. -/
theorem one_le_dist_of_mem_frontier_shape {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ frontier (ball c 1 ∩ upper m) \
      Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball c 1)) : 1 ≤ dist z c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hfr, hnot⟩ := hz
  rw [(isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _))).frontier_eq]
    at hfr
  have hcl := (closure_inter_subset_inter_closure _ _ hfr.1).2
  have h0 : 0 ≤ z (Fin.last m) := closure_upper_subset hcl
  have hzb : z ∈ ball c 1 := by rw [mem_ball]; exact hlt
  have hzn : z (Fin.last m) = 0 := by
    by_contra hne
    exact hfr.2 ⟨hzb, lt_of_le_of_ne h0 (Ne.symm hne)⟩
  have he := eq_flatEmbed_of_last_eq_zero hzn
  exact hnot ⟨Lemma627.tangential z, by rw [mem_preimage, ← he]; exact hzb, he.symm⟩

/-- The point `c + eₙ` lies in `∂S - ι(T_S)` when `cₙ ≥ 0`. -/
theorem add_eN_mem_frontier_shape (hc : 0 ≤ c (Fin.last m)) :
    c + eN m ∈ frontier (ball c 1 ∩ upper m) \
      Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball c 1) := by
  have hn : ‖eN m‖ = 1 := by rw [norm_single_last, abs_one]
  refine ⟨?_, ?_⟩
  · rw [(isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _))).frontier_eq]
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set s := min ε 1 / 2 with hs
      have hs0 : 0 < s := by have := lt_min hε one_pos; positivity
      have hs1 : s < 1 := by have := min_le_right ε 1; linarith
      have hsε : s < ε := by have := min_le_left ε 1; linarith
      refine ⟨c + (1 - s) • eN m, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · change 0 < (c + (1 - s) • eN m) (Fin.last m)
        simp only [eN, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        simp
        linarith
      · rw [dist_eq_norm, show c + eN m - (c + (1 - s) • eN m) = s • eN m by
          rw [sub_smul, one_smul]; abel, norm_smul, hn, mul_one, Real.norm_eq_abs,
          abs_of_pos hs0]
        exact hsε
    · have := h.1
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn] at this
      exact lt_irrefl _ this
  · rintro ⟨y', -, hy'⟩
    have := congrArg (fun z ↦ z (Fin.last m)) hy'
    simp only [Lemma627.flatEmbed_last, PiLp.add_apply, eN] at this
    simp at this
    linarith

/-- `dist (y, ∂S - ι(T_S)) ≥ 1/3` for `y ∈ B_{2/3}(c)`. -/
theorem third_le_infDist_shape (hc : 0 ≤ c (Fin.last m)) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ ball c (2 / 3)) :
    1 / 3 ≤ infDist y (frontier (ball c 1 ∩ upper m) \
      Lemma627.flatEmbed m '' (Lemma627.flatEmbed m ⁻¹' ball c 1)) := by
  rw [le_infDist ⟨_, add_eN_mem_frontier_shape hc⟩]
  intro z hz
  have h1 := one_le_dist_of_mem_frontier_shape hz
  have h2 := dist_triangle z y c
  rw [mem_ball] at hy
  rw [dist_comm z y] at h2
  linarith

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
