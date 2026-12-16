/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Trace

/-!
# Geometry of the flat half ball

For the half ball `S = ball 0 R ∩ {y₀ > 0}` of `ℝ^{m+1}` and the flat portion
`flatEmbed m '' ball 0 R = ball 0 R ∩ {y₀ = 0}`:

* `flatEmbed_image_subset_frontier`: the flat portion lies on `∂S`;
* `le_flatDist_halfBall`: on the smaller half ball `ball 0 (R/2) ∩ {y₀ > 0}`, the distance to
  `∂S` minus the flat portion is at least `R/2`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open Set Metric Filter Topology TauCeti.PDE

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

/-- A point with vanishing zeroth coordinate is in the image of `flatEmbed m`, at a preimage of
the same norm. -/
theorem exists_flatEmbed_eq {z : Eₘ} (hz : z 0 = 0) :
    ∃ z' : EuclideanSpace ℝ (Fin m), flatEmbed m z' = z ∧ ‖z'‖ = ‖z‖ := by
  set z' : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun k ↦ swapZeroLast m z (Fin.castSucc k)) with hz'
  have heq : flatEmbed m z' = z := by
    ext i
    rw [flatEmbed_apply, shiftFlat, add_zero, swapZeroLast_apply']
    induction h : Equiv.swap 0 (Fin.last m) i using Fin.lastCases with
    | last =>
      have hi : i = 0 := by
        rw [← Equiv.swap_apply_self 0 (Fin.last m) i, h, Equiv.swap_apply_right]
      simp [hi, hz]
    | cast k =>
      have hi : i = Equiv.swap 0 (Fin.last m) (Fin.castSucc k) := by
        rw [← h, Equiv.swap_apply_self]
      simp [hz', swapZeroLast_apply', hi]
  exact ⟨z', heq, by rw [← norm_flatEmbed, heq]⟩

private lemma e0_props : ‖(EuclideanSpace.single 0 1 : Eₘ)‖ = 1 ∧
    (EuclideanSpace.single 0 1 : Eₘ) 0 = 1 := by
  simp

/-- The flat portion lies on the boundary of the half ball. -/
theorem flatEmbed_image_subset_frontier {R : ℝ} :
    flatEmbed m '' ball 0 R ⊆ frontier (ball (0 : Eₘ) R ∩ HalfSpace m) := by
  rintro _ ⟨x', hx', rfl⟩
  have hx'R : ‖x'‖ < R := mem_ball_zero_iff.1 hx'
  rw [(isOpen_ball.inter (isOpen_sdHalf m)).frontier_eq]
  refine ⟨?_, fun h ↦ ?_⟩
  · set e₀ : Eₘ := EuclideanSpace.single 0 1
    have hlim : Tendsto (fun t : ℝ ↦ flatEmbed m x' + t • e₀) (𝓝[>] 0)
        (𝓝 (flatEmbed m x')) := by
      have hc : Continuous fun t : ℝ ↦ flatEmbed m x' + t • e₀ := by fun_prop
      simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < R - ‖x'‖ by linarith)] with t ht
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      calc ‖flatEmbed m x' + t • e₀‖ ≤ ‖flatEmbed m x'‖ + ‖t • e₀‖ := norm_add_le _ _
        _ < R := by
          rw [norm_flatEmbed, norm_smul, e0_props.1, Real.norm_of_nonneg ht.1.le, mul_one]
          linarith [ht.2]
    · simp [mem_sdHalf, flatEmbed_apply_zero, e₀, ht.1]
  · have := h.2
    rw [mem_sdHalf, flatEmbed_apply_zero] at this
    exact lt_irrefl _ this

/-- On `ball 0 (R/2) ∩ {y₀ > 0}`, the distance to the boundary of the half ball minus the flat
portion is at least `R/2`. -/
theorem le_flatDist_halfBall {R : ℝ} (hR : 0 < R) {y : Eₘ} (hy : ‖y‖ < R / 2) :
    R / 2 ≤ flatDist (ball (0 : Eₘ) R ∩ HalfSpace m) (ball 0 R) 0 y := by
  set S := ball (0 : Eₘ) R ∩ HalfSpace m with hS
  have hSo : IsOpen S := isOpen_ball.inter (isOpen_sdHalf m)
  have himg : shiftFlat m 0 '' ball 0 R = flatEmbed m '' ball 0 R := rfl
  have hcl : closure S ⊆ closedBall 0 R ∩ {z : Eₘ | 0 ≤ z 0} := by
    refine closure_minimal (inter_subset_inter ball_subset_closedBall fun z hz ↦ ?_)
      (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop)))
    exact le_of_lt (mem_sdHalf.1 hz)
  -- a point of `∂S` off the flat portion
  set w : Eₘ := R • EuclideanSpace.single 0 1 with hw
  have hw0 : w 0 = R := by simp [hw]
  have hwn : ‖w‖ = R := by rw [hw, norm_smul, e0_props.1, Real.norm_of_nonneg hR.le, mul_one]
  have hwfr : w ∈ frontier S \ shiftFlat m 0 '' ball 0 R := by
    refine ⟨?_, ?_⟩
    · rw [hSo.frontier_eq]
      refine ⟨?_, fun h ↦ by have := mem_ball_zero_iff.1 h.1; linarith⟩
      have hlim : Tendsto (fun s : ℝ ↦ s • (EuclideanSpace.single 0 1 : Eₘ)) (𝓝[<] R) (𝓝 w) :=
        ((continuous_id.smul continuous_const).tendsto R).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hR] with s hs
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, e0_props.1, Real.norm_of_nonneg hs.1.le, mul_one]
        exact hs.2
      · simp [mem_sdHalf, hs.1]
    · rintro ⟨z', -, hz'⟩
      have h0 := congrArg (fun v : Eₘ ↦ v 0) hz'
      simp only [← flatEmbed_apply, flatEmbed_apply_zero, hw0] at h0
      exact hR.ne h0
  rw [flatDist, le_infDist ⟨w, hwfr⟩]
  intro z hz
  have hzR : R ≤ ‖z‖ := by
    by_contra hlt
    push Not at hlt
    have hz0 : 0 ≤ z 0 := (hcl (frontier_subset_closure hz.1)).2
    rcases hz0.lt_or_eq with hpos | hzero
    · have hzS : z ∈ S := ⟨mem_ball_zero_iff.2 hlt, mem_sdHalf.2 hpos⟩
      exact (hSo.frontier_eq ▸ hz.1).2 hzS
    · obtain ⟨z', hz'e, hz'n⟩ := exists_flatEmbed_eq hzero.symm
      exact hz.2 ⟨z', mem_ball_zero_iff.2 (hz'n ▸ hlt), hz'e⟩
  rw [dist_comm, dist_eq_norm]
  have := norm_sub_norm_le z y
  linarith

end ReactionDiffusionLib.ObliqueProblem.Thm630
