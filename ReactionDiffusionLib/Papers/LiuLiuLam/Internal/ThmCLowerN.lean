/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCExistN2
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVISmooth
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A smoothed lower barrier for (1.9) when `a₃₁ ≥ a₃₂`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Propositions C.1–C.2 (pp. 42–45), lower half, case
`a₃₁ ≥ a₃₂`. The explicit solution has a concave kink at `c₂`; the barrier is
`max(0, S, P₀)`, where `S` smooths `min(P₁, P₂)` with the Huber function,
`P₁ = rightPart d₃ (r₃(1 − a₃₂)) μ − η` (lowered left branch, a strict sub-solution on
`(0, c₁)` because `r₃(1 − a₃₁) ≤ r₃(1 − a₃₂)`), `P₂ = midE` (the solution on `[c₂, c₁]`).

* `contDiff_huber`: the Huber function is `C¹`;
* `smoothS`, `barB`: the barrier;
* `isSlopedLowerBarrier_barB`: it is a lower barrier on `(0, ∞)`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

theorem huberDeriv_eq {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    huberDeriv δ x = max (-1) (min 1 (x / δ)) := by
  unfold huberDeriv
  split_ifs with h1 h2
  · have : x / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    rw [min_eq_right (by linarith), max_eq_left this]
  · push Not at h1
    have h3 : -1 < x / δ := by rw [lt_div_iff₀ hδ]; linarith
    have h4 : x / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
    rw [min_eq_right h4, max_eq_right h3.le]
  · push Not at h2
    have : 1 < x / δ := by rw [lt_div_iff₀ hδ]; linarith
    rw [min_eq_left this.le, max_eq_right (by norm_num)]

theorem contDiff_huber {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (huber δ) := by
  rw [contDiff_one_iff_deriv]
  have hd : deriv (huber δ) = fun x => max (-1) (min 1 (x / δ)) :=
    funext fun x => ((hasDerivAt_huber hδ x).deriv).trans (huberDeriv_eq hδ x)
  exact ⟨fun x => (hasDerivAt_huber hδ x).differentiableAt, by rw [hd]; fun_prop⟩

/-- The smoothed minimum of the lowered left branch and the middle part. -/
noncomputable def smoothS (d r a₁ a₂ c₁ : ℝ) (lam : ℝ≥0∞) (μ η δ : ℝ) (s : ℝ) : ℝ :=
  ((rightPart d (r * (1 - a₂)) μ s - η) + midE d r a₁ c₁ lam s) / 2 -
    huber δ (((rightPart d (r * (1 - a₂)) μ s - η) - midE d r a₁ c₁ lam s) / 2)

/-- The lower barrier `max(0, S, P₀)`. -/
noncomputable def barB (d r a₁ a₂ c₁ : ℝ) (lam : ℝ≥0∞) (μ η δ : ℝ) (s : ℝ) : ℝ :=
  max 0 (max (smoothS d r a₁ a₂ c₁ lam μ η δ s) (P0 d r lam s))

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}

theorem hasDerivAt_smoothS (hd₃ : 0 < d₃) {μ η δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (smoothS d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ)
      ((1 - huberDeriv δ (((rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η) -
          midE d₃ r₃ a₃₁ c₁ lam s) / 2)) / 2 * rpDeriv d₃ μ s +
        (1 + huberDeriv δ (((rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η) -
          midE d₃ r₃ a₃₁ c₁ lam s) / 2)) / 2 * rpDeriv d₃ (zeta1 d₃ r₃ a₃₁ c₁ lam) s) s := by
  have h1 := (hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₂)) (l := μ) hd₃ s).sub_const η
  have h2 : HasDerivAt (midE d₃ r₃ a₃₁ c₁ lam) (rpDeriv d₃ (zeta1 d₃ r₃ a₃₁ c₁ lam) s) s :=
    hasDerivAt_rightPart hd₃ s
  have h3 : HasDerivAt (fun x => ((rightPart d₃ (r₃ * (1 - a₃₂)) μ x - η) -
      midE d₃ r₃ a₃₁ c₁ lam x) / 2)
      ((rpDeriv d₃ μ s - rpDeriv d₃ (zeta1 d₃ r₃ a₃₁ c₁ lam) s) / 2) s :=
    (h1.sub h2).div_const 2
  have h4 := (hasDerivAt_huber hδ _).comp s h3
  have h5 := ((h1.add h2).div_const 2).sub h4
  refine HasDerivAt.congr_deriv h5 ?_
  ring

theorem contDiff_smoothS (hd₃ : 0 < d₃) {μ η δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothS d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ) := by
  have h1 : ContDiff ℝ 1 (rightPart d₃ (r₃ * (1 - a₃₂)) μ) := contDiff_rightPart hd₃
  have h2 : ContDiff ℝ 1 (midE d₃ r₃ a₃₁ c₁ lam) := contDiff_rightPart hd₃
  unfold smoothS
  exact (((h1.sub contDiff_const).add h2).div_const 2).sub
    ((contDiff_huber hδ).comp (((h1.sub contDiff_const).sub h2).div_const 2))

theorem smoothS_le_min {μ η δ s : ℝ} (hδ : 0 < δ) :
    smoothS d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ s ≤
      min (rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η) (midE d₃ r₃ a₃₁ c₁ lam s) := by
  unfold smoothS
  have := huber_ge_abs hδ (((rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η) -
    midE d₃ r₃ a₃₁ c₁ lam s) / 2)
  rw [min_def]
  split_ifs with h
  · rw [abs_of_nonpos (by linarith)] at this; linarith
  · rw [abs_of_pos (by linarith)] at this; linarith

theorem min_sub_le_smoothS {μ η δ s : ℝ} (hδ : 0 < δ) :
    min (rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η) (midE d₃ r₃ a₃₁ c₁ lam s) - δ / 2 ≤
      smoothS d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ s := by
  unfold smoothS
  have := huber_le_abs_add hδ (((rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η) -
    midE d₃ r₃ a₃₁ c₁ lam s) / 2)
  rw [min_def]
  split_ifs with h
  · rw [abs_of_nonpos (by linarith)] at this; linarith
  · rw [abs_of_pos (by linarith)] at this; linarith

/-- Where the left branch is well below the middle part, `S` is the left branch. -/
theorem smoothS_eq_left {μ η δ s : ℝ}
    (hx : ((rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η) - midE d₃ r₃ a₃₁ c₁ lam s) / 2 ≤ -δ) :
    smoothS d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ s = rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η ∧
      huberDeriv δ (((rightPart d₃ (r₃ * (1 - a₃₂)) μ s - η) - midE d₃ r₃ a₃₁ c₁ lam s) / 2)
        = -1 := by
  unfold smoothS huber huberDeriv
  rw [ite_eq_left hx, ite_eq_left hx]
  exact ⟨by ring, rfl⟩

end LiuLiuLam.Internal
