/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# First-order expansion within a convex set, and points well inside a cone

Two general tools for the linearised invasion criterion (Lam–Lou, Proposition E.1.9, Step 1).

* `exists_norm_sub_sub_fderivWithin_le`: if `f` is `C¹` on `U ∩ s` with `U` a neighbourhood of
  `a ∈ s` and `s` convex with nonempty interior, then `f` is strictly differentiable at `a`
  within `s`: for every `ε > 0` there is `ρ > 0` such that
  `‖f y − f x − Df(a)(y − x)‖ ≤ ε ‖y − x‖` for `x, y ∈ s` with `‖x − a‖, ‖y − a‖ < ρ`, where
  `Df(a)` is the derivative within `s`. The proof combines the uniqueness of derivatives on
  convex sets with nonempty interior (`uniqueDiffOn_convex`), the continuity of the derivative
  of a `C¹` map (`ContDiffOn.continuousOn_fderivWithin`) and the mean value inequality
  `Convex.norm_image_sub_le_of_norm_fderivWithin_le'`.
* `smul_add_mem_of_closedBall_subset`: if `K` is closed under multiplication by nonnegative
  scalars and `closedBall v η ⊆ K`, then `c v + R ∈ K` whenever `c ≥ 0` and `‖R‖ ≤ c η`.

## Main results

* `ReactionDiffusionLib.LamLou.exists_norm_sub_sub_fderivWithin_le`
* `ReactionDiffusionLib.LamLou.smul_add_mem_of_closedBall_subset`
* `ReactionDiffusionLib.LamLou.exists_norm_sub_sub_fderivWithin_le_sq` (non-vacuity)

## References

* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press 1960, (8.5.4) (mean value
  inequality) and (8.6.2) (strict differentiability of `C¹` maps).
* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, proof of Proposition E.1.9, Step 1.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology Metric

section Expansion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A convex set with nonempty interior meets every neighbourhood of each of its points in a
set with nonempty interior. -/
private theorem interior_inter_ball_nonempty {s : Set E} (hs : Convex ℝ s)
    (hint : (interior s).Nonempty) {a : E} (ha : a ∈ s) {r : ℝ} (hr : 0 < r) :
    (interior (s ∩ ball a r)).Nonempty := by
  obtain ⟨q, hq⟩ := hint
  have hT : Tendsto (fun θ : ℝ => a + θ • (q - a)) (𝓝[>] 0) (𝓝 a) := by
    have : Tendsto (fun θ : ℝ => a + θ • (q - a)) (𝓝 0) (𝓝 (a + (0 : ℝ) • (q - a))) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ θ : ℝ in 𝓝[>] 0, a + θ • (q - a) ∈ ball a r := hT.eventually (ball_mem_nhds a hr)
  have h2 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  obtain ⟨θ, hθb, hθ⟩ := (h1.and h2).exists
  refine ⟨a + θ • (q - a), ?_⟩
  rw [interior_inter, isOpen_ball.interior_eq]
  exact ⟨hs.add_smul_sub_mem_interior ha hq hθ, hθb⟩

/-- **Strict differentiability within a convex set.** If `f` is `C¹` on `U ∩ s`, with `U` a
neighbourhood of `a ∈ s` and `s` convex with nonempty interior, then for every `ε > 0` there is
`ρ > 0` with `‖f y − f x − Df(a)(y − x)‖ ≤ ε ‖y − x‖` for all `x, y ∈ s` with `‖x − a‖ < ρ` and
`‖y − a‖ < ρ`, where `Df(a) = fderivWithin ℝ f s a`. -/
theorem exists_norm_sub_sub_fderivWithin_le {f : E → F} {s U : Set E} {a : E}
    (hs : Convex ℝ s) (hint : (interior s).Nonempty) (ha : a ∈ s) (hU : U ∈ 𝓝 a)
    (hf : ContDiffOn ℝ 1 f (U ∩ s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x ∈ s, ∀ y ∈ s, ‖x - a‖ < ρ → ‖y - a‖ < ρ →
      ‖f y - f x - fderivWithin ℝ f s a (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  set B := s ∩ ball a r with hB
  have hBU : B ⊆ U ∩ s := fun z hz => ⟨hrU hz.2, hz.1⟩
  have hBc : Convex ℝ B := hs.inter (convex_ball a r)
  have hBu : UniqueDiffOn ℝ B :=
    uniqueDiffOn_convex hBc (interior_inter_ball_nonempty hs hint ha hr)
  have hfB : ContDiffOn ℝ 1 f B := hf.mono hBU
  -- the derivative within `B` agrees with the derivative within `s` on `B`
  have hDB : ∀ ρ, ∀ z ∈ ball a ρ, fderivWithin ℝ f (s ∩ ball a ρ) z = fderivWithin ℝ f s z :=
    fun ρ z hz => fderivWithin_inter (isOpen_ball.mem_nhds hz)
  have hcont : ContinuousOn (fderivWithin ℝ f s) B :=
    (hfB.continuousOn_fderivWithin hBu le_rfl).congr fun z hz => (hDB r z hz.2).symm
  have haB : a ∈ B := ⟨ha, mem_ball_self hr⟩
  obtain ⟨ρ₀, hρ₀, hρ₀D⟩ := Metric.continuousWithinAt_iff.1 (hcont a haB) ε hε
  refine ⟨min ρ₀ r, lt_min hρ₀ hr, fun x hx y hy hxa hya => ?_⟩
  set B' := s ∩ ball a (min ρ₀ r)
  have hB'B : B' ⊆ B := fun z hz => ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩
  have hdiff : DifferentiableOn ℝ f B' := (hfB.mono hB'B).differentiableOn one_ne_zero
  have hbound : ∀ z ∈ B', ‖fderivWithin ℝ f B' z - fderivWithin ℝ f s a‖ ≤ ε := by
    intro z hz
    rw [hDB _ z hz.2, ← dist_eq_norm]
    refine (hρ₀D (hB'B hz) ?_).le
    exact lt_of_lt_of_le (mem_ball.1 hz.2) (min_le_left _ _)
  have hxB : x ∈ B' := ⟨hx, by rwa [mem_ball, dist_eq_norm]⟩
  have hyB : y ∈ B' := ⟨hy, by rwa [mem_ball, dist_eq_norm]⟩
  exact (hs.inter (convex_ball a _)).norm_image_sub_le_of_norm_fderivWithin_le' hdiff hbound
    hxB hyB

/-- Non-vacuity: the hypotheses of `exists_norm_sub_sub_fderivWithin_le` hold for `x ↦ x²` on
the half-line `[0, ∞)` at its boundary point `0`. -/
theorem exists_norm_sub_sub_fderivWithin_le_sq :
    ∃ ρ > 0, ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), ‖x - 0‖ < ρ → ‖y - 0‖ < ρ →
      ‖y ^ 2 - x ^ 2 - fderivWithin ℝ (fun z : ℝ => z ^ 2) (Ici 0) 0 (y - x)‖ ≤
        1 * ‖y - x‖ :=
  exists_norm_sub_sub_fderivWithin_le (convex_Ici 0)
    (by rw [interior_Ici]; exact ⟨1, mem_Ioi.2 one_pos⟩) (mem_Ici.2 le_rfl) univ_mem
    (contDiff_id.pow 2 : ContDiff ℝ 1 fun z : ℝ => z ^ 2).contDiffOn one_pos

end Expansion

section Cone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `K` is closed under multiplication by nonnegative scalars and contains the closed ball
`closedBall v η`, `η ≥ 0`, then `c v + R ∈ K` for `c ≥ 0` and `‖R‖ ≤ c η`. -/
theorem smul_add_mem_of_closedBall_subset {K : Set X}
    (hK : ∀ μ : ℝ, 0 ≤ μ → ∀ x ∈ K, μ • x ∈ K) {v : X} {η : ℝ} (hη : 0 ≤ η)
    (hball : closedBall v η ⊆ K) {c : ℝ} (hc : 0 ≤ c) {R : X} (hR : ‖R‖ ≤ c * η) :
    c • v + R ∈ K := by
  rcases hc.eq_or_lt with rfl | hc
  · have : R = 0 := norm_le_zero_iff.1 (by simpa using hR)
    subst this
    simpa using hK 0 le_rfl v (hball (mem_closedBall_self hη))
  · have hmem : v + c⁻¹ • R ∈ K := by
      refine hball (mem_closedBall_iff_norm.2 ?_)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
      rw [inv_mul_le_iff₀ hc]
      exact hR
    have := hK c hc.le _ hmem
    rwa [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at this

end Cone

end ReactionDiffusionLib.LamLou

end
