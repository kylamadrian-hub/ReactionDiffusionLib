/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The inward normal near a boundary point of a smooth domain

For `x_0 ∈ ∂Ω`, `Ω` a smooth bounded domain, there are `r_0 > 0` and `C ≥ 0` such that for all
`z ∈ ∂Ω` and `x ∈ Ω̄` in `B_{r_0}(x_0)`:
* `ν(z) · (x − z) ≥ −C |x − z|²` (the domain lies on the inner side of its tangent planes up to
  second order);
* `ν(z) · ν(x_0) ≥ 1/2` (continuity of the normal).
Here `ν = inwardUnitNormal Ω`. This is used to place the centre of the barrier in the proof of
Lam–Lou, Proposition 1.3.17, at boundary points ("`|x − x_0 + ε n_0|²`", p. 25).

## Main statements

* `exists_inner_normal_bounds`
-/

public section

open Metric Set Filter
open scoped Topology RealInnerProductSpace Gradient

namespace ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

open TauCeti.PDE

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- **Second-order position of `Ω̄` with respect to the tangent planes of `∂Ω`, and continuity
of the normal**, near a boundary point. -/
theorem exists_inner_normal_bounds (hΩ : IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ r₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ frontier Ω ∩ ball x₀ r₀,
      (∀ x ∈ closure Ω ∩ ball x₀ r₀,
        -(C * ‖x - z‖ ^ 2) ≤ ⟪inwardUnitNormal Ω z, x - z⟫) ∧
      1 / 2 ≤ ⟪inwardUnitNormal Ω z, inwardUnitNormal Ω x₀⟫ := by
  obtain ⟨U, ψ, hU, hx₀U, hψ, hmem, hfr, hg⟩ :=
    exists_localDefining_of_isSmoothBoundedDomain hΩ hx₀
  have hν : ∀ z ∈ frontier Ω, z ∈ U →
      inwardUnitNormal Ω z = ‖∇ ψ z‖⁻¹ • ∇ ψ z := fun z hz hzU =>
    (exists_ball_subset_of_localDefining hU hzU hψ.contDiffOn hmem hfr ((hfr z hzU).1 hz)
      (hg z hzU)).1
  have hfdc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  have hgc : Continuous (∇ ψ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp hfdc
  set F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun z => ‖∇ ψ z‖⁻¹ • ∇ ψ z with hF
  set g0 := ‖∇ ψ x₀‖ with hg0
  have hg0pos : 0 < g0 := norm_pos_iff.2 (hg x₀ hx₀U)
  have hFc : ContinuousAt F x₀ :=
    ((hgc.norm.continuousAt).inv₀ hg0pos.ne').smul hgc.continuousAt
  have hF1 : ⟪F x₀, F x₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hF]
    simp only [norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ hg0pos.ne', one_pow]
  have e1 : ∀ᶠ z in 𝓝 x₀, g0 / 2 < ‖∇ ψ z‖ :=
    hgc.norm.continuousAt.eventually (lt_mem_nhds (by linarith))
  have e2 : ∀ᶠ z in 𝓝 x₀, 1 / 2 < ⟪F z, F x₀⟫ := by
    have hcont : ContinuousAt (fun z => ⟪F z, F x₀⟫) x₀ :=
      hFc.inner continuousAt_const
    exact hcont.eventually (lt_mem_nhds (by change 1 / 2 < ⟪F x₀, F x₀⟫; rw [hF1]; norm_num))
  have e3 : ∀ᶠ z in 𝓝 x₀, z ∈ U := hU.mem_nhds hx₀U
  obtain ⟨r₂, hr₂, hr₂P⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  set r₀ := r₂ / 2 with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hsub : closedBall x₀ r₀ ⊆ ball x₀ r₂ := closedBall_subset_ball (by linarith)
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith (f := fderiv ℝ ψ) (n := 1)
    ((hψ.fderiv_right (m := 1) (by norm_num)).contDiffOn) one_ne_zero
    (convex_closedBall x₀ r₀) (isCompact_closedBall x₀ r₀)
  refine ⟨r₀, hr₀pos, 2 * K / g0, by positivity, fun z hz => ⟨fun x hx => ?_, ?_⟩⟩
  · have hzP := hr₂P z (hsub (ball_subset_closedBall hz.2))
    have hzU := hzP.2.2
    -- `ψ(z) = 0`, `ψ(x) ≥ 0`
    have hψz : ψ z = 0 := (hfr z hzU).1 hz.1
    have hxU : x ∈ U := (hr₂P x (hsub (ball_subset_closedBall hx.2))).2.2
    have hψx : 0 ≤ ψ x := by
      by_contra hneg
      push Not at hneg
      have hV : IsOpen (U ∩ ψ ⁻¹' Iio 0) := hU.inter (hψ.continuous.isOpen_preimage _ isOpen_Iio)
      obtain ⟨y, ⟨hyU, hyneg⟩, hyΩ⟩ := mem_closure_iff.1 hx.1 _ hV ⟨hxU, hneg⟩
      have := (hmem y hyU).1 hyΩ
      simp only [mem_preimage, mem_Iio] at hyneg
      linarith
    -- Taylor: `|ψ(x) − ψ(z) − Dψ(z)(x − z)| ≤ K |x − z|²`
    set L := fderiv ℝ ψ z with hL
    set s := closedBall x₀ r₀ ∩ closedBall z ‖x - z‖ with hs
    have hzs : z ∈ s := ⟨ball_subset_closedBall hz.2, mem_closedBall_self (norm_nonneg _)⟩
    have hxs : x ∈ s := ⟨ball_subset_closedBall hx.2, by rw [mem_closedBall, dist_eq_norm]⟩
    have hdiff : ∀ y ∈ s, DifferentiableAt ℝ (fun y => ψ y - L y) y := fun y _ =>
      (hψ.differentiable (by norm_num) y).sub L.differentiableAt
    have hbound : ∀ y ∈ s, ‖fderiv ℝ (fun y => ψ y - L y) y‖ ≤ K * ‖x - z‖ := by
      intro y hy
      rw [fderiv_fun_sub (hψ.differentiable (by norm_num) y) L.differentiableAt,
        ContinuousLinearMap.fderiv]
      have h1 := hK.dist_le_mul y hy.1 z hzs.1
      rw [dist_eq_norm] at h1
      have h2 : dist y z ≤ ‖x - z‖ := hy.2
      calc ‖fderiv ℝ ψ y - L‖ ≤ K * dist y z := h1
        _ ≤ K * ‖x - z‖ := by gcongr
    have hT := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
      ((convex_closedBall x₀ r₀).inter (convex_closedBall z _)) hzs hxs
    have hlin : (ψ x - L x) - (ψ z - L z) = ψ x - ψ z - L (x - z) := by
      rw [map_sub]; ring
    rw [hlin, hψz, sub_zero] at hT
    have hLx : -(K * ‖x - z‖ * ‖x - z‖) ≤ L (x - z) := by
      have := le_abs_self (ψ x - L (x - z))
      rw [← Real.norm_eq_abs] at this
      linarith
    -- the normal
    rw [hν z hz.1 hzU, real_inner_smul_left, inner_gradient_left]
    have hgz : g0 / 2 < ‖∇ ψ z‖ := hzP.1
    have hgz0 : 0 < ‖∇ ψ z‖ := lt_trans (by positivity) hgz
    have hK0 : (0 : ℝ) ≤ K := K.2
    have hinv : ‖∇ ψ z‖⁻¹ ≤ 2 / g0 := by
      rw [inv_le_comm₀ hgz0 (by positivity)]
      rw [inv_div]; linarith
    have hq : 0 ≤ K * ‖x - z‖ ^ 2 := by positivity
    calc -(2 * K / g0 * ‖x - z‖ ^ 2) = -(2 / g0 * (K * ‖x - z‖ ^ 2)) := by ring
      _ ≤ -(‖∇ ψ z‖⁻¹ * (K * ‖x - z‖ ^ 2)) := by
          gcongr
      _ ≤ ‖∇ ψ z‖⁻¹ * L (x - z) := by
          rw [neg_le, ← mul_neg]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hgz0.le)
          nlinarith
  · have hzP := hr₂P z (hsub (ball_subset_closedBall hz.2))
    rw [hν z hz.1 hzP.2.2, hν x₀ hx₀ hx₀U]
    exact hzP.2.1.le

end ReactionDiffusionLib.LamLou.Internal.SmallDiffusion

end
