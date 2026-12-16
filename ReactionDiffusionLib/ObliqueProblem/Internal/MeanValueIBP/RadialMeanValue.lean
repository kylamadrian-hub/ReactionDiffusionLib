/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The mean-value property with a radial weight

Let `V` be harmonic on a neighbourhood of the closed ball `closedBall x r` in a finite-dimensional
real inner product space with an additive Haar measure `μ`, and let `η` be a continuous radial
function vanishing outside `closedBall 0 r`. Then

`∫ η(y) V(x + y) dμ(y) = (∫ η dμ) V(x)`,

and if `∫ η = 1`, then `V(x) = ∫ η(x - y) V(y) dμ(y)`.

## The argument

Integrate in polar coordinates (`TauCeti.integral_eq_integral_Ioi_integral_toSphere`). On the
sphere of radius `s` the weight `η` is constant, so the inner integral is `η` on that sphere
times the sphere integral of `V`, which equals the total surface measure times `V(x)` by the
mean-value property on spheres (`InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq`) when
`s ≤ r`, while `η` vanishes on the sphere when `s > r`. The same polar decomposition of `η` alone
identifies the remaining radial integral with `∫ η`.

## Main declarations

* `integral_radial_smul_comp_add_eq`: the mean-value property with a radial weight.
* `eq_integral_radial_smul`: the same, in convolution form, for a weight of integral one.
* `exists_contDiff_radial_integral_eq_one`: a smooth nonnegative radial function of integral
  one supported in a given ball.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 2.1 and proof of Theorem 6.26.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- A continuous weight vanishing outside `closedBall 0 r`, multiplied by a function continuous
at every point of `closedBall x r` and translated by `x`, is continuous with compact support. -/
private theorem continuous_smul_comp_add {V : E → F} {η : E → ℝ} {x : E} {r : ℝ}
    (hV : ∀ y ∈ closedBall x r, ContinuousAt V y) (hη : Continuous η)
    (hηs : ∀ y, r < ‖y‖ → η y = 0) :
    Continuous (fun y => η y • V (x + y)) ∧ HasCompactSupport (fun y => η y • V (x + y)) := by
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, ?_⟩
  · by_cases hy : ‖y‖ ≤ r
    · have hxy : x + y ∈ closedBall x r := by simpa [mem_closedBall, dist_eq_norm] using hy
      exact hη.continuousAt.smul ((hV _ hxy).comp (continuous_const.add continuous_id).continuousAt)
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hy)]
        with w hw
      simp [hηs w hw]
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E) r) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [hηs y hy]

/-- **Mean-value property with a radial weight.** If `V` is harmonic on a neighbourhood of the
closed ball `closedBall x r` and `η` is a continuous radial function vanishing outside
`closedBall 0 r`, then `∫ η(y) V(x + y) dy = (∫ η) V(x)`. -/
theorem integral_radial_smul_comp_add_eq {V : E → F} {η : E → ℝ} {x : E} {r : ℝ}
    (hV : HarmonicOnNhd V (closedBall x r)) (hη : Continuous η)
    (hηrad : ∀ y y', ‖y‖ = ‖y'‖ → η y = η y') (hηs : ∀ y, r < ‖y‖ → η y = 0) :
    ∫ y, η y • V (x + y) ∂μ = (∫ y, η y ∂μ) • V x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp_rw [Subsingleton.elim (x + _) x]
    exact integral_smul_const _ _
  have hVc : ∀ y ∈ closedBall x r, ContinuousAt V y := fun y hy =>
    (hV y hy).1.continuousAt
  obtain ⟨hgc, hgs⟩ := continuous_smul_comp_add hVc hη hηs
  have hηc : HasCompactSupport η := HasCompactSupport.intro (isCompact_closedBall (0 : E) r)
    fun y hy => hηs y (by simpa using hy)
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : E, ‖θ₀‖ = 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩
  have hsphere : ∀ s : ℝ, 0 < s →
      ∫ θ : sphere (0 : E) 1, η (s • (θ : E)) • V (x + s • (θ : E)) ∂μ.toSphere =
        (∫ θ : sphere (0 : E) 1, η (s • (θ : E)) ∂μ.toSphere) • V x := by
    intro s hs
    have hη_eq : ∀ θ : sphere (0 : E) 1, η (s • (θ : E)) = η (s • θ₀) := fun θ =>
      hηrad _ _ (by rw [norm_smul, norm_smul, norm_eq_of_mem_sphere θ, hθ₀])
    simp_rw [hη_eq]
    rw [integral_smul, integral_const, smul_eq_mul]
    by_cases hsr : s ≤ r
    · rw [(hV.mono (closedBall_subset_closedBall hsr)).integral_toSphere_eq hs.le, smul_smul,
        mul_comm]
    · have h0 : η (s • θ₀) = 0 := hηs _ (by
        rw [norm_smul, hθ₀, mul_one, Real.norm_of_nonneg hs.le]; exact not_le.1 hsr)
      simp [h0]
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ (hgc.integrable_of_hasCompactSupport
      hgs), TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := μ) _
      (hη.integrable_of_hasCompactSupport hηc),
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [hsphere s hs, smul_smul],
    integral_smul_const]
  simp_rw [smul_eq_mul]

/-- **Mean-value property with a radial mollifier.** If `V` is harmonic on a neighbourhood of
the closed ball `closedBall x r` and `η` is a continuous radial function vanishing outside
`closedBall 0 r` with `∫ η = 1`, then `V(x) = ∫ η(x - y) V(y) dy`. -/
theorem eq_integral_radial_smul {V : E → F} {η : E → ℝ} {x : E} {r : ℝ}
    (hV : HarmonicOnNhd V (closedBall x r)) (hη : Continuous η)
    (hηrad : ∀ y y', ‖y‖ = ‖y'‖ → η y = η y') (hηs : ∀ y, r < ‖y‖ → η y = 0)
    (hη1 : ∫ y, η y ∂μ = 1) :
    V x = ∫ y, η (x - y) • V y ∂μ := by
  rw [← integral_add_left_eq_self (μ := μ) (fun y => η (x - y) • V y) x]
  have : ∀ y, η (x - (x + y)) • V (x + y) = η y • V (x + y) := fun y => by
    rw [sub_add_cancel_left, hηrad (-y) y (norm_neg y)]
  simp_rw [this]
  rw [integral_radial_smul_comp_add_eq hV hη hηrad hηs, hη1, one_smul]

/-- **A smooth radial bump of integral one.** For every `r > 0` there is a smooth, nonnegative,
radial function supported in `ball 0 r` with integral `1`. -/
theorem exists_contDiff_radial_integral_eq_one {r : ℝ} (hr : 0 < r) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ (∀ y y', ‖y‖ = ‖y'‖ → η y = η y') ∧ (∀ y, 0 ≤ η y) ∧
      tsupport η ⊆ ball 0 r ∧ ∫ y, η y ∂μ = 1 := by
  set η₀ : E → ℝ := fun y => expNegInvGlue ((r / 2) ^ 2 - ‖y‖ ^ 2) with hη₀
  have hc : ContDiff ℝ ∞ η₀ :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hsupp : Function.support η₀ = ball 0 (r / 2) := by
    ext y
    simp only [Function.mem_support, mem_ball_zero_iff, hη₀]
    constructor
    · intro h
      by_contra h'
      exact h (expNegInvGlue.zero_of_nonpos (by nlinarith [norm_nonneg y, not_lt.1 h']))
    · intro h
      exact (expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg y])).ne'
  have hts : tsupport η₀ ⊆ ball 0 r := by
    rw [tsupport, hsupp]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hcs : HasCompactSupport η₀ := HasCompactSupport.intro (isCompact_closedBall (0 : E) r)
    fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (ball_subset_closedBall (hts h))
  have hint : Integrable η₀ μ := hc.continuous.integrable_of_hasCompactSupport hcs
  have hpos : 0 < ∫ y, η₀ y ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y => expNegInvGlue.nonneg _) hint, hsupp]
    exact measure_ball_pos μ 0 (by linarith)
  refine ⟨fun y => (∫ y, η₀ y ∂μ)⁻¹ * η₀ y, contDiff_const.mul hc, fun y y' h => ?_,
    fun y => mul_nonneg (inv_nonneg.2 hpos.le) (expNegInvGlue.nonneg _),
    (tsupport_mul_subset_right).trans hts, ?_⟩
  · simp [hη₀, h]
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

end ReactionDiffusionLib.ObliqueProblem
