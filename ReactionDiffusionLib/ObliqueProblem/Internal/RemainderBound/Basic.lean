/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.SchwarzReflection.OddExtension
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import ReactionDiffusionLib.ObliqueProblem.Internal.SchwarzReflection.Harmonic
import ReactionDiffusionLib.ObliqueProblem.Internal.MeanValueIBP.RadialMeanValue
import ReactionDiffusionLib.ObliqueProblem.Internal.MeanValueIBP.HalfSpaceIBP
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The remainder of an oblique derivative: a bound without the gradient

Let `n = m + 1`, `H = {xₙ > 0}`, `B₁⁺ = B₁(0) ∩ H`. Let `z` be continuous on `B₁⁺ ∪ T₁`,
harmonic in `B₁⁺` with `|z| ≤ M` there, and differentiable in `B₁⁺` with derivative `G = Dz`
extending continuously to `B₁⁺ ∪ T₁`. For `a ∈ ℝ` and `b ∈ ℝⁿ` with `|b| ≤ 1` put
`V = a z + b · Dz`. Let `V₁` be harmonic in `B₁⁺`, continuous on `B₁⁺ ∪ T₁`, with `|V₁| ≤ K₁`,
and suppose that the remainder `V₂ = V - V₁` vanishes on `T_{3/4}`. Then:

* the odd reflection `Ṽ₂` of `V₂` is harmonic in `B_{3/4}`;
* `sup_{B_{5/8}} |Ṽ₂| ≤ C(n) (|a| M + M + K₁)`, with no bound on `Dz` involved;
* `|D^j Ṽ₂| ≤ C(n, j) (|a| M + M + K₁)` on `B_{1/2}` for every `j`, and the same bound holds
  for `D^j V₂` on `B⁺_{1/2}`.

## The argument

Fix a smooth radial `η ≥ 0` supported in `B_{1/16}` with `∫ η = 1`. For `x ∈ B_{5/8}` the
mean-value property gives `Ṽ₂(x) = ∫ Ṽ₂(y) η(x - y) dy`, and by oddness this equals
`∫_H V₂ Θ`, where `Θ(y) = η(x - y) - η(x - y*)` vanishes on `∂H` and is supported in
`B_{11/16}`. On `H`, `V₂ = (a z - V₁) + b · Dz`, and integration by parts with no boundary term
gives `∫_H (b · Dz) Θ = -∫_H z (b · DΘ)`. Hence
`|Ṽ₂(x)| ≤ 2 (|a| M + K₁) + 2 M ∫ |Dη|`. The derivative bounds follow from the interior
estimates for harmonic functions on the balls `B_{1/8}(x)`, `x ∈ B_{1/2}`.

## Main declarations

* `RemainderHypotheses`: the hypotheses on `z`, `G`, `V₁`, `a`, `b`, `M`, `K₁`.
* `obliqueRemainder`: the remainder `V₂ = a z + b · G - V₁`.
* `RemainderHypotheses.harmonicOnNhd_oddExtension`: `Ṽ₂` is harmonic in `B_{3/4}`.
* `exists_abs_oddExtension_obliqueRemainder_le`: the bound for `Ṽ₂` on `B_{5/8}`.
* `exists_norm_iteratedFDeriv_oddExtension_obliqueRemainder_le`,
  `exists_norm_iteratedFDeriv_obliqueRemainder_le`: the derivative bounds.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.26.
-/

public section

open Set Metric MeasureTheory InnerProductSpace Filter Topology
open scoped ContDiff

namespace ReactionDiffusionLib.ObliqueProblem

variable {m : ℕ}

/-- The remainder `V₂ = a z + b · G - V₁`, where `G` plays the role of the derivative `Dz`. -/
@[expose] noncomputable def obliqueRemainder (z V₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
  fun y ↦ a * z y + G y b - V₁ y

/-- The hypotheses of the remainder bound, with `B₁⁺ = B₁(0) ∩ {xₙ > 0}` and
`T_r = B_r(0) ∩ {xₙ = 0}`: `z` is continuous on `B₁⁺ ∪ T₁`, bounded by `M` and harmonic in
`B₁⁺`, with derivative `G` in `B₁⁺` extending continuously to `B₁⁺ ∪ T₁`; `V₁` is harmonic in
`B₁⁺`, continuous on `B₁⁺ ∪ T₁` and bounded by `K₁`; `|b| ≤ 1`; and the remainder
`a z + b · G - V₁` vanishes on `T_{3/4}`. -/
structure RemainderHypotheses (z V₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin (m + 1))) (M K₁ : ℝ) : Prop where
  /-- `z` is continuous on `B₁⁺ ∪ T₁`. -/
  continuousOn : ContinuousOn z (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)})
  /-- `|z| ≤ M` on `B₁⁺`. -/
  abs_le : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < x (Fin.last m) → |z x| ≤ M
  /-- `G` is the derivative of `z` in `B₁⁺`. -/
  hasFDerivAt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < x (Fin.last m) →
    HasFDerivAt z (G x) x
  /-- `G` is continuous on `B₁⁺ ∪ T₁`. -/
  continuousOn_deriv : ContinuousOn G (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)})
  /-- `z` is harmonic in `B₁⁺`. -/
  harmonic : HarmonicOnNhd z (ball 0 1 ∩ {x | 0 < x (Fin.last m)})
  /-- `V₁` is harmonic in `B₁⁺`. -/
  harmonic_aux : HarmonicOnNhd V₁ (ball 0 1 ∩ {x | 0 < x (Fin.last m)})
  /-- `V₁` is continuous on `B₁⁺ ∪ T₁`. -/
  continuousOn_aux : ContinuousOn V₁ (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)})
  /-- `|V₁| ≤ K₁` on `B₁⁺`. -/
  abs_aux_le : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < x (Fin.last m) →
    |V₁ x| ≤ K₁
  /-- `|b| ≤ 1`. -/
  norm_le_one : ‖b‖ ≤ 1
  /-- The remainder vanishes on `T_{3/4}`. -/
  eq_zero : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4), x (Fin.last m) = 0 →
    a * z x + G x b - V₁ x = 0

namespace RemainderHypotheses

variable {z V₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ} {a : ℝ}
  {b : EuclideanSpace ℝ (Fin (m + 1))} {M K₁ : ℝ}

/-- A point of `B₁⁺`. -/
private theorem exists_mem_upperHalfBall :
    ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, 0 < p (Fin.last m) :=
  ⟨EuclideanSpace.single (Fin.last m) (1 / 2), by
    rw [mem_ball_zero_iff, EuclideanSpace.single, PiLp.norm_single]; norm_num,
    by simp⟩

theorem nonneg_M (h : RemainderHypotheses z V₁ G a b M K₁) : 0 ≤ M := by
  obtain ⟨p, hp, hpn⟩ := exists_mem_upperHalfBall (m := m)
  exact (abs_nonneg _).trans (h.abs_le p hp hpn)

theorem nonneg_K₁ (h : RemainderHypotheses z V₁ G a b M K₁) : 0 ≤ K₁ := by
  obtain ⟨p, hp, hpn⟩ := exists_mem_upperHalfBall (m := m)
  exact (abs_nonneg _).trans (h.abs_aux_le p hp hpn)

/-- **Schwarz reflection of the remainder.** The odd extension `Ṽ₂` of the remainder
`V₂ = a z + b · Dz - V₁` is harmonic in `B_{3/4}`. -/
theorem harmonicOnNhd_oddExtension (h : RemainderHypotheses z V₁ G a b M K₁) :
    HarmonicOnNhd (oddExtension m (obliqueRemainder z V₁ G a b)) (ball 0 (3 / 4)) := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  refine ReactionDiffusionLib.ObliqueProblem.harmonicOnNhd_oddExtension (by simp) ?_
    (fun y hy ↦ ?_) fun y hy hy0 ↦ h.eq_zero y hy hy0
  · exact (((continuousOn_const.mul h.continuousOn).add
      (h.continuousOn_deriv.clm_apply continuousOn_const)).sub h.continuousOn_aux).mono
      (inter_subset_inter_left _ hsub)
  · have hy1 : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {x | 0 < x (Fin.last m)} :=
      ⟨hsub hy.1, hy.2⟩
    have hU : IsOpen (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {x | 0 < x (Fin.last m)}) :=
      isOpen_ball.inter (isOpen_lt continuous_const continuous_apply_last)
    have hev : (a • z + (fun x ↦ fderiv ℝ z x b) - V₁) =ᶠ[𝓝 y]
        obliqueRemainder z V₁ G a b := by
      filter_upwards [hU.mem_nhds hy1] with x hx
      simp [obliqueRemainder, (h.hasFDerivAt x hx.1 hx.2).fderiv]
    exact (harmonicAt_congr_nhds hev).1
      ((((h.harmonic y hy1).const_smul (c := a)).add (h.harmonic.fderiv_apply b y hy1)).sub
        (h.harmonic_aux y hy1))

end RemainderHypotheses

/-- A function continuous on `closedBall 0 ρ ∩ {xₙ ≥ 0}` and vanishing for `‖y‖ > ρ` is
integrable on the half-space `{xₙ > 0}`. -/
private theorem integrableOn_halfSpace_of_continuousOn {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ρ : ℝ} (hf : ContinuousOn f (closedBall 0 ρ ∩ {y | 0 ≤ y (Fin.last m)}))
    (h0 : ∀ y, ρ < ‖y‖ → f y = 0) : IntegrableOn f {y | 0 < y (Fin.last m)} := by
  refine (hf.integrableOn_compact ((isCompact_closedBall 0 ρ).inter_right
    (isClosed_le continuous_const continuous_apply_last))).of_forall_sdiff_eq_zero
    measurableSet_lastCoord_pos fun y hy ↦ h0 y (not_le.1 fun hle ↦ hy.2 ?_)
  exact ⟨mem_closedBall_zero_iff.2 hle, le_of_lt hy.1⟩

/-- The derivative of the antisymmetrised kernel `Θ(w) = η(x - w) - η(x - w*)` in a direction
`b` is bounded by `(|Dη(x - y)| + |Dη(x - y*)|) |b|`. -/
private theorem abs_fderiv_kernel_apply_le {η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hη : ContDiff ℝ 1 η) (x y b : EuclideanSpace ℝ (Fin (m + 1))) :
    |fderiv ℝ (fun w ↦ η (x - w) - η (x - lastReflection m w)) y b| ≤
      (‖fderiv ℝ η (x - y)‖ + ‖fderiv ℝ η (x - lastReflection m y)‖) * ‖b‖ := by
  set L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (lastReflection m).toLinearIsometry.toContinuousLinearMap
  set A := fderiv ℝ η (x - y)
  set B := fderiv ℝ η (x - lastReflection m y)
  have hd : ∀ w, HasFDerivAt η (fderiv ℝ η w) w := fun w ↦
    (hη.differentiable (by simp) w).hasFDerivAt
  have h1 : HasFDerivAt (fun w ↦ η (x - w)) (A.comp (-ContinuousLinearMap.id ℝ _)) y :=
    (hd (x - y)).comp y ((hasFDerivAt_id y).const_sub x)
  have h2 : HasFDerivAt (fun w ↦ η (x - lastReflection m w)) (B.comp (-L)) y :=
    (hd (x - lastReflection m y)).comp y (L.hasFDerivAt.const_sub x)
  have h3 : HasFDerivAt (fun w ↦ η (x - w) - η (x - lastReflection m w))
      (A.comp (-ContinuousLinearMap.id ℝ _) - B.comp (-L)) y := h1.sub h2
  rw [h3.fderiv]
  have heq : (A.comp (-ContinuousLinearMap.id ℝ _) - B.comp (-L)) b = -A b + B (L b) := by
    simp
  have hLb : ‖L b‖ = ‖b‖ := (lastReflection m).norm_map b
  have e1 : |A b| ≤ ‖A‖ * ‖b‖ := by rw [← Real.norm_eq_abs]; exact A.le_opNorm b
  have e2 : |B (L b)| ≤ ‖B‖ * ‖b‖ := by
    rw [← Real.norm_eq_abs, ← hLb]
    exact B.le_opNorm _
  rw [heq]
  calc |-A b + B (L b)| ≤ |-A b| + |B (L b)| := abs_add_le _ _
    _ ≤ (‖A‖ + ‖B‖) * ‖b‖ := by rw [abs_neg]; linarith

variable {z V₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ} {a : ℝ}
  {b : EuclideanSpace ℝ (Fin (m + 1))} {M K₁ : ℝ}

/-- The bound on `B_{5/8}` for a fixed smooth radial weight `η ≥ 0` supported in `B_{1/16}`
with `∫ η = 1`: `|Ṽ₂(x)| ≤ 2 (|a| M + K₁) + 2 M ∫ |Dη|`. -/
private theorem abs_oddExtension_le_of_bump (h : RemainderHypotheses z V₁ G a b M K₁)
    {η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηrad : ∀ y y', ‖y‖ = ‖y'‖ → η y = η y') (hηnn : ∀ y, 0 ≤ η y)
    (hηs : tsupport η ⊆ ball 0 (1 / 16)) (hη1 : ∫ y, η y = 1)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ ball 0 (5 / 8)) :
    |oddExtension m (obliqueRemainder z V₁ G a b) x| ≤
      2 * (|a| * M + K₁) + 2 * M * ∫ y, ‖fderiv ℝ η y‖ := by
  set σ := lastReflection m
  set V₂ := obliqueRemainder z V₁ G a b
  set W := oddExtension m V₂
  set H : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | 0 < y (Fin.last m)} with hH
  have hHm : MeasurableSet H := measurableSet_lastCoord_pos
  have hx' : ‖x‖ < 5 / 8 := mem_ball_zero_iff.1 hx
  have hM := h.nonneg_M
  have hK := h.nonneg_K₁
  have hσp : MeasurePreserving σ := σ.measurePreserving
  have hσe : MeasurableEmbedding σ := σ.toHomeomorph.measurableEmbedding
  have hηz : ∀ y, 1 / 16 ≤ ‖y‖ → η y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ (not_lt.2 hy) (mem_ball_zero_iff.1 (hηs h'))
  have hηcs : HasCompactSupport η := HasCompactSupport.intro (isCompact_closedBall 0 (1 / 16))
    fun y hy ↦ hηz y (by rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le)
  -- The kernel `k y = η (x - y)` and the antisymmetrised kernel `Θ`.
  set k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ η (x - y) with hk
  set Θ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ k y - k (σ y) with hΘ
  have hk0 : ∀ y, 11 / 16 ≤ ‖y‖ → k y = 0 := fun y hy ↦ hηz _ (by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev]
    linarith)
  have hΘ0 : ∀ y, 11 / 16 ≤ ‖y‖ → Θ y = 0 := fun y hy ↦ by
    simp only [hΘ, hk0 y hy, hk0 (σ y) (by rwa [σ.norm_map]), sub_zero]
  -- Step 1: the mean-value property and oddness.
  have hW : HarmonicOnNhd W (ball 0 (3 / 4)) := h.harmonicOnNhd_oddExtension
  have hcl : closedBall x (1 / 16) ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4) :=
    fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball_zero_iff]
      linarith
  have hmv : W x = ∫ y, η (x - y) • W y :=
    eq_integral_radial_smul (μ := volume) (hW.mono hcl) hη.continuous hηrad
      (fun y hy ↦ hηz y hy.le) hη1
  have hWc : ContinuousOn W (ball 0 (3 / 4)) := fun y hy ↦
    (hW y hy).1.continuousAt.continuousWithinAt
  have hkc : Continuous k := hη.continuous.comp (continuous_const.sub continuous_id)
  have hint : Integrable fun y ↦ W y * k y := by
    have hK' : IntegrableOn (fun y ↦ W y * k y) (closedBall x (1 / 16)) :=
      ((hWc.mono hcl).mul hkc.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
    refine integrableOn_univ.1 (hK'.of_forall_sdiff_eq_zero MeasurableSet.univ fun y hy ↦ ?_)
    have h2 := hy.2
    rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at h2
    simp [hk, hηz _ h2.le]
  have hWx : W x = ∫ y in H, V₂ y * Θ y := by
    rw [hmv, ← integral_oddExtension_mul hint]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change η (x - y) • W y = W y * k y
    rw [smul_eq_mul]
    exact mul_comm _ _
  -- Step 2: properties of `Θ`.
  have hΘd : ContDiff ℝ 1 Θ :=
    ((hη.comp (contDiff_const.sub contDiff_id)).sub
      (hη.comp (contDiff_const.sub σ.contDiff))).of_le (by exact_mod_cast le_top)
  have hΘcs : HasCompactSupport Θ := HasCompactSupport.intro (isCompact_closedBall 0 (11 / 16))
    fun y hy ↦ hΘ0 y (by rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le)
  have hΘU : tsupport Θ ⊆ ball 0 1 := by
    refine (closure_minimal (fun y hy ↦ ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (show (11 / 16 : ℝ) < 1 by norm_num))
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hy (hΘ0 y (not_le.1 hlt).le)
  have hΘhyp : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), y (Fin.last m) = 0 → Θ y = 0 :=
    fun y hy ↦ by simp [hΘ, σ, lastReflection_eq_self hy]
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (11 / 16) ∩
      {y | 0 ≤ y (Fin.last m)} ⊆ ball 0 1 ∩ {y | 0 ≤ y (Fin.last m)} :=
    inter_subset_inter_left _ (closedBall_subset_ball (by norm_num))
  -- Step 3: split `V₂ = (a z - V₁) + b · G` and integrate the second part by parts.
  have hi1 : IntegrableOn (fun y ↦ (a * z y - V₁ y) * Θ y) H :=
    integrableOn_halfSpace_of_continuousOn (ρ := 11 / 16)
      ((((continuousOn_const.mul h.continuousOn).sub h.continuousOn_aux).mul
        hΘd.continuous.continuousOn).mono hsub)
      fun y hy ↦ by simp [hΘ0 y hy.le]
  have hi2 : IntegrableOn (fun y ↦ G y b * Θ y) H :=
    integrableOn_halfSpace_of_continuousOn (ρ := 11 / 16)
      (((h.continuousOn_deriv.clm_apply continuousOn_const).mul
        hΘd.continuous.continuousOn).mono hsub)
      fun y hy ↦ by simp [hΘ0 y hy.le]
  have hsplit : ∫ y in H, V₂ y * Θ y =
      (∫ y in H, (a * z y - V₁ y) * Θ y) + ∫ y in H, G y b * Θ y := by
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [V₂, obliqueRemainder]; ring)
  have hibp : ∫ y in H, G y b * Θ y = -∫ y in H, z y * fderiv ℝ Θ y b :=
    integral_halfSpace_fderiv_apply_mul_eq_neg isOpen_ball hΘd hΘcs hΘU hΘhyp
      (by rw [inter_comm]; exact h.continuousOn) (fun y hy hyn ↦ h.hasFDerivAt y hy hyn)
      (by rw [inter_comm]; exact h.continuousOn_deriv) b
  -- Step 4: the two bounds.
  have hkint : Integrable k :=
    (hη.continuous.integrable_of_hasCompactSupport hηcs).comp_sub_left x
  have hkσint : Integrable fun y ↦ k (σ y) := (hσp.integrable_comp_emb hσe).2 hkint
  have hkeq : ∫ y, k y = 1 := by rw [hk, integral_sub_left_eq_self η volume x, hη1]
  have hkσeq : ∫ y, k (σ y) = 1 := by rw [hσp.integral_comp hσe k, hkeq]
  have hb1 : |∫ y in H, (a * z y - V₁ y) * Θ y| ≤ 2 * (|a| * M + K₁) := by
    have hg : Integrable fun y ↦ (|a| * M + K₁) * (k y + k (σ y)) :=
      (hkint.add hkσint).const_mul _
    have hle : ∀ y ∈ H, ‖(a * z y - V₁ y) * Θ y‖ ≤ (|a| * M + K₁) * (k y + k (σ y)) := by
      intro y hy
      have e1 : 0 ≤ k y := hηnn _
      have e2 : 0 ≤ k (σ y) := hηnn _
      by_cases hy1 : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |a * z y - V₁ y| ≤ |a| * M + K₁ := by
          calc |a * z y - V₁ y| ≤ |a * z y| + |V₁ y| := abs_sub _ _
            _ = |a| * |z y| + |V₁ y| := by rw [abs_mul]
            _ ≤ |a| * M + K₁ := by
              gcongr
              exacts [h.abs_le y hy1 hy, h.abs_aux_le y hy1 hy]
        have h2 : |Θ y| ≤ k y + k (σ y) := by
          rw [abs_le]
          constructor <;> simp only [hΘ] <;> linarith
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      · rw [mem_ball_zero_iff, not_lt] at hy1
        rw [hΘ0 y (by linarith), mul_zero, norm_zero]
        positivity
    calc |∫ y in H, (a * z y - V₁ y) * Θ y|
        = ‖∫ y in H, (a * z y - V₁ y) * Θ y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in H, (|a| * M + K₁) * (k y + k (σ y)) :=
          norm_integral_le_of_norm_le hg.integrableOn
            ((ae_restrict_iff' hHm).2 (Eventually.of_forall hle))
      _ ≤ ∫ y, (|a| * M + K₁) * (k y + k (σ y)) :=
          setIntegral_le_integral hg (Eventually.of_forall fun y ↦
            mul_nonneg (by positivity) (add_nonneg (hηnn _) (hηnn _)))
      _ = 2 * (|a| * M + K₁) := by
          rw [integral_const_mul, integral_add hkint hkσint, hkeq, hkσeq]
          ring
  set I := ∫ y, ‖fderiv ℝ η y‖
  have hDη : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hDint : Integrable fun y ↦ ‖fderiv ℝ η y‖ :=
    (hDη.integrable_of_hasCompactSupport (hηcs.fderiv (𝕜 := ℝ))).norm
  have hD1 : Integrable fun y ↦ ‖fderiv ℝ η (x - y)‖ := hDint.comp_sub_left x
  have hD2 : Integrable fun y ↦ ‖fderiv ℝ η (x - σ y)‖ :=
    (hσp.integrable_comp_emb hσe).2 hD1
  have hD1eq : ∫ y, ‖fderiv ℝ η (x - y)‖ = I :=
    integral_sub_left_eq_self (fun y ↦ ‖fderiv ℝ η y‖) volume x
  have hD2eq : ∫ y, ‖fderiv ℝ η (x - σ y)‖ = I := by
    rw [hσp.integral_comp hσe (fun y ↦ ‖fderiv ℝ η (x - y)‖), hD1eq]
  have hDΘ : ∀ y, |fderiv ℝ Θ y b| ≤ ‖fderiv ℝ η (x - y)‖ + ‖fderiv ℝ η (x - σ y)‖ := by
    intro y
    have e := abs_fderiv_kernel_apply_le (hη.of_le (by exact_mod_cast le_top)) x y b
    have hb := h.norm_le_one
    have e3 : (‖fderiv ℝ η (x - y)‖ + ‖fderiv ℝ η (x - σ y)‖) * ‖b‖ ≤
        ‖fderiv ℝ η (x - y)‖ + ‖fderiv ℝ η (x - σ y)‖ :=
      mul_le_of_le_one_right (by positivity) hb
    exact e.trans e3
  have hb2 : |∫ y in H, z y * fderiv ℝ Θ y b| ≤ 2 * M * I := by
    have hg : Integrable fun y ↦ M * (‖fderiv ℝ η (x - y)‖ + ‖fderiv ℝ η (x - σ y)‖) :=
      (hD1.add hD2).const_mul _
    have hle : ∀ y ∈ H, ‖z y * fderiv ℝ Θ y b‖ ≤
        M * (‖fderiv ℝ η (x - y)‖ + ‖fderiv ℝ η (x - σ y)‖) := by
      intro y hy
      by_cases hy1 : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (h.abs_le y hy1 hy) (hDΘ y) (abs_nonneg _) hM
      · rw [fderiv_of_notMem_tsupport ℝ fun h' ↦ hy1 (hΘU h')]
        simp only [zero_apply, mul_zero, norm_zero]
        positivity
    calc |∫ y in H, z y * fderiv ℝ Θ y b|
        = ‖∫ y in H, z y * fderiv ℝ Θ y b‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in H, M * (‖fderiv ℝ η (x - y)‖ + ‖fderiv ℝ η (x - σ y)‖) :=
          norm_integral_le_of_norm_le hg.integrableOn
            ((ae_restrict_iff' hHm).2 (Eventually.of_forall hle))
      _ ≤ ∫ y, M * (‖fderiv ℝ η (x - y)‖ + ‖fderiv ℝ η (x - σ y)‖) :=
          setIntegral_le_integral hg (Eventually.of_forall fun y ↦ by positivity)
      _ = 2 * M * I := by
          rw [integral_const_mul, integral_add hD1 hD2, hD1eq, hD2eq]
          ring
  rw [hWx, hsplit, hibp]
  calc |(∫ y in H, (a * z y - V₁ y) * Θ y) + -∫ y in H, z y * fderiv ℝ Θ y b|
      ≤ |∫ y in H, (a * z y - V₁ y) * Θ y| + |-∫ y in H, z y * fderiv ℝ Θ y b| :=
        abs_add_le _ _
    _ ≤ 2 * (|a| * M + K₁) + 2 * M * I := by
        rw [abs_neg]
        exact add_le_add hb1 hb2

/-- **The sup bound for the reflected remainder, without the gradient.** There is a constant
`C`, depending only on the dimension, such that under `RemainderHypotheses` the odd extension
`Ṽ₂` of the remainder `V₂ = a z + b · Dz - V₁` satisfies
`|Ṽ₂(x)| ≤ C (|a| M + M + K₁)` for all `x ∈ B_{5/8}`. -/
theorem exists_abs_oddExtension_obliqueRemainder_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z V₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ} {a : ℝ}
      {b : EuclideanSpace ℝ (Fin (m + 1))} {M K₁ : ℝ}, RemainderHypotheses z V₁ G a b M K₁ →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (5 / 8),
        |oddExtension m (obliqueRemainder z V₁ G a b) x| ≤ C * (|a| * M + M + K₁) := by
  obtain ⟨η, hη, hrad, hnn, hts, h1⟩ :=
    exists_contDiff_radial_integral_eq_one (E := EuclideanSpace ℝ (Fin (m + 1)))
      (μ := volume) (r := 1 / 16) (by norm_num)
  set I := ∫ y, ‖fderiv ℝ η y‖
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨2 + 2 * I, by positivity, fun {z V₁ G a b M K₁} h x hx ↦ ?_⟩
  have hb := abs_oddExtension_le_of_bump h hη hrad hnn hts h1 hx
  have hM := h.nonneg_M
  have hK := h.nonneg_K₁
  have e1 : 0 ≤ I * (|a| * M) := by positivity
  have e2 : 0 ≤ I * K₁ := by positivity
  nlinarith

/-- **Interior derivative bounds for the reflected remainder.** There are constants `C j`,
depending only on the dimension and on `j`, such that under `RemainderHypotheses` the odd
extension `Ṽ₂` of the remainder satisfies `‖D^j Ṽ₂(x)‖ ≤ C j (|a| M + M + K₁)` for all
`x ∈ B_{1/2}` and all `j`. -/
theorem exists_norm_iteratedFDeriv_oddExtension_obliqueRemainder_le (m : ℕ) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ {z V₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ} {a : ℝ}
      {b : EuclideanSpace ℝ (Fin (m + 1))} {M K₁ : ℝ}, RemainderHypotheses z V₁ G a b M K₁ →
      ∀ (j : ℕ), ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2),
        ‖iteratedFDeriv ℝ j (oddExtension m (obliqueRemainder z V₁ G a b)) x‖ ≤
          C j * (|a| * M + M + K₁) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_oddExtension_obliqueRemainder_le m
  set n := Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))
  refine ⟨fun j ↦ (2 ^ (n + 1) * n * j / (1 / 8)) ^ j * C, fun j ↦ by positivity,
    fun {z V₁ G a b M K₁} h j x hx ↦ ?_⟩
  have hsub : ball x (1 / 8) ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (5 / 8) :=
    fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball_zero_iff] at hx ⊢
      linarith
  have h' := (h.harmonicOnNhd_oddExtension.mono
    (hsub.trans (ball_subset_ball (by norm_num)))).norm_iteratedFDeriv_le_of_norm_le
    (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hbound h y (hsub hy)) (by norm_num) j
  rw [mul_assoc]
  exact h'

/-- **Interior derivative bounds for the remainder (★).** There are constants `C j`, depending
only on the dimension and on `j`, such that under `RemainderHypotheses` the remainder
`V₂ = a z + b · Dz - V₁` satisfies `‖D^j V₂(x)‖ ≤ C j (|a| M + M + K₁)` for all
`x ∈ B⁺_{1/2}` and all `j`. -/
theorem exists_norm_iteratedFDeriv_obliqueRemainder_le (m : ℕ) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ {z V₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ} {a : ℝ}
      {b : EuclideanSpace ℝ (Fin (m + 1))} {M K₁ : ℝ}, RemainderHypotheses z V₁ G a b M K₁ →
      ∀ (j : ℕ), ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2),
        0 < x (Fin.last m) →
        ‖iteratedFDeriv ℝ j (obliqueRemainder z V₁ G a b) x‖ ≤ C j * (|a| * M + M + K₁) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_oddExtension_obliqueRemainder_le m
  refine ⟨C, hC, fun {z V₁ G a b M K₁} h j x hx hxn ↦ ?_⟩
  have hev : oddExtension m (obliqueRemainder z V₁ G a b) =ᶠ[𝓝 x]
      obliqueRemainder z V₁ G a b := by
    filter_upwards [(isOpen_lt continuous_const continuous_apply_last).mem_nhds hxn] with y hy
    exact oddExtension_of_nonneg (le_of_lt hy)
  rw [← (hev.iteratedFDeriv ℝ j).self_of_nhds]
  exact hbound h j x hx

end ReactionDiffusionLib.ObliqueProblem
