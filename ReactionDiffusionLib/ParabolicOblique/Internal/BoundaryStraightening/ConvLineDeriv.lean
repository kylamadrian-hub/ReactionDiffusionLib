/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LipschitzApprox

/-!
# Directional derivatives of mollifications of Lipschitz functions

For `g` continuous and Lipschitz along a direction `w`, with line derivative `G(p)` at almost
every `p`, the mollification `m_j = ρ_j ⋆ g` (`lipApprox`) satisfies
`D m_j(z) w = (ρ_j ⋆ G)(z)` for every `z` (`fderiv_lipApprox_dir`), so `|D m_j(z) w| ≤ sup |G|`
(`abs_conv_le`) and `D m_j w → G` almost everywhere when `G` is bounded and
measurable (`ae_tendsto_conv`), everywhere when `G` is continuous
(`tendsto_conv_of_continuous`). Supports grow by at most `2` (`conv_eq_zero_of_far`).
This is the tool for the `W^{2,∞}`-multipliers of the boundary-straightening argument
(Lemmas R, C, T).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
open scoped ENNReal Convolution

variable {d : ℕ}

/-- `D m_j(z) w = (ρ_j ⋆ G)(z)`, for `g` Lipschitz along `w` with a.e. line derivative `G`. -/
theorem fderiv_lipApprox_dir {g G : ℝ × (Fin d → ℝ) → ℝ} (hg : Continuous g)
    (hG : Measurable G) (w : ℝ × (Fin d → ℝ)) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ z (h h' : ℝ), |g (z + h • w) - g (z + h' • w)| ≤ L * |h - h'|)
    (hGd : ∀ᵐ p ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => g (p + h • w)) (G p) 0) (j : ℕ) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (lipApprox g j) z w =
      ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] G) z := by
  have := isAddHaarMeasure_volume_prod (d := d)
  set ρ := (approxBump (d := d) j).normed volume with hρ_def
  have hρc : Continuous ρ := (approxBump j).continuous_normed
  have hρs : HasCompactSupport ρ := (approxBump j).hasCompactSupport_normed
  have hρ0 : ∀ t, 0 ≤ ρ t := (approxBump j).nonneg_normed
  have hshift : ∀ (h : ℝ) (t : ℝ × (Fin d → ℝ)), z + h • w - t = (z - t) + h • w := by
    intro h t; abel
  have h1 : HasDerivAt (fun h : ℝ => lipApprox g j (z + h • w))
      (∫ t, ρ t * G (z - t)) 0 := by
    simp_rw [lipApprox_apply]
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun t => ρ t * L)
      (s := univ) univ_mem ?_ ?_ ?_ ?_ ((approxBump j).integrable_normed.mul_const L) ?_).2
    · exact Eventually.of_forall fun h =>
        (hρc.mul (hg.comp (by fun_prop))).aestronglyMeasurable
    · exact (hρc.mul (hg.comp (by fun_prop))).integrable_of_hasCompactSupport hρs.mul_right
    · exact hρc.aestronglyMeasurable.mul
        (hG.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
      rw [Real.dist_eq, hshift, hshift, ← mul_sub, abs_mul, abs_of_nonneg (hρ0 t),
        Real.coe_nnabs, abs_of_nonneg (mul_nonneg (hρ0 t) hL0), mul_assoc, Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (hL _ _ _) (hρ0 t)
    · have hae := (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hGd
      filter_upwards [hae] with t ht
      have h3 : (fun h : ℝ => ρ t * g (z + h • w - t)) =
          fun h => ρ t * g ((z - t) + h • w) := by
        funext h; rw [hshift]
      rw [h3]
      exact ht.const_mul (ρ t)
  have hline : HasDerivAt (fun h : ℝ => z + h • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hd : DifferentiableAt ℝ (lipApprox g j) (z + (0 : ℝ) • w) := by
    simpa using (contDiff_lipApprox hg j).differentiable (by simp) z
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have := h2.unique h1
  simp only [zero_smul, add_zero] at this
  rw [this]
  simp [convolution_def, lsmul_apply, smul_eq_mul]

theorem abs_conv_le {G : ℝ × (Fin d → ℝ) → ℝ} {B : ℝ} (hB : ∀ z, |G z| ≤ B) (j : ℕ)
    (z : ℝ × (Fin d → ℝ)) :
    |((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] G) z| ≤ B := by
  have := isAddHaarMeasure_volume_prod (d := d)
  set ρ := (approxBump (d := d) j).normed volume
  rw [convolution_def, ← Real.norm_eq_abs]
  calc ‖∫ t, (lsmul ℝ ℝ) (ρ t) (G (z - t))‖ ≤ ∫ t, ρ t * B :=
        norm_integral_le_of_norm_le ((approxBump j).integrable_normed.mul_const B)
          (Eventually.of_forall fun t => by
            rw [lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ((approxBump j).nonneg_normed t)]
            exact mul_le_mul_of_nonneg_left (hB _) ((approxBump j).nonneg_normed t))
    _ = B := by rw [integral_mul_const, (approxBump j).integral_normed, one_mul]

theorem ae_tendsto_conv {G : ℝ × (Fin d → ℝ) → ℝ} (hG : Measurable G) {B : ℝ}
    (hB : ∀ z, |G z| ≤ B) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      Tendsto (fun j => ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] G) z) atTop
        (𝓝 (G z)) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  have hloc : LocallyIntegrable G volume :=
    (memLp_top_of_bound hG.aestronglyMeasurable B (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hB z)).locallyIntegrable le_top
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    tendsto_approxBump_rOut (Eventually.of_forall approxBump_rOut_le) hloc

theorem tendsto_conv_of_continuous {G : ℝ × (Fin d → ℝ) → ℝ} (hG : Continuous G)
    (z : ℝ × (Fin d → ℝ)) :
    Tendsto (fun j => ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] G) z) atTop
      (𝓝 (G z)) := by
  have := isAddHaarMeasure_volume_prod (d := d)
  exact ContDiffBump.convolution_tendsto_right_of_continuous tendsto_approxBump_rOut hG z

/-- Supports grow by at most `2`. -/
theorem conv_eq_zero_of_far {G : ℝ × (Fin d → ℝ) → ℝ} {R : ℝ}
    (hG : ∀ z, R < ‖z‖ → G z = 0) (j : ℕ) {z : ℝ × (Fin d → ℝ)} (hz : R + 2 < ‖z‖) :
    ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] G) z = 0 := by
  rw [convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  simp only [lsmul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases ht : t ∈ ball (0 : ℝ × (Fin d → ℝ)) (approxBump (d := d) j).rOut
  · have hr : (approxBump (d := d) j).rOut ≤ 2 := by
      simp only [approxBump]
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    rw [mem_ball, dist_zero_right] at ht
    have : R < ‖z - t‖ := by
      have := norm_sub_norm_le z t
      linarith
    rw [hG _ this, mul_zero]
  · have : (approxBump (d := d) j).normed volume t = 0 := by
      rw [← notMem_support, ContDiffBump.support_normed_eq]; exact ht
    rw [this, zero_mul]

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
