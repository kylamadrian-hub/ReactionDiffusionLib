/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.SmoothApprox

/-!
# Smooth approximation along finitely many directions, almost-everywhere line derivatives

The statement of `BoundaryStraightening.exists_smooth_approx_lip` with the space axes replaced by
any finite
family of directions `w a` (in particular `dirT` and `dirX i`): `g = g_r + i g_i` continuous,
vanishing outside a ball, Lipschitz along each `w a` with almost-everywhere line derivatives
`G_r a`, `G_i a` (bounded, measurable, vanishing outside the ball) is approximated in `L_p` by
`C^∞` functions `ψ` with `D ψ (w a) → G_r a + i G_i a` (`exists_smooth_approx_lip_dir`). Used
for compositions with `Ψ(t, x) = (t, Φ(t, x))`, which are only Lipschitz in time.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §7.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal Convolution

variable {d : ℕ}

/-- **Smooth approximation**, along finitely many directions `w a`. -/
theorem exists_smooth_approx_lip_dir {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {gr gi : ℝ × (Fin d → ℝ) → ℝ} {ι : Type*} [Finite ι] (w : ι → ℝ × (Fin d → ℝ))
    {Gr Gi : ι → ℝ × (Fin d → ℝ) → ℝ} {B R : ℝ}
    (hB : 0 ≤ B) (hgr : Continuous gr) (hgi : Continuous gi)
    (hgrR : ∀ z, R < ‖z‖ → gr z = 0) (hgiR : ∀ z, R < ‖z‖ → gi z = 0)
    (hgrB : ∀ z, |gr z| ≤ B) (hgiB : ∀ z, |gi z| ≤ B)
    (hGrm : ∀ i, Measurable (Gr i)) (hGim : ∀ i, Measurable (Gi i))
    (hGrB : ∀ i z, |Gr i z| ≤ B) (hGiB : ∀ i z, |Gi i z| ≤ B)
    (hGrR : ∀ i z, R < ‖z‖ → Gr i z = 0) (hGiR : ∀ i z, R < ‖z‖ → Gi i z = 0)
    (hlr : ∀ i z (h h' : ℝ), |gr (z + h • w i) - gr (z + h' • w i)| ≤ B * |h - h'|)
    (hli : ∀ i z (h h' : ℝ), |gi (z + h • w i) - gi (z + h' • w i)| ≤ B * |h - h'|)
    (hdr : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => gr (z + h • w i)) (Gr i z) 0)
    (hdi : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => gi (z + h • w i)) (Gi i z) 0)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ z, R + 2 < ‖z‖ → ψ z = 0) ∧
      eLpNorm (ψ - fun z => (gr z : ℂ) + Complex.I * gi z) p volume ≤ δ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (w i) - ((Gr i z : ℂ) + Complex.I * Gi i z)) p
        volume ≤ δ := by
  have := isAddHaarMeasure_volume_prod (d := d)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun j z =>
    (lipApprox gr j z : ℂ) + Complex.I * (lipApprox gi j z : ℂ) with hψ_def
  have hsm : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) := fun j =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_lipApprox hgr j)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_lipApprox hgi j)))
  have hR : ∀ j z, R + 2 < ‖z‖ → ψ j z = 0 := fun j z hz => by
    simp [hψ_def, lipApprox, conv_eq_zero_of_far hgrR j hz, conv_eq_zero_of_far hgiR j hz]
  have hfd : ∀ j i z, fderiv ℝ (ψ j) z (w i) =
      (((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] Gr i) z : ℂ) +
        Complex.I * (((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] Gi i) z : ℂ) := by
    intro j i z
    have h1 := ((contDiff_lipApprox hgr j).differentiable (by simp) z).hasFDerivAt
    have h2 := ((contDiff_lipApprox hgi j).differentiable (by simp) z).hasFDerivAt
    have h3 := ((Complex.ofRealCLM.hasFDerivAt).comp z h1).add
      (((Complex.ofRealCLM.hasFDerivAt).comp z h2).const_mul Complex.I)
    have e : ψ j = (⇑Complex.ofRealCLM ∘ lipApprox gr j +
        fun y => Complex.I * (⇑Complex.ofRealCLM ∘ lipApprox gi j) y) := rfl
    rw [e, h3.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply]
    rw [fderiv_lipApprox_dir hgr (hGrm i) (w i) hB (hlr i) (hdr i) j z,
      fderiv_lipApprox_dir hgi (hGim i) (w i) hB (hli i) (hdi i) j z]
  -- convergence of the values
  have hv : Tendsto (fun j => eLpNorm (ψ j - fun z => (gr z : ℂ) + Complex.I * gi z) p volume)
      atTop (𝓝 0) := by
    have h1 := tendsto_eLpNorm_of_ball hp0 hp (c := fun j z => lipApprox gr j z - gr z)
      (B := B + B) (R := R + 2)
      (fun j => ((contDiff_lipApprox hgr j).continuous.sub hgr).aestronglyMeasurable)
      (fun j z => (abs_sub _ _).trans (add_le_add (abs_lipApprox_le hgrB j z) (hgrB z)))
      (fun j z hz => by
        rw [lipApprox, conv_eq_zero_of_far hgrR j hz, hgrR z (by linarith), sub_self])
      (Eventually.of_forall fun z => by
        simpa using (tendsto_lipApprox hgr z).sub_const (gr z))
    have h2 := tendsto_eLpNorm_of_ball hp0 hp (c := fun j z => lipApprox gi j z - gi z)
      (B := B + B) (R := R + 2)
      (fun j => ((contDiff_lipApprox hgi j).continuous.sub hgi).aestronglyMeasurable)
      (fun j z => (abs_sub _ _).trans (add_le_add (abs_lipApprox_le hgiB j z) (hgiB z)))
      (fun j z hz => by
        rw [lipApprox, conv_eq_zero_of_far hgiR j hz, hgiR z (by linarith), sub_self])
      (Eventually.of_forall fun z => by
        simpa using (tendsto_lipApprox hgi z).sub_const (gi z))
    have h2' := tendsto_eLpNorm_smul_sub_smul (F := 0) (by simpa using h2) Complex.I
    have h3 := tendsto_eLpNorm_add_sub_add (F := 0) (G := 0) (by simpa using h1)
      (by simpa using h2')
    refine h3.congr fun j => ?_
    congr 1
    funext z
    simp [hψ_def]
    ring
  -- convergence of the derivatives
  have hd : ∀ i, Tendsto (fun j => eLpNorm (fun z => fderiv ℝ (ψ j) z (w i) -
      ((Gr i z : ℂ) + Complex.I * Gi i z)) p volume) atTop (𝓝 0) := by
    intro i
    have h1 := tendsto_eLpNorm_of_ball hp0 hp
      (c := fun j z => ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] Gr i) z - Gr i z)
      (B := B + B) (R := R + 2)
      (fun j => ((approxBump j).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
        (approxBump j).continuous_normed
        ((memLp_top_of_bound (hGrm i).aestronglyMeasurable B
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hGrB i z))
          |>.locallyIntegrable le_top)).aestronglyMeasurable.sub (hGrm i).aestronglyMeasurable)
      (fun j z => (abs_sub _ _).trans (add_le_add (abs_conv_le (hGrB i) j z) (hGrB i z)))
      (fun j z hz => by
        rw [conv_eq_zero_of_far (hGrR i) j hz, hGrR i z (by linarith), sub_self])
      (by
        filter_upwards [ae_tendsto_conv (hGrm i) (hGrB i)] with z hz
        simpa using hz.sub_const (Gr i z))
    have h2 := tendsto_eLpNorm_of_ball hp0 hp
      (c := fun j z => ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] Gi i) z - Gi i z)
      (B := B + B) (R := R + 2)
      (fun j => ((approxBump j).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
        (approxBump j).continuous_normed
        ((memLp_top_of_bound (hGim i).aestronglyMeasurable B
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hGiB i z))
          |>.locallyIntegrable le_top)).aestronglyMeasurable.sub (hGim i).aestronglyMeasurable)
      (fun j z => (abs_sub _ _).trans (add_le_add (abs_conv_le (hGiB i) j z) (hGiB i z)))
      (fun j z hz => by
        rw [conv_eq_zero_of_far (hGiR i) j hz, hGiR i z (by linarith), sub_self])
      (by
        filter_upwards [ae_tendsto_conv (hGim i) (hGiB i)] with z hz
        simpa using hz.sub_const (Gi i z))
    have h2' := tendsto_eLpNorm_smul_sub_smul (F := 0) (by simpa using h2) Complex.I
    have h3 := tendsto_eLpNorm_add_sub_add (F := 0) (G := 0) (by simpa using h1)
      (by simpa using h2')
    refine h3.congr fun j => ?_
    congr 1
    funext z
    simp [hfd]
    ring
  obtain ⟨j, hj1, hj2⟩ := ((ENNReal.tendsto_nhds_zero.1 hv δ hδ).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hd i) δ hδ)).exists
  exact ⟨ψ j, hsm j, hR j, hj1, hj2⟩

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
