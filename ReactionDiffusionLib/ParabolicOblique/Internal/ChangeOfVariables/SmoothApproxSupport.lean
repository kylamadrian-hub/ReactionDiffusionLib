/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.SmoothComp

/-!
# Smooth approximation of `C¹` functions with compact support in an open set

Let `f : ℝ^{d+1} → ℂ` be `C¹` with compact support contained in an open set `U`. Then for every
`δ > 0` there is `ψ ∈ C_c^∞` with `tsupport ψ ⊆ U`, `‖ψ − f‖_{L_p(U)} ≤ δ` and
`‖D_i ψ − D_i f‖_{L_p(U)} ≤ δ` (`exists_smooth_approx_C1_support`), `1 ≤ p < ∞`. Proof:
mollification `ρ_j ⋆ f` with `ρ_j` supported in the ball of radius `2/(j+1)`; the support stays
in the `2/(j+1)`-neighbourhood of `tsupport f`, which lies in `U` for large `j`.

This is what transports the zero boundary class `W̊^{0,1}_p` under `C¹` changes of variables
(the composition of a `C_c^∞(Q)` function with a `C^{1,1}` map is only `C¹`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §7.2 (mollifiers).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal Convolution

variable {d : ℕ}

/-- The mollification vanishes at points at distance `≥ rOut` from the set off which `g`
vanishes. -/
theorem lipApprox_eq_zero_of_far {g : ℝ × (Fin d → ℝ) → ℝ} {K : Set (ℝ × (Fin d → ℝ))}
    (hK : ∀ y, y ∉ K → g y = 0) (j : ℕ) {z : ℝ × (Fin d → ℝ)}
    (hz : ∀ y ∈ K, (approxBump (d := d) j).rOut ≤ dist z y) : lipApprox g j z = 0 := by
  rw [lipApprox_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  simp only [Pi.zero_apply]
  by_cases ht : t ∈ ball (0 : ℝ × (Fin d → ℝ)) (approxBump (d := d) j).rOut
  · have hnot : z - t ∉ K := fun hk => by
      have h1 := hz _ hk
      rw [dist_eq_norm, sub_sub_cancel] at h1
      rw [mem_ball, dist_zero_right] at ht
      linarith
    rw [hK _ hnot, mul_zero]
  · have : (approxBump (d := d) j).normed volume t = 0 := by
      rw [← notMem_support, ContDiffBump.support_normed_eq]; exact ht
    rw [this, zero_mul]

theorem tendsto_rOut_approxBump :
    Tendsto (fun j : ℕ => (approxBump (d := d) j).rOut) atTop (𝓝 0) :=
  tendsto_approxBump_rOut

/-- **Smooth approximation with support control**, along finitely many directions. -/
theorem exists_smooth_approx_C1_support_dir {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {U : Set (ℝ × (Fin d → ℝ))} (hU : IsOpen U) (hfU : tsupport f ⊆ U) {ι : Type*} [Finite ι]
    (w : ι → ℝ × (Fin d → ℝ)) (hw : ∀ a, ‖w a‖ ≤ 1) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ U ∧ eLpNorm (ψ - f) p (volume.restrict U) ≤ δ ∧
      ∀ a, eLpNorm (fun z => fderiv ℝ ψ z (w a) - fderiv ℝ f z (w a)) p
        (volume.restrict U) ≤ δ := by
  have := isAddHaarMeasure_volume_prod (d := d)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set K := tsupport f
  have hK : IsCompact K := hfc
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hfU
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hf0 : ∀ y, y ∉ K → f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hfR : ∀ y, R < ‖y‖ → f y = 0 := fun y hy => hf0 y fun hk => by
    have := hR hk; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hDc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨B₀, hB₀⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨B₁, hB₁⟩ := hDc.bounded_above_of_compact_support (hfc.fderiv (𝕜 := ℝ))
  set B := max (max B₀ B₁) 0 with hB_def
  have hB0 : 0 ≤ B := le_max_right _ _
  have hfB : ∀ z, ‖f z‖ ≤ B := fun z =>
    (hB₀ z).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hDB : ∀ z, ‖fderiv ℝ f z‖ ≤ B := fun z =>
    (hB₁ z).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hflip : ∀ a b, ‖f a - f b‖ ≤ B * ‖a - b‖ := fun a b =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hfd x) (fun x _ => hDB x)
      (mem_univ _) (mem_univ _)
  -- real and imaginary parts
  set gr : ℝ × (Fin d → ℝ) → ℝ := fun z => (f z).re
  set gi : ℝ × (Fin d → ℝ) → ℝ := fun z => (f z).im
  set Gr : ι → ℝ × (Fin d → ℝ) → ℝ := fun i z => (fderiv ℝ f z (w i)).re
  set Gi : ι → ℝ × (Fin d → ℝ) → ℝ := fun i z => (fderiv ℝ f z (w i)).im
  have hgr : Continuous gr := Complex.continuous_re.comp hf.continuous
  have hgi : Continuous gi := Complex.continuous_im.comp hf.continuous
  have hGr : ∀ i, Continuous (Gr i) := fun i =>
    Complex.continuous_re.comp (hDc.clm_apply continuous_const)
  have hGi : ∀ i, Continuous (Gi i) := fun i =>
    Complex.continuous_im.comp (hDc.clm_apply continuous_const)
  have hline : ∀ i z (h h' : ℝ), ‖f (z + h • w i) - f (z + h' • w i)‖ ≤ B * |h - h'| := by
    intro i z h h'
    refine (hflip _ _).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw i)
  have hlr : ∀ i z (h h' : ℝ), |gr (z + h • w i) - gr (z + h' • w i)| ≤ B * |h - h'| :=
    fun i z h h' => by
      have := Complex.abs_re_le_norm (f (z + h • w i) - f (z + h' • w i))
      rw [Complex.sub_re] at this
      exact this.trans (hline i z h h')
  have hli : ∀ i z (h h' : ℝ), |gi (z + h • w i) - gi (z + h' • w i)| ≤ B * |h - h'| :=
    fun i z h h' => by
      have := Complex.abs_im_le_norm (f (z + h • w i) - f (z + h' • w i))
      rw [Complex.sub_im] at this
      exact this.trans (hline i z h h')
  have hderiv : ∀ i z, HasDerivAt (fun h : ℝ => f (z + h • w i)) (fderiv ℝ f z (w i)) 0 :=
    fun i z => by
      have hl : HasDerivAt (fun h : ℝ => z + h • w i) (w i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add z
      exact (hfd _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hdr : ∀ i z, HasDerivAt (fun h : ℝ => gr (z + h • w i)) (Gr i z) 0 := fun i z =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hderiv i z))
  have hdi : ∀ i z, HasDerivAt (fun h : ℝ => gi (z + h • w i)) (Gi i z) 0 := fun i z =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hderiv i z))
  -- the approximants
  set ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun j z =>
    (lipApprox gr j z : ℂ) + Complex.I * (lipApprox gi j z : ℂ) with hψ_def
  have hsm : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) := fun j =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_lipApprox hgr j)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_lipApprox hgi j)))
  have hsupp : ∀ j, tsupport (ψ j) ⊆ cthickening (approxBump (d := d) j).rOut K := by
    intro j
    refine (closure_mono ?_).trans (closure_thickening_subset_cthickening _ _)
    intro z hz
    rw [mem_thickening_iff]
    by_contra hne
    push Not at hne
    apply hz
    have h1 := lipApprox_eq_zero_of_far (g := gr) (K := K)
      (fun y hy => by simp [gr, hf0 y hy]) j hne
    have h2 := lipApprox_eq_zero_of_far (g := gi) (K := K)
      (fun y hy => by simp [gi, hf0 y hy]) j hne
    simp [hψ_def, h1, h2]
  have hfd' : ∀ j i z, fderiv ℝ (ψ j) z (w i) =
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
    rw [fderiv_lipApprox_dir hgr (hGr i).measurable (w i) hB0 (hlr i)
        (Eventually.of_forall (hdr i)) j z,
      fderiv_lipApprox_dir hgi (hGi i).measurable (w i) hB0 (hli i)
        (Eventually.of_forall (hdi i)) j z]
  -- bounds and supports of the parts
  have hgrB : ∀ z, |gr z| ≤ B := fun z => (Complex.abs_re_le_norm _).trans (hfB z)
  have hgiB : ∀ z, |gi z| ≤ B := fun z => (Complex.abs_im_le_norm _).trans (hfB z)
  have hdirB : ∀ i z, ‖fderiv ℝ f z (w i)‖ ≤ B := fun i z =>
    ((fderiv ℝ f z).le_opNorm _).trans ((mul_le_mul (hDB z) (hw i) (norm_nonneg _)
      hB0).trans (le_of_eq (mul_one B)))
  have hGrB : ∀ i z, |Gr i z| ≤ B := fun i z => (Complex.abs_re_le_norm _).trans (hdirB i z)
  have hGiB : ∀ i z, |Gi i z| ≤ B := fun i z => (Complex.abs_im_le_norm _).trans (hdirB i z)
  have hgrR : ∀ z, R < ‖z‖ → gr z = 0 := fun z hz => by simp [gr, hfR z hz]
  have hgiR : ∀ z, R < ‖z‖ → gi z = 0 := fun z hz => by simp [gi, hfR z hz]
  have hD0 : ∀ z, R < ‖z‖ → fderiv ℝ f z = 0 := fun z hz => fderiv_eq_zero_of_far' hfR hz
  have hGrR : ∀ i z, R < ‖z‖ → Gr i z = 0 := fun i z hz => by simp [Gr, hD0 z hz]
  have hGiR : ∀ i z, R < ‖z‖ → Gi i z = 0 := fun i z hz => by simp [Gi, hD0 z hz]
  have restr : ∀ {F : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun j => eLpNorm (F j) p volume) atTop (𝓝 0) →
      Tendsto (fun j => eLpNorm (F j) p (volume.restrict U)) atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self
  -- convergence of the values
  have hv : Tendsto (fun j => eLpNorm (ψ j - f) p (volume.restrict U)) atTop (𝓝 0) := by
    refine restr ?_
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
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hψ_def]
    conv_rhs => rw [← Complex.re_add_im (f z)]
    ring
  -- convergence of the derivatives
  have hd : ∀ i, Tendsto (fun j => eLpNorm (fun z => fderiv ℝ (ψ j) z (w i) -
      fderiv ℝ f z (w i)) p (volume.restrict U)) atTop (𝓝 0) := by
    intro i
    refine restr ?_
    have h1 := tendsto_eLpNorm_of_ball hp0 hp
      (c := fun j z => ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] Gr i) z - Gr i z)
      (B := B + B) (R := R + 2)
      (fun j => ((approxBump j).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
        (approxBump j).continuous_normed (hGr i).locallyIntegrable).aestronglyMeasurable.sub
        (hGr i).aestronglyMeasurable)
      (fun j z => (abs_sub _ _).trans (add_le_add (abs_conv_le (hGrB i) j z) (hGrB i z)))
      (fun j z hz => by
        rw [conv_eq_zero_of_far (hGrR i) j hz, hGrR i z (by linarith), sub_self])
      (Eventually.of_forall fun z => by
        simpa using (tendsto_conv_of_continuous (hGr i) z).sub_const (Gr i z))
    have h2 := tendsto_eLpNorm_of_ball hp0 hp
      (c := fun j z => ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] Gi i) z - Gi i z)
      (B := B + B) (R := R + 2)
      (fun j => ((approxBump j).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
        (approxBump j).continuous_normed (hGi i).locallyIntegrable).aestronglyMeasurable.sub
        (hGi i).aestronglyMeasurable)
      (fun j z => (abs_sub _ _).trans (add_le_add (abs_conv_le (hGiB i) j z) (hGiB i z)))
      (fun j z hz => by
        rw [conv_eq_zero_of_far (hGiR i) j hz, hGiR i z (by linarith), sub_self])
      (Eventually.of_forall fun z => by
        simpa using (tendsto_conv_of_continuous (hGi i) z).sub_const (Gi i z))
    have h2' := tendsto_eLpNorm_smul_sub_smul (F := 0) (by simpa using h2) Complex.I
    have h3 := tendsto_eLpNorm_add_sub_add (F := 0) (G := 0) (by simpa using h1)
      (by simpa using h2')
    refine h3.congr fun j => ?_
    congr 1
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hfd']
    conv_rhs => rw [← Complex.re_add_im (fderiv ℝ f z (w i))]
    ring
  have hr : ∀ᶠ j in atTop, (approxBump (d := d) j).rOut ≤ ε :=
    (tendsto_order.1 tendsto_rOut_approxBump).2 ε hε |>.mono fun _ h => h.le
  obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := (((ENNReal.tendsto_nhds_zero.1 hv δ hδ).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hd i) δ hδ)).and hr).exists
  have hsub : tsupport (ψ j) ⊆ cthickening ε K :=
    (hsupp j).trans (cthickening_mono hj3 K)
  exact ⟨ψ j, hsm j, hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hεU, hj1, hj2⟩


/-- **Smooth approximation with support control** (space derivatives). -/
theorem exists_smooth_approx_C1_support {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {U : Set (ℝ × (Fin d → ℝ))} (hU : IsOpen U) (hfU : tsupport f ⊆ U) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ U ∧ eLpNorm (ψ - f) p (volume.restrict U) ≤ δ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (0, Pi.single i 1) -
        fderiv ℝ f z (0, Pi.single i 1)) p (volume.restrict U) ≤ δ :=
  exists_smooth_approx_C1_support_dir hp1 hp hf hfc hU hfU dirX norm_dirX_le hδ

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
