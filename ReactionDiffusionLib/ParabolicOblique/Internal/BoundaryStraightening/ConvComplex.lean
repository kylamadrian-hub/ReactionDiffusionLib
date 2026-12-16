/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.HestenesExt

/-!
# Complex mollification and Lipschitz bounds along flat directions

Density step of the boundary-straightening argument (second order).
* `cconv G j = ρ_j ⋆ Re G + i ρ_j ⋆ Im G` (`cconv`): smooth for continuous `G`
  (`contDiff_cconv`); `D_w (cconv g j) = cconv G j` when `g` is continuous, Lipschitz along `w`,
  with line derivative `G` a.e. (`fderiv_cconv`); `cconv G j → G` in `L_p` for bounded measurable
  `G` vanishing outside a ball (`tendsto_cconv`); supports grow by at most `2`
  (`cconv_eq_zero_of_far`).
* `lip_closure_flat`: Lipschitz along a direction parallel to `{x_k = 0}` on `Q̄`, from a bound on
  the derivative in `Q`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Function ContinuousLinearMap Metric
  ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal Convolution

variable {d : ℕ}

/-- `ρ_j ⋆ Re G + i ρ_j ⋆ Im G`. -/
noncomputable def cconv (G : ℝ × (Fin d → ℝ) → ℂ) (j : ℕ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] fun z => (G z).re) z : ℂ) +
    Complex.I * (((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] fun z => (G z).im) z : ℂ)

theorem cconv_eq (G : ℝ × (Fin d → ℝ) → ℂ) (j : ℕ) :
    cconv G j = fun z => (lipApprox (fun z => (G z).re) j z : ℂ) +
      Complex.I * (lipApprox (fun z => (G z).im) j z : ℂ) := rfl

theorem contDiff_cconv {G : ℝ × (Fin d → ℝ) → ℂ} (hG : Continuous G) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cconv G j) := by
  rw [cconv_eq]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_lipApprox (Complex.continuous_re.comp hG) j)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_lipApprox (Complex.continuous_im.comp hG) j)))

theorem cconv_eq_zero_of_far {G : ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}
    (hG : ∀ z, R < ‖z‖ → G z = 0) (j : ℕ) {z : ℝ × (Fin d → ℝ)} (hz : R + 2 < ‖z‖) :
    cconv G j z = 0 := by
  simp only [cconv]
  rw [conv_eq_zero_of_far (G := fun z => (G z).re) (fun z hz => by simp [hG z hz]) j hz,
    conv_eq_zero_of_far (G := fun z => (G z).im) (fun z hz => by simp [hG z hz]) j hz]
  simp

/-- `D_w (cconv g j) = cconv G j`. -/
theorem fderiv_cconv {g G : ℝ × (Fin d → ℝ) → ℂ} (hg : Continuous g) (hG : Measurable G)
    (w : ℝ × (Fin d → ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ z (h h' : ℝ), ‖g (z + h • w) - g (z + h' • w)‖ ≤ B * |h - h'|)
    (hd : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => g (z + h • w)) (G z) 0) (j : ℕ) (z : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (cconv g j) z w = cconv G j z := by
  have hgr : Continuous fun z => (g z).re := Complex.continuous_re.comp hg
  have hgi : Continuous fun z => (g z).im := Complex.continuous_im.comp hg
  have h1 := ((contDiff_lipApprox hgr j).differentiable (by simp) z).hasFDerivAt
  have h2 := ((contDiff_lipApprox hgi j).differentiable (by simp) z).hasFDerivAt
  have h3 := ((Complex.ofRealCLM.hasFDerivAt).comp z h1).add
    (((Complex.ofRealCLM.hasFDerivAt).comp z h2).const_mul Complex.I)
  have e : cconv g j = (⇑Complex.ofRealCLM ∘ lipApprox (fun z => (g z).re) j +
      fun y => Complex.I * (⇑Complex.ofRealCLM ∘ lipApprox (fun z => (g z).im) j) y) := rfl
  rw [e, h3.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    Complex.ofRealCLM_apply]
  rw [fderiv_lipApprox_dir hgr (Complex.measurable_re.comp hG) w hB
      (fun z h h' => by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hL z h h'))
      (by filter_upwards [hd] with z hz
          exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hz) j z,
    fderiv_lipApprox_dir hgi (Complex.measurable_im.comp hG) w hB
      (fun z h h' => by
        rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (hL z h h'))
      (by filter_upwards [hd] with z hz
          exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hz) j z]
  rfl

/-- `cconv G j → G` in `L_p`. -/
theorem tendsto_cconv {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {G : ℝ × (Fin d → ℝ) → ℂ}
    (hG : Measurable G) {B R : ℝ} (hB : ∀ z, ‖G z‖ ≤ B) (hR : ∀ z, R < ‖z‖ → G z = 0) :
    Tendsto (fun j => eLpNorm (cconv G j - G) p volume) atTop (𝓝 0) := by
  have hGr : Measurable fun z => (G z).re := Complex.measurable_re.comp hG
  have hGi : Measurable fun z => (G z).im := Complex.measurable_im.comp hG
  have hBr : ∀ z, |(G z).re| ≤ B := fun z => (Complex.abs_re_le_norm _).trans (hB z)
  have hBi : ∀ z, |(G z).im| ≤ B := fun z => (Complex.abs_im_le_norm _).trans (hB z)
  have hloc : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, Measurable f → (∀ z, |f z| ≤ B) →
      LocallyIntegrable f volume := fun hf hfB =>
    (memLp_top_of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hfB z)).locallyIntegrable le_top
  have hcm : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, Measurable f → (∀ z, |f z| ≤ B) → ∀ j,
      Continuous ((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] f) := fun hf hfB j => by
    have := isAddHaarMeasure_volume_prod (d := d)
    exact (approxBump j).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      (approxBump j).continuous_normed (hloc hf hfB)
  have T : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, Measurable f → (∀ z, |f z| ≤ B) →
      (∀ z, R < ‖z‖ → f z = 0) → Tendsto (fun j => eLpNorm (fun z =>
        ((((approxBump j).normed volume ⋆[lsmul ℝ ℝ, volume] f) z - f z : ℝ) : ℂ)) p volume)
        atTop (𝓝 0) := fun {f} hf hfB hfR =>
    tendsto_eLpNorm_of_ball hp0 hp (B := B + B) (R := R + 2)
      (fun j => ((hcm hf hfB j).aestronglyMeasurable.sub hf.aestronglyMeasurable))
      (fun j z => (abs_sub _ _).trans (add_le_add (abs_conv_le hfB j z) (hfB z)))
      (fun j z hz => by rw [conv_eq_zero_of_far hfR j hz, hfR z (by linarith), sub_self])
      (by filter_upwards [ae_tendsto_conv hf hfB] with z hz; simpa using hz.sub_const (f z))
  have h1 := T hGr hBr (fun z hz => by simp [hR z hz])
  have h2' := T hGi hBi (fun z hz => by simp [hR z hz])
  have h2 := tendsto_eLpNorm_smul_sub_smul (F := 0) (by simpa using h2') Complex.I
  have h3 := tendsto_eLpNorm_add_sub_add (F := 0) (G := 0) (by simpa using h1)
    (by simpa using h2)
  refine h3.congr fun j => ?_
  congr 1
  funext z
  simp only [cconv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  apply Complex.ext <;> simp

/-- **Lipschitz along a flat direction on `Q̄`.** -/
theorem lip_closure_flat {F W G : ℝ × (Fin d → ℝ) → ℂ} {k : Fin d} {B : ℝ}
    {w : ℝ × (Fin d → ℝ)} (hw : w.2 k = 0)
    (hW : ContinuousOn W (closure (halfCyl k))) (hWF : EqOn W F (halfCyl k))
    (hd : ∀ z ∈ halfCyl k, HasDerivAt (fun h : ℝ => F (z + h • w)) (G z) 0)
    (hB : ∀ z ∈ halfCyl k, ‖G z‖ ≤ B) (z₀ : ℝ × (Fin d → ℝ)) (hz₀ : 0 ≤ z₀.2 k) (a b : ℝ) :
    ‖W (z₀ + a • w) - W (z₀ + b • w)‖ ≤ B * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]; exact this b a (le_of_not_ge hab)
  have hin : ∀ t : ℝ, 0 < t → ∀ s : ℝ, z₀ + t • dirX k + s • w ∈ halfCyl k := by
    intro t ht s
    rw [mem_halfCyl_iff]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw,
      mul_zero, add_zero]
    have : (dirX k : ℝ × (Fin d → ℝ)).2 k = 1 := by simp [dirX]
    rw [this]; linarith
  have hbound : ∀ t : ℝ, 0 < t →
      ‖W (z₀ + t • dirX k + a • w) - W (z₀ + t • dirX k + b • w)‖ ≤ B * |a - b| := by
    intro t ht
    set q := z₀ + t • dirX k
    have hderq : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s : ℝ => F (q + s • w))
        (G (q + s • w)) (Icc a b) s := by
      intro s _
      have h1 := hd _ (hin t ht s)
      have h2 : HasDerivAt (fun h : ℝ => F (q + s • w + h • w)) (G (q + s • w)) (s - s) := by
        rwa [sub_self]
      have h3 := h2.comp_sub_const s s
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).hasDerivWithinAt
      change F (q + r • w) = F (q + s • w + (r - s) • w)
      rw [add_assoc q, ← add_smul, add_sub_cancel]
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderq
      (fun s _ => hB _ (hin t ht s)) b ⟨hab, le_rfl⟩
    rw [hWF (hin t ht a), hWF (hin t ht b), norm_sub_rev, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact hmvt
  have hlim : ∀ s : ℝ, Tendsto (fun t : ℝ => W (z₀ + t • dirX k + s • w)) (𝓝[>] (0 : ℝ))
      (𝓝 (W (z₀ + s • w))) := by
    intro s
    have hmem : z₀ + s • w ∈ closure (halfCyl k) := mem_closure_halfCyl (by simp [hw, hz₀])
    have hc : Continuous fun t : ℝ => z₀ + t • dirX k + s • w := by fun_prop
    have h0 := hc.tendsto 0
    simp only [zero_smul, add_zero] at h0
    refine (hW _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
      ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht using subset_closure (hin t ht s)
  refine le_of_tendsto ((hlim a).sub (hlim b)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hbound t ht

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
