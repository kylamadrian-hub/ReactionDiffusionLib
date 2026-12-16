/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierTime
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The boundary-scale mollifier: the derivative in the scale, (E2) for `D_1`

Boundary-straightening argument (Lemma E, (E2)): the derivative of
`E_φ m(t, ρ, y)` in the scale `ρ` (which is `D_1 = ∂_{x¹}` after `ρ = x¹`). With `N = dim E + 2`
and the parabolic dilation of the kernel
`φ_l(s, z) = l^{-N} φ(s/l², z/l)` (`dilateKernel φ l`), a change of variables gives
`E_φ m(t, l ρ, y) = E_{φ_l} m(t, ρ, y)` (`scaleMollify_mul_scale`), so the scale moves into the
kernel and is differentiated under the integral, without any derivative of `m`:
`∂_ρ E_φ m(t, ρ, y) = ρ⁻¹ E_χ m(t, ρ, y)`, `χ = ∂_l φ_l |_{l = 1}` (`scaleKernel φ`)
(`hasDerivAt_scaleMollify_scale`). Since `E_φ 1 = ∫ φ` does not depend on `ρ`, `∫ χ = 0`
(`integral_scaleKernel`), and the mean-zero bound gives (E2) for `D_1`:
`|∂_ρ E_φ m| ≤ H ρ^{2θ − 1} ∫ |s|^θ |χ| + L ∫ ‖z‖ |χ|` for `ρ > 0`
(`abs_scaleDeriv_scaleMollify_le`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Metric Set Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The parabolic dilation `φ_l(s, z) = l^{-N} φ(s/l², z/l)`, `N = dim E + 2`. -/
noncomputable def dilateKernel (φ : ℝ × E → ℝ) (l : ℝ) (q : ℝ × E) : ℝ :=
  (l ^ (finrank ℝ E + 2))⁻¹ * φ ((l ^ 2)⁻¹ * q.1, l⁻¹ • q.2)

/-- The dilation family as a function of `(l, q)`. -/
noncomputable def dilateFamily (φ : ℝ × E → ℝ) (p : ℝ × (ℝ × E)) : ℝ := dilateKernel φ p.1 p.2

/-- The kernel `χ = ∂_l φ_l |_{l = 1}`. -/
noncomputable def scaleKernel (φ : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  fderiv ℝ (dilateFamily φ) (1, q) (1, 0)

theorem hasCompactSupport_comp_scale {f : ℝ × E → ℝ} (hfc : HasCompactSupport f) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) : HasCompactSupport fun q : ℝ × E => f (a * q.1, b • q.2) :=
  hfc.comp_homeomorph ((Homeomorph.mulLeft₀ a ha).prodCongr (Homeomorph.smulOfNeZero b hb))

/-- `‖q‖ ≤ 3 ‖(q.1/l², q.2/l)‖` for `|l − 1| ≤ 1/4`. -/
theorem norm_le_three_mul_norm_dilate {l : ℝ} (hl : l ∈ closedBall (1 : ℝ) (1 / 4))
    (q : ℝ × E) : ‖q‖ ≤ 3 * ‖(((l ^ 2)⁻¹ * q.1, l⁻¹ • q.2) : ℝ × E)‖ := by
  rw [mem_closedBall, Real.dist_eq, abs_le] at hl
  have hl0 : 0 < l := by linarith
  set p : ℝ × E := ((l ^ 2)⁻¹ * q.1, l⁻¹ • q.2)
  have h1 : ‖q.1‖ = l ^ 2 * ‖p.1‖ := by
    simp only [p, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hl0]
    field_simp
  have h2 : ‖q.2‖ = l * ‖p.2‖ := by
    simp only [p, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl0]
    field_simp
  rw [Prod.norm_def q]
  refine max_le ?_ ?_
  · rw [h1]
    have hl2 : l ^ 2 ≤ 3 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hl2 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le p) (by norm_num))
  · rw [h2]
    have hl3 : l ≤ 3 := by linarith
    exact (mul_le_mul_of_nonneg_right hl3 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le p) (by norm_num))

variable [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- Scaling the first variable: `∫ f(c s, z) = |c⁻¹| ∫ f`. -/
theorem integral_comp_mul_fst {f : ℝ × E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {c : ℝ} (hc : c ≠ 0) : ∫ q : ℝ × E, f (c * q.1, q.2) = |c⁻¹| * ∫ q, f q := by
  have hc1 : HasCompactSupport fun q : ℝ × E => f (c * q.1, q.2) := by
    simpa using hasCompactSupport_comp_scale hfc hc one_ne_zero
  have hc2 : Continuous fun q : ℝ × E => f (c * q.1, q.2) := hf.comp (by fun_prop)
  have h1 : Integrable fun q : ℝ × E => f (c * q.1, q.2) :=
    hc2.integrable_of_hasCompactSupport hc1
  have h2 : Integrable f := hf.integrable_of_hasCompactSupport hfc
  rw [Measure.volume_eq_prod, integral_prod_symm _ h1, integral_prod_symm _ h2,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change ∫ s : ℝ, f (c * s, z) = |c⁻¹| * ∫ s : ℝ, f (s, z)
  rw [Measure.integral_comp_mul_left (fun s => f (s, z)) c, smul_eq_mul]

/-- The parabolic dilation: `∫ f(l² s, l z) = l^{-N} ∫ f` for `l > 0`. -/
theorem integral_comp_parabolicDilate {f : ℝ × E → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {l : ℝ} (hl : 0 < l) :
    ∫ q : ℝ × E, f (l ^ 2 * q.1, l • q.2) = (l ^ (finrank ℝ E + 2))⁻¹ * ∫ q, f q := by
  have : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hG := Measure.integral_comp_smul (volume : Measure (ℝ × E))
    (fun w : ℝ × E => f (l * w.1, w.2)) l
  have h1 : ∫ q : ℝ × E, f (l ^ 2 * q.1, l • q.2) =
      ∫ q : ℝ × E, (fun w : ℝ × E => f (l * w.1, w.2)) (l • q) := by
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show l * (l * q.1) = l ^ 2 * q.1 by ring]
  rw [h1, hG, integral_comp_mul_fst hf hfc hl.ne', finrank_prod, finrank_self, smul_eq_mul,
    abs_of_pos (by positivity), abs_of_pos (by positivity), ← mul_assoc]
  congr 1
  rw [← mul_inv, ← pow_succ]
  ring_nf

variable {θ K L H : ℝ} {m φ : ℝ × E → ℝ}

/-- The scale moves into the kernel: `E_φ m(t, l ρ, y) = E_{φ_l} m(t, ρ, y)` for `l > 0`. -/
theorem scaleMollify_mul_scale (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {l : ℝ} (hl : 0 < l) (t ρ : ℝ) (y : E) :
    scaleMollify φ m t (l * ρ) y = scaleMollify (dilateKernel φ l) m t ρ y := by
  set f : ℝ × E → ℝ :=
    fun q => m (t - ρ ^ 2 * q.1, y - ρ • q.2) * φ ((l ^ 2)⁻¹ * q.1, l⁻¹ • q.2) with hf_def
  have hf : Continuous f := ((hm.continuous hθ).comp (by fun_prop)).mul (hφ.comp (by fun_prop))
  have hfc : HasCompactSupport f :=
    (hasCompactSupport_comp_scale hφc (inv_ne_zero (pow_ne_zero 2 hl.ne'))
      (inv_ne_zero hl.ne')).mul_left
  have key := integral_comp_parabolicDilate hf hfc hl
  have hl2 : l ^ 2 ≠ 0 := by positivity
  rw [scaleMollify, scaleMollify]
  calc ∫ q : ℝ × E, m (t - (l * ρ) ^ 2 * q.1, y - (l * ρ) • q.2) * φ q
      = ∫ q : ℝ × E, f (l ^ 2 * q.1, l • q.2) := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        have e1 : (l ^ 2)⁻¹ * (l ^ 2 * q.1) = q.1 := inv_mul_cancel_left₀ hl2 _
        have e2 : l⁻¹ • l • q.2 = q.2 := inv_smul_smul₀ hl.ne' _
        have e3 : ρ ^ 2 * (l ^ 2 * q.1) = (l * ρ) ^ 2 * q.1 := by ring
        have e4 : ρ • l • q.2 = (l * ρ) • q.2 := by rw [smul_smul, mul_comm]
        simp only [hf_def, e1, e2, e3, e4, Prod.mk.eta]
    _ = _ := by
        rw [key, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [hf_def, dilateKernel]
        ring

section Kernel

omit [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem contDiffOn_dilateFamily {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiffOn ℝ n (dilateFamily φ) {p | p.1 ≠ 0} := by
  refine (isOpen_ne_fun continuous_fst continuous_const).contDiffOn_iff.2 fun p hp => ?_
  have hp : p.1 ≠ 0 := hp
  unfold dilateFamily dilateKernel
  have h1 : ContDiffAt ℝ n (fun p : ℝ × (ℝ × E) => (p.1 ^ (finrank ℝ E + 2))⁻¹) p :=
    (contDiffAt_inv ℝ (pow_ne_zero _ hp)).comp p (contDiffAt_fst.pow _)
  have h2 : ContDiffAt ℝ n (fun p : ℝ × (ℝ × E) => (p.1 ^ 2)⁻¹) p :=
    (contDiffAt_inv ℝ (pow_ne_zero _ hp)).comp p (contDiffAt_fst.pow _)
  have h3 : ContDiffAt ℝ n (fun p : ℝ × (ℝ × E) => p.1⁻¹) p :=
    (contDiffAt_inv ℝ hp).comp p contDiffAt_fst
  have h4 : ContDiffAt ℝ n
      (fun p : ℝ × (ℝ × E) => (((p.1 ^ 2)⁻¹ * p.2.1, p.1⁻¹ • p.2.2) : ℝ × E)) p :=
    (h2.mul contDiffAt_snd.fst).prodMk (h3.smul contDiffAt_snd.snd)
  exact h1.mul (hφ.contDiffAt.comp p h4)

omit [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem hasDerivAt_dilateKernel (hφ : ContDiff ℝ 1 φ) {l : ℝ} (hl : l ≠ 0) (q : ℝ × E) :
    HasDerivAt (fun l => dilateKernel φ l q)
      (fderiv ℝ (dilateFamily φ) (l, q) (1, 0)) l := by
  have hd : DifferentiableAt ℝ (dilateFamily φ) (l, q) :=
    ((contDiffOn_dilateFamily hφ).contDiffAt
      ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hl)).differentiableAt
      one_ne_zero
  have h1 : HasDerivAt (fun l : ℝ => (l, q)) ((1 : ℝ), (0 : ℝ × E)) l :=
    (hasDerivAt_id l).prodMk (hasDerivAt_const l q)
  exact hd.hasFDerivAt.comp_hasDerivAt l h1

omit [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem continuousOn_fderiv_dilateFamily (hφ : ContDiff ℝ 1 φ) :
    ContinuousOn (fderiv ℝ (dilateFamily φ)) {p | p.1 ≠ 0} :=
  (contDiffOn_dilateFamily hφ).continuousOn_fderiv_of_isOpen
    (isOpen_ne_fun continuous_fst continuous_const) le_rfl

omit [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem continuous_scaleKernel (hφ : ContDiff ℝ 1 φ) : Continuous (scaleKernel φ) := by
  have h := (continuousOn_fderiv_dilateFamily hφ).comp_continuous
    (f := fun q : ℝ × E => ((1 : ℝ), q)) (by fun_prop) (fun q => by simp)
  exact h.clm_apply continuous_const

omit [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- Far from the origin the dilation family vanishes for `|l − 1| ≤ 1/4`, and so does its
`l`-derivative. -/
theorem dilateKernel_eq_zero_of_far {R : ℝ} (hR : ∀ q, R < ‖q‖ → φ q = 0) {l : ℝ}
    (hl : l ∈ closedBall (1 : ℝ) (1 / 4)) {q : ℝ × E} (hq : 3 * R < ‖q‖) :
    dilateKernel φ l q = 0 := by
  have := norm_le_three_mul_norm_dilate hl q
  rw [dilateKernel, hR _ (by linarith), mul_zero]

omit [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem fderiv_dilateFamily_eq_zero_of_far (hφ : ContDiff ℝ 1 φ) {R : ℝ}
    (hR : ∀ q, R < ‖q‖ → φ q = 0) {l : ℝ} (hl : l ∈ ball (1 : ℝ) (1 / 4)) {q : ℝ × E}
    (hq : 3 * R < ‖q‖) : fderiv ℝ (dilateFamily φ) (l, q) (1, 0) = 0 := by
  have hl0 : l ≠ 0 := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hl; linarith
  have h0 : HasDerivAt (fun l => dilateKernel φ l q) 0 l := by
    refine (hasDerivAt_const l (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hl] with l' hl'
    exact dilateKernel_eq_zero_of_far hR (ball_subset_closedBall hl') hq
  exact (hasDerivAt_dilateKernel hφ hl0 q).unique h0

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem hasCompactSupport_scaleKernel (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    HasCompactSupport (scaleKernel φ) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_norm_of_hasCompactSupport hφc
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × E) (3 * R)) fun q hq => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hq
  exact fderiv_dilateFamily_eq_zero_of_far hφ hR (mem_ball_self (by norm_num)) hq

end Kernel

/-- The derivative in the scale: `∂_ρ E_φ m(t, ρ, y) = ρ⁻¹ E_χ m(t, ρ, y)` for `ρ > 0`. -/
theorem hasDerivAt_scaleMollify_scale (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    HasDerivAt (fun ρ' => scaleMollify φ m t ρ' y)
      (ρ⁻¹ * scaleMollify (scaleKernel φ) m t ρ y) ρ := by
  set g : ℝ × E → ℝ := fun q => m (t - ρ ^ 2 * q.1, y - ρ • q.2) with hg_def
  have hgc : Continuous g := (hm.continuous hθ).comp (by fun_prop)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hm.abs_le (t, y))
  set F : ℝ → ℝ × E → ℝ := fun l q => g q * dilateKernel φ l q with hF_def
  set F' : ℝ → ℝ × E → ℝ := fun l q => g q * fderiv ℝ (dilateFamily φ) (l, q) (1, 0)
    with hF'_def
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨R, hR0, hR⟩ := exists_eq_zero_of_lt_norm_of_hasCompactSupport hφc
  -- a bound for the derivative of the family on a compact set
  set S : Set (ℝ × (ℝ × E)) := closedBall (1 : ℝ) (1 / 4) ×ˢ closedBall (0 : ℝ × E) (3 * R)
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hSsub : S ⊆ {p | p.1 ≠ 0} := by
    rintro ⟨l, q⟩ ⟨hl, -⟩
    rw [mem_closedBall, Real.dist_eq, abs_le] at hl
    change l ≠ 0
    linarith
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    ((continuousOn_fderiv_dilateFamily hφ).mono hSsub)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (1, 0) ⟨mem_closedBall_self (by norm_num),
    mem_closedBall_self (by positivity)⟩)
  set B : ℝ × E → ℝ := (closedBall (0 : ℝ × E) (3 * R)).indicator fun _ => K * C with hB_def
  have hB : Integrable B :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : ℝ × E)) (r := 3 * R)).ne)
      measurableSet_closedBall
  have hbound : ∀ q, ∀ l ∈ ball (1 : ℝ) (1 / 4), ‖F' l q‖ ≤ B q := by
    intro q l hl
    by_cases hq : q ∈ closedBall (0 : ℝ × E) (3 * R)
    · rw [hB_def, indicator_of_mem hq, Real.norm_eq_abs, abs_mul]
      have h1 : |fderiv ℝ (dilateFamily φ) (l, q) (1, 0)| ≤ C := by
        have h2 := (fderiv ℝ (dilateFamily φ) (l, q)).le_opNorm ((1 : ℝ), (0 : ℝ × E))
        have h3 : ‖(((1 : ℝ), (0 : ℝ × E)) : ℝ × (ℝ × E))‖ = 1 := by
          simp [Prod.norm_def]
        rw [h3, mul_one, Real.norm_eq_abs] at h2
        exact h2.trans (hC _ ⟨ball_subset_closedBall hl, hq⟩)
      exact mul_le_mul (hm.abs_le _) h1 (abs_nonneg _) hK
    · rw [hB_def, indicator_of_notMem hq]
      rw [mem_closedBall, dist_zero_right, not_le] at hq
      simp [hF'_def, fderiv_dilateFamily_eq_zero_of_far hφ hR hl hq]
  have hdiff : ∀ q, ∀ l ∈ ball (1 : ℝ) (1 / 4), HasDerivAt (F · q) (F' l q) l := by
    intro q l hl
    have hl0 : l ≠ 0 := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hl; linarith
    exact (hasDerivAt_dilateKernel hφ hl0 q).const_mul (g q)
  have hFc : ∀ l, l ≠ 0 → Continuous (F l) := fun l hl => hgc.mul
    (continuous_const.mul (hφ.continuous.comp (by fun_prop)))
  have hF'c : Continuous (F' 1) := by
    have h := (continuous_scaleKernel hφ)
    exact hgc.mul h
  have hFmeas : ∀ᶠ l in 𝓝 (1 : ℝ), AEStronglyMeasurable (F l) := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with l hl
    exact (hFc l hl).aestronglyMeasurable
  have hF1 : Integrable (F 1) := by
    refine (hFc 1 one_ne_zero).integrable_of_hasCompactSupport ?_
    have h1 : dilateKernel φ 1 = φ := by funext q; simp [dilateKernel]
    have : HasCompactSupport (dilateKernel φ 1) := by rw [h1]; exact hφc
    exact this.mul_left
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)) hFmeas hF1
    hF'c.aestronglyMeasurable (ae_of_all _ hbound) hB (ae_of_all _ hdiff)).2
  have hval : ∫ q, F' 1 q = scaleMollify (scaleKernel φ) m t ρ y := rfl
  rw [hval] at key
  -- `E_φ m(t, ρ', y) = ∫ F (ρ'/ρ)` near `ρ`
  have hdiv : HasDerivAt (fun ρ' : ℝ => ρ' / ρ) ρ⁻¹ ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ρ).mul_const ρ⁻¹
  have key2 : HasDerivAt (fun ρ' => ∫ q, F (ρ' / ρ) q)
      (scaleMollify (scaleKernel φ) m t ρ y * ρ⁻¹) ρ := by
    have := key
    rw [← div_self hρ.ne'] at this
    exact HasDerivAt.comp (h := fun ρ' : ℝ => ρ' / ρ) ρ this hdiv
  rw [mul_comm]
  refine key2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_lt continuous_const continuous_id |>.mem_nhds hρ] with ρ' hρ'
  have hρ' : (0 : ℝ) < ρ' := hρ'
  have h := scaleMollify_mul_scale hm hθ hφ.continuous hφc (div_pos hρ' hρ) t ρ y
  rw [div_mul_cancel₀ _ hρ.ne'] at h
  rw [h]
  rfl

/-- The kernel `χ` has mean zero. -/
theorem integral_scaleKernel (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ q : ℝ × E, scaleKernel φ q = 0 := by
  have h1 : IsBoundaryCoeff 1 1 0 0 (fun _ : ℝ × E => (1 : ℝ)) :=
    ⟨fun _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  have hd := hasDerivAt_scaleMollify_scale h1 one_pos hφ hφc one_pos 0 (0 : E)
  have hconst : (fun ρ' => scaleMollify φ (fun _ : ℝ × E => (1 : ℝ)) 0 ρ' (0 : E)) =
      fun _ => ∫ q, φ q := by
    funext ρ'; simp [scaleMollify]
  rw [hconst] at hd
  have := hd.unique (hasDerivAt_const _ _)
  simpa [scaleMollify] using this

/-- (E2) for `D_1 = ∂_ρ`: for `ρ > 0`,
`|ρ⁻¹ E_χ m(t, ρ, y)| ≤ H ρ^{2θ − 1} ∫ |s|^θ |χ| + L ∫ ‖z‖ |χ|`. -/
theorem abs_scaleDeriv_scaleMollify_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (y : E) :
    |ρ⁻¹ * scaleMollify (scaleKernel φ) m t ρ y| ≤
      H * ρ ^ (2 * θ - 1) * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q| := by
  have h := abs_scaleMollify_le_of_integral_eq_zero hm hθ (continuous_scaleKernel hφ)
    (hasCompactSupport_scaleKernel hφ hφc) (integral_scaleKernel hφ hφc) t ρ y
  have hpow : (ρ ^ 2) ^ θ = ρ ^ (2 * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
  have hpow' : ρ⁻¹ * ρ ^ (2 * θ) = ρ ^ (2 * θ - 1) := by
    rw [Real.rpow_sub hρ, Real.rpow_one]; field_simp
  rw [abs_mul, abs_of_pos (inv_pos.2 hρ)]
  calc ρ⁻¹ * |scaleMollify (scaleKernel φ) m t ρ y|
      ≤ ρ⁻¹ * (H * (ρ ^ 2) ^ θ * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) +
        L * |ρ| * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q|) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hρ.le)
    _ = _ := by
        rw [abs_of_pos hρ, hpow, ← hpow']
        field_simp

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
