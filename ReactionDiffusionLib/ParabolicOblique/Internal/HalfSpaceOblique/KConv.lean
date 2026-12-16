/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Convolution of `L_p` functions with smooth compactly supported kernels on `ℝ × ℝ^n`

For `Z ∈ L_p(ℝ × ℝ^n)` and a real kernel `k`, `kconv k Z x = ∫ k(x − t) Z(t) dt`
(`kconv_apply`; Mathlib's convolution `Z ⋆ k`). This file proves:
* `kconv_bdd`: `kconv k Z` is bounded, `|kconv k Z| ≤ ‖Z‖_p ‖k‖_{p′}` (Hölder), `1 < p < ⊤`;
* `memLp_kconv`: `kconv k Z ∈ L_p` (Young's inequality `‖Z ⋆ k‖_p ≤ ‖k‖_1 ‖Z‖_p`, proved by
  Hölder and Tonelli), `1 < p < ⊤`;
* `contDiff_kconv`, `fderiv_kconv`: for smooth `k` with compact support, `kconv k Z` is smooth
  and `D_v (kconv k Z) = kconv (D_v k) Z`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

attribute [local instance] volume_isAddHaarMeasure_prod

/-- The bilinear map `(z, r) ↦ r z`. -/
noncomputable abbrev kconvL : ℂ →L[ℝ] ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip

/-- `kconv k Z x = ∫ k(x − t) Z(t) dt`. -/
noncomputable def kconv (k : ℝ × (Fin n → ℝ) → ℝ) (Z : ℝ × (Fin n → ℝ) → ℂ) :
    ℝ × (Fin n → ℝ) → ℂ :=
  convolution Z k kconvL volume

theorem kconv_apply (k : ℝ × (Fin n → ℝ) → ℝ) (Z : ℝ × (Fin n → ℝ) → ℂ)
    (x : ℝ × (Fin n → ℝ)) : kconv k Z x = ∫ t, (k (x - t) : ℂ) * Z t := by
  simp [kconv, convolution_def, Complex.real_smul]

theorem kconv_congr_ae (k : ℝ × (Fin n → ℝ) → ℝ) {Z Z' : ℝ × (Fin n → ℝ) → ℂ}
    (h : Z =ᵐ[volume] Z') : kconv k Z = kconv k Z' := by
  funext x
  rw [kconv_apply, kconv_apply]
  exact integral_congr_ae (h.mono fun t ht => by simp only [ht])

theorem contDiff_kconv {Z : ℝ × (Fin n → ℝ) → ℂ} (hZ : LocallyIntegrable Z volume)
    {k : ℝ × (Fin n → ℝ) → ℝ} (hk : ContDiff ℝ ∞ k) (hks : HasCompactSupport k) :
    ContDiff ℝ ∞ (kconv k Z) :=
  hks.contDiff_convolution_right kconvL hZ hk

/-- `D_v (kconv k Z) = kconv (D_v k) Z`. -/
theorem fderiv_kconv {Z : ℝ × (Fin n → ℝ) → ℂ} (hZ : LocallyIntegrable Z volume)
    {k : ℝ × (Fin n → ℝ) → ℝ} (hk : ContDiff ℝ 1 k) (hks : HasCompactSupport k)
    (x v : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (kconv k Z) x v = kconv (fun a => fderiv ℝ k a v) Z x := by
  have h := hks.hasFDerivAt_convolution_right kconvL hZ hk x
  rw [kconv, h.fderiv, convolution_precompR_apply kconvL hZ (hks.fderiv ℝ)
    (hk.continuous_fderiv one_ne_zero) x v]
  rfl

theorem enorm_ofReal_complex (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

/-- `∫ ‖k(x − t)‖^q dt = ∫ ‖k‖^q`. -/
theorem lintegral_kernel_shift (k : ℝ × (Fin n → ℝ) → ℝ) (x : ℝ × (Fin n → ℝ)) (q : ℝ) :
    ∫⁻ t, ‖k (x - t)‖ₑ ^ q = ∫⁻ t, ‖k t‖ₑ ^ q :=
  lintegral_sub_left_eq_self (fun t => ‖k t‖ₑ ^ q) x

theorem lintegral_rpow_eq_eLpNorm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {f : X → E}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]

theorem lintegral_rpow_lt_top_of_memLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) {f : X → E} (hf : MemLp f p μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ⊤ := by
  rw [lintegral_rpow_eq_eLpNorm hp0 hpt hf.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hf.eLpNorm_ne_top

theorem lintegral_kernel_lt_top' {k : ℝ × (Fin n → ℝ) → ℝ} (hk : Continuous k)
    (hks : HasCompactSupport k) {q : ℝ} (hq : 0 < q) : ∫⁻ t, ‖k t‖ₑ ^ q < ⊤ := by
  have hm : MemLp k (ENNReal.ofReal q) volume := hk.memLp_of_hasCompactSupport hks
  have h := lintegral_rpow_lt_top_of_memLp (by simp [hq]) ENNReal.ofReal_ne_top hm
  rwa [ENNReal.toReal_ofReal hq.le] at h

theorem one_lt_toReal {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) : 1 < p.toReal := by
  have h := ENNReal.toReal_strict_mono hpt hp
  simpa using h

/-- **Boundedness** (Hölder): `|kconv k Z| ≤ ‖Z‖_p ‖k‖_{p′}`. -/
theorem kconv_bdd {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {Z : ℝ × (Fin n → ℝ) → ℂ}
    (hZ : MemLp Z p volume) {k : ℝ × (Fin n → ℝ) → ℝ} (hk : Continuous k)
    (hks : HasCompactSupport k) : ∃ C : ℝ, ∀ x, ‖kconv k Z x‖ ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := one_lt_toReal hp hpt
  have hpq : p.toReal.HolderConjugate p.toReal.conjExponent :=
    Real.HolderConjugate.conjExponent hpr
  have hq0 : 0 < p.toReal.conjExponent := hpq.symm.pos
  set B : ℝ≥0∞ := (∫⁻ t, ‖Z t‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
    (∫⁻ t, ‖k t‖ₑ ^ p.toReal.conjExponent) ^ (1 / p.toReal.conjExponent)
  have hB : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (lintegral_rpow_lt_top_of_memLp hp0 hpt hZ).ne
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (lintegral_kernel_lt_top' hk hks hq0).ne
  refine ⟨B.toReal, fun x => ?_⟩
  have hle : ‖kconv k Z x‖ₑ ≤ B := by
    rw [kconv_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      (f := fun t => ‖Z t‖ₑ) (g := fun t => ‖k (x - t)‖ₑ) hZ.aestronglyMeasurable.eNorm
      ((hk.comp (continuous_const.sub continuous_id)).measurable.eNorm.aemeasurable)
    rw [lintegral_kernel_shift] at hh
    refine le_trans (le_of_eq ?_) hh
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply, eNorm_mul, enorm_ofReal_complex]
    exact mul_comm _ _
  have h := ENNReal.toReal_mono hB hle
  simpa using h

/-- **Young's inequality** `kconv k Z ∈ L_p` for `Z ∈ L_p`, `k` smooth with compact support. -/
theorem memLp_kconv {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {Z : ℝ × (Fin n → ℝ) → ℂ}
    (hZ : MemLp Z p volume) {k : ℝ × (Fin n → ℝ) → ℝ} (hk : ContDiff ℝ ∞ k)
    (hks : HasCompactSupport k) : MemLp (kconv k Z) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := one_lt_toReal hp hpt
  have hpq : p.toReal.HolderConjugate p.toReal.conjExponent :=
    Real.HolderConjugate.conjExponent hpr
  set pr := p.toReal
  set qr := p.toReal.conjExponent
  have hp0' : 0 < pr := by linarith
  have hq0 : 0 < qr := hpq.symm.pos
  -- a strongly measurable representative
  set Z' := hZ.aestronglyMeasurable.mk Z
  have hZ'm : StronglyMeasurable Z' := hZ.aestronglyMeasurable.stronglyMeasurable_mk
  have hZ' : MemLp Z' p volume := hZ.ae_eq hZ.aestronglyMeasurable.ae_eq_mk
  rw [kconv_congr_ae k hZ.aestronglyMeasurable.ae_eq_mk]
  have hcont : Continuous (kconv k Z') :=
    (contDiff_kconv (hZ'.locallyIntegrable hp.le) hk hks).continuous
  set K1 := ∫⁻ t, ‖k t‖ₑ
  have hK1 : K1 < ⊤ := by
    have h := lintegral_kernel_lt_top' hk.continuous hks zero_lt_one
    simpa using h
  -- pointwise bound
  have hpt' : ∀ x, ‖kconv k Z' x‖ₑ ^ pr ≤
      K1 ^ (pr / qr) * ∫⁻ t, ‖k (x - t)‖ₑ * ‖Z' t‖ₑ ^ pr := fun x => by
    have hkm : Measurable fun t => ‖k (x - t)‖ₑ :=
      (hk.continuous.comp (continuous_const.sub continuous_id)).measurable.eNorm
    have h1 : ‖kconv k Z' x‖ₑ ≤ ∫⁻ t, ‖k (x - t)‖ₑ * ‖Z' t‖ₑ := by
      rw [kconv_apply]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun t => ?_
      simp only [eNorm_mul, enorm_ofReal_complex]
    have h2 : ∫⁻ t, ‖k (x - t)‖ₑ * ‖Z' t‖ₑ =
        ∫⁻ t, (‖k (x - t)‖ₑ ^ (1 / qr)) * (‖k (x - t)‖ₑ ^ (1 / pr) * ‖Z' t‖ₑ) := by
      refine lintegral_congr fun t => ?_
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      congr 1
      rw [show 1 / qr + 1 / pr = 1 by rw [add_comm]; simpa using hpq.one_div_add_one_div,
        ENNReal.rpow_one]
    have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
      (f := fun t => ‖k (x - t)‖ₑ ^ (1 / qr))
      (g := fun t => ‖k (x - t)‖ₑ ^ (1 / pr) * ‖Z' t‖ₑ)
      (hkm.pow_const _).aemeasurable
      ((hkm.pow_const _).mul hZ'm.measurable.eNorm).aemeasurable
    have e1 : ∫⁻ t, (‖k (x - t)‖ₑ ^ (1 / qr)) ^ qr = K1 := by
      have hh : ∀ t, (‖k (x - t)‖ₑ ^ (1 / qr)) ^ qr = ‖k (x - t)‖ₑ ^ (1 : ℝ) := fun t => by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne']
      simp_rw [hh]
      rw [lintegral_kernel_shift k x 1]
      simp [K1]
    have e2 : ∫⁻ t, (‖k (x - t)‖ₑ ^ (1 / pr) * ‖Z' t‖ₑ) ^ pr =
        ∫⁻ t, ‖k (x - t)‖ₑ * ‖Z' t‖ₑ ^ pr := by
      refine lintegral_congr fun t => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0'.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0'.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply] at h3
    rw [e1, e2] at h3
    have h4 := (h1.trans (h2 ▸ h3))
    calc ‖kconv k Z' x‖ₑ ^ pr
        ≤ (K1 ^ (1 / qr) * (∫⁻ t, ‖k (x - t)‖ₑ * ‖Z' t‖ₑ ^ pr) ^ (1 / pr)) ^ pr :=
          ENNReal.rpow_le_rpow h4 hp0'.le
      _ = K1 ^ (pr / qr) * ∫⁻ t, ‖k (x - t)‖ₑ * ‖Z' t‖ₑ ^ pr := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0'.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0'.ne', ENNReal.rpow_one]
          congr 2
          field_simp
  -- integrate
  have hjm : Measurable (Function.uncurry fun x t => ‖k (x - t)‖ₑ * ‖Z' t‖ₑ ^ pr) :=
    ((hk.continuous.comp (continuous_fst.sub continuous_snd)).measurable.eNorm).mul
      ((hZ'm.measurable.comp measurable_snd).eNorm.pow_const _)
  have hint : ∫⁻ x, ∫⁻ t, ‖k (x - t)‖ₑ * ‖Z' t‖ₑ ^ pr =
      K1 * ∫⁻ t, ‖Z' t‖ₑ ^ pr := by
    rw [lintegral_lintegral_swap hjm.aemeasurable, ← lintegral_const_mul' _ _ hK1.ne]
    refine lintegral_congr fun t => ?_
    have h := lintegral_sub_right_eq_self (μ := volume) (fun x => ‖k x‖ₑ) t
    rw [lintegral_mul_const' _ _ (by
      exact (ENNReal.rpow_lt_top_of_nonneg hp0'.le eNorm_ne_top).ne), h]
  have hfin : ∫⁻ x, ‖kconv k Z' x‖ₑ ^ pr < ⊤ := by
    calc ∫⁻ x, ‖kconv k Z' x‖ₑ ^ pr
        ≤ ∫⁻ x, K1 ^ (pr / qr) * ∫⁻ t, ‖k (x - t)‖ₑ * ‖Z' t‖ₑ ^ pr := lintegral_mono hpt'
      _ = K1 ^ (pr / qr) * (K1 * ∫⁻ t, ‖Z' t‖ₑ ^ pr) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK1.ne),
            hint]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK1.ne)
          (ENNReal.mul_lt_top hK1 (lintegral_rpow_lt_top_of_memLp hp0 hpt hZ'))
  have hm := hcont.aestronglyMeasurable (μ := (volume : Measure (ℝ × (Fin n → ℝ))))
  change eLpNorm (kconv k Z') p volume < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
