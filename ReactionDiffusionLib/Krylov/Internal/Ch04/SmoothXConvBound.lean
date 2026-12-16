/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.SmoothXConv
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique

/-!
# Bounds for the mollification in `x`

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105).

* `lintegral_xconv_le`: `∫_s^t |ψ *_x F(τ, x)| dτ ≤ (t − s)^{1/2} ‖ψ‖_{L_2} ‖F‖_{L_2}`
  (Cauchy–Schwarz on `ℝ^{d+1}`);
* `enorm_xconv_le`: the uniform bound
  `|ψ *_x F| ≤ ‖ψ‖_{L_2} (‖F‖_{L_2} + ‖F_t‖_{L_2})` for `F ∈ C_0^∞(ℝ^{d+1})`;
* `lintegral_xconv_sq_le`: Young's inequality `‖ρ *_x F‖_{L_2(A × ℝ^d)} ≤ ‖F‖_{L_2(A × ℝ^d)}`
  for a probability density `ρ`;
* `exists_xconv_near`: `ρ *_x F → F` uniformly as the support of `ρ` shrinks.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

theorem volume_eq_prod' :
    (volume : Measure (ℝ × (Fin d → ℝ))) = (volume : Measure ℝ).prod volume := rfl

/-- `|ψ *_x F(τ, x)| ≤ ∫ |ψ(x − y)| |F(τ, y)| dy`. -/
theorem enorm_xconv_le_lintegral (ψ : (Fin d → ℝ) → ℝ) (F : ℝ × (Fin d → ℝ) → ℂ) (τ : ℝ)
    (x : Fin d → ℝ) :
    ‖xconv ψ F (τ, x)‖ₑ ≤ ∫⁻ y, ‖ψ (x - y)‖ₑ * ‖F (τ, y)‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  rw [← lintegral_sub_left_eq_self (fun y => ‖ψ y • F ((τ, x) - ((0 : ℝ), y))‖ₑ) x]
  congr 1
  funext y
  rw [eNorm_smul, sub_zero_prod, sub_sub_cancel]

/-- Cauchy–Schwarz for the `x`-convolution integrated over a time interval. -/
theorem lintegral_xconv_le {ψ : (Fin d → ℝ) → ℝ} (hψ : Continuous ψ)
    {F : ℝ × (Fin d → ℝ) → ℂ} (hF : Continuous F) (x : Fin d → ℝ) (s t : ℝ) :
    ∫⁻ τ in Icc s t, ‖xconv ψ F (τ, x)‖ₑ ≤
      ENNReal.ofReal (t - s) ^ (1 / 2 : ℝ) * eLpNorm ψ 2 volume * eLpNorm F 2 volume := by
  set k : ℝ × (Fin d → ℝ) → ℝ≥0∞ :=
    fun p => (Icc s t).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * ‖ψ (x - p.2)‖ₑ
  have hkm : Measurable k := by
    refine Measurable.mul ((measurable_const.indicator measurableSet_Icc).comp measurable_fst) ?_
    exact (hψ.comp (by fun_prop)).measurable.eNorm
  have hFm : Measurable fun p => ‖F p‖ₑ := hF.measurable.eNorm
  have h1 : ∫⁻ τ in Icc s t, ‖xconv ψ F (τ, x)‖ₑ ≤ ∫⁻ p, k p * ‖F p‖ₑ := by
    have hm : Measurable fun p => k p * ‖F p‖ₑ := hkm.mul hFm
    rw [volume_eq_prod', lintegral_prod _ hm.aemeasurable,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun τ => ?_
    by_cases hτ : τ ∈ Icc s t
    · simp only [indicator_of_mem hτ, k, one_mul]
      exact enorm_xconv_le_lintegral ψ F τ x
    · simp [indicator_of_notMem hτ, k]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hkm.aemeasurable hFm.aemeasurable
  have hk2 : ∫⁻ p, k p ^ (2 : ℝ) = ENNReal.ofReal (t - s) * ∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) := by
    have hkm2 : Measurable fun p => k p ^ (2 : ℝ) := hkm.pow_const _
    rw [volume_eq_prod', lintegral_prod _ hkm2.aemeasurable]
    have hin : ∀ τ, ∫⁻ y, k (τ, y) ^ (2 : ℝ) =
        (Icc s t).indicator (fun _ => ∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ)) τ := by
      intro τ
      by_cases hτ : τ ∈ Icc s t
      · simp only [k, indicator_of_mem hτ, one_mul]
        exact lintegral_sub_left_eq_self (fun y => ‖ψ y‖ₑ ^ (2 : ℝ)) x
      · simp [k, indicator_of_notMem hτ]
    simp_rw [hin]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]
  have hF2 : eLpNorm F 2 volume = (∫⁻ p, ‖F p‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF.aestronglyMeasurable]
    norm_num
  have hψ2 : eLpNorm ψ 2 volume = (∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hψ.aestronglyMeasurable]
    norm_num
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [hk2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hF2, hψ2]

/-- **Uniform bound**: `|ψ *_x F| ≤ ‖ψ‖_{L_2} (‖F‖_{L_2} + ‖F_t‖_{L_2})`. -/
theorem enorm_xconv_le {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (z : ℝ × (Fin d → ℝ)) :
    ‖xconv ψ F z‖ₑ ≤ eLpNorm ψ 2 volume * (eLpNorm F 2 volume + eLpNorm (dd dirT F) 2 volume) := by
  obtain ⟨t, x⟩ := z
  set g : ℝ → ℂ := fun τ => xconv ψ F (τ, x)
  set g' : ℝ → ℂ := fun τ => xconv ψ (dd dirT F) (τ, x)
  have hFt : IsTestC (dd dirT F) := hF.fderiv_apply dirT
  have hg' : Continuous g' := (continuous_xconv hψ hFt).comp (by fun_prop)
  have hder : ∀ τ, HasDerivAt g (g' τ) τ := by
    intro τ
    have := hasDerivAt_dd_time (differentiable_xconv hψ hF) x τ
    rwa [dd_xconv hψ hF] at this
  set B := ∫⁻ τ in Icc t (t + 1), ‖g' τ‖ₑ
  have hpt : ∀ s ∈ Icc t (t + 1), ‖g t‖ₑ ≤ ‖g s‖ₑ + B := by
    intro s hs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := s)
      (fun τ _ => hder τ) (hg'.intervalIntegrable _ _)
    have : g t = g s - ∫ τ in t..s, g' τ := by rw [hftc]; ring
    rw [this]
    refine (eNorm_sub_le).trans (add_le_add le_rfl ?_)
    rw [intervalIntegral.integral_of_le hs.1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    exact lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2))
  have hvol : volume (Icc t (t + 1)) = 1 := by simp [Real.volume_Icc]
  have hint : ‖g t‖ₑ ≤ (∫⁻ s in Icc t (t + 1), ‖g s‖ₑ) + B := by
    calc ‖g t‖ₑ = ∫⁻ _ in Icc t (t + 1), ‖g t‖ₑ := by rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ s in Icc t (t + 1), (‖g s‖ₑ + B) :=
          setLIntegral_mono' measurableSet_Icc fun s hs => hpt s hs
      _ = (∫⁻ s in Icc t (t + 1), ‖g s‖ₑ) + B := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol, mul_one]
  have h1 := lintegral_xconv_le hψ.continuous hF.continuous x t (t + 1)
  have h2 := lintegral_xconv_le hψ.continuous hFt.continuous x t (t + 1)
  simp only [add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at h1 h2
  rw [mul_add]
  refine hint.trans (add_le_add ?_ ?_)
  · exact h1
  · exact h2

/-- Cauchy–Schwarz for a probability density: `(∫ ρ f)² ≤ ∫ ρ f²`. -/
theorem sq_lintegral_density_le {ρ : (Fin d → ℝ) → ℝ} (hρm : Measurable ρ) (hρ1 : ∫⁻ y,
    ENNReal.ofReal (ρ y) = 1) {f : (Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (ρ y) * f y) ^ 2 ≤ ∫⁻ y, ENNReal.ofReal (ρ y) * f y ^ 2 := by
  set ν : Measure (Fin d → ℝ) := volume.withDensity fun y => ENNReal.ofReal (ρ y)
  have hdm : Measurable fun y => ENNReal.ofReal (ρ y) := hρm.ennreal_ofReal
  have e1 : ∀ g : (Fin d → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂ν = ∫⁻ y, ENNReal.ofReal (ρ y) * g y := fun g hg =>
    lintegral_withDensity_eq_lintegral_mul _ hdm hg
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    hf.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow] at h
  have hν : ∫⁻ _y, (1 : ℝ≥0∞) ∂ν = 1 := by
    rw [e1 _ measurable_const]; simpa using hρ1
  rw [hν, ENNReal.one_rpow, mul_one, e1 f hf] at h
  have h2 : (∫⁻ y, f y ^ (2 : ℝ) ∂ν) = ∫⁻ y, ENNReal.ofReal (ρ y) * f y ^ 2 := by
    rw [e1 _ (hf.pow_const _)]; simp
  rw [h2] at h
  calc (∫⁻ y, ENNReal.ofReal (ρ y) * f y) ^ 2
      ≤ ((∫⁻ y, ENNReal.ofReal (ρ y) * f y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ y, ENNReal.ofReal (ρ y) * f y ^ 2 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Young's inequality** for the mollification in `x` on `A × ℝ^d`. -/
theorem lintegral_xconv_sq_le {ρ : (Fin d → ℝ) → ℝ} (hρ : IsTestX ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) {F : ℝ × (Fin d → ℝ) → ℂ} (hF : Continuous F) {A : Set ℝ}
    (hA : MeasurableSet A) :
    ∫⁻ z in A ×ˢ univ, ‖xconv ρ F z‖ₑ ^ 2 ≤ ∫⁻ z in A ×ˢ univ, ‖F z‖ₑ ^ 2 := by
  have hρm : Measurable ρ := hρ.continuous.measurable
  have hρ1' : ∫⁻ y, ENNReal.ofReal (ρ y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ.integrable (Eventually.of_forall hρ0), hρ1,
      ENNReal.ofReal_one]
  have hS : MeasurableSet (A ×ˢ (univ : Set (Fin d → ℝ))) := hA.prod MeasurableSet.univ
  set H : ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun z => (A ×ˢ univ).indicator (fun z => ‖F z‖ₑ ^ 2) z
  have hHm : Measurable H := (hF.measurable.eNorm.pow_const 2).indicator hS
  have hpt : ∀ z, ‖xconv ρ F z‖ₑ ^ 2 ≤
      ∫⁻ y, ENNReal.ofReal (ρ y) * ‖F (z - ((0 : ℝ), y))‖ₑ ^ 2 := by
    intro z
    have h1 : ‖xconv ρ F z‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (ρ y) * ‖F (z - ((0 : ℝ), y))‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      congr 1; funext y
      rw [eNorm_smul, Real.eNorm_eq_ofReal (hρ0 y)]
    calc ‖xconv ρ F z‖ₑ ^ 2 ≤ (∫⁻ y, ENNReal.ofReal (ρ y) * ‖F (z - ((0 : ℝ), y))‖ₑ) ^ 2 := by
          gcongr
      _ ≤ _ := sq_lintegral_density_le hρm hρ1'
          (hF.comp (by fun_prop)).measurable.eNorm
  have hind : ∀ z y, z ∈ A ×ˢ (univ : Set (Fin d → ℝ)) →
      ‖F (z - ((0 : ℝ), y))‖ₑ ^ 2 = H (z - ((0 : ℝ), y)) := by
    intro z y hz
    have : z - ((0 : ℝ), y) ∈ A ×ˢ (univ : Set (Fin d → ℝ)) := by
      simpa [sub_zero_prod] using hz.1
    simp [H, indicator_of_mem this]
  calc ∫⁻ z in A ×ˢ univ, ‖xconv ρ F z‖ₑ ^ 2
      ≤ ∫⁻ z in A ×ˢ univ, ∫⁻ y, ENNReal.ofReal (ρ y) * H (z - ((0 : ℝ), y)) := by
        refine setLIntegral_mono' hS fun z hz => (hpt z).trans (le_of_eq ?_)
        congr 1; funext y; rw [hind z y hz]
    _ ≤ ∫⁻ z, ∫⁻ y, ENNReal.ofReal (ρ y) * H (z - ((0 : ℝ), y)) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (ρ y) * H (z - ((0 : ℝ), y)) := by
        refine lintegral_lintegral_swap ?_
        exact (hρm.ennreal_ofReal.comp measurable_snd).aemeasurable.mul
          (hHm.comp (by fun_prop)).aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (ρ y) * ∫⁻ z, H z := by
        congr 1; funext y
        rw [lintegral_const_mul (ENNReal.ofReal (ρ y)) (f := fun z => H (z - ((0 : ℝ), y)))
            (hHm.comp (by fun_prop)),
          lintegral_sub_right_eq_self H ((0 : ℝ), y)]
    _ = ∫⁻ z in A ×ˢ univ, ‖F z‖ₑ ^ 2 := by
        rw [lintegral_mul_const _ hρm.ennreal_ofReal, hρ1', one_mul, lintegral_indicator hS]

/-- **Uniform approximation**: `ρ *_x F → F` uniformly as `supp ρ` shrinks, for `F` continuous
with compact support and `ρ ≥ 0` with `∫ ρ = 1`. -/
theorem exists_xconv_near {F : ℝ × (Fin d → ℝ) → ℂ} (hF : Continuous F)
    (hFs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ : (Fin d → ℝ) → ℝ, IsTestX ρ → (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 →
      (∀ y, ρ y ≠ 0 → ‖y‖ < δ) → ∀ z, ‖xconv ρ F z - F z‖ ≤ ε := by
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.1
    (hFs.uniformContinuous_of_continuous hF) ε hε
  refine ⟨δ, hδ, fun ρ hρ hρ0 hρ1 hρs z => ?_⟩
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support hFs
  have hi1 : Integrable fun y => ρ y • F (z - ((0 : ℝ), y)) :=
    integrable_smul_of_bdd hρ (hF.comp (by fun_prop)) fun _ => hC _
  have hi2 : Integrable fun y => ρ y • F z := hρ.integrable.smul_const _
  have heq : xconv ρ F z - F z = ∫ y, ρ y • (F (z - ((0 : ℝ), y)) - F z) := by
    have h1 : ∫ y, ρ y • F z = F z := by rw [integral_smul_const, hρ1, one_smul]
    calc xconv ρ F z - F z = (∫ y, ρ y • F (z - ((0 : ℝ), y))) - ∫ y, ρ y • F z := by
          rw [h1]; rfl
      _ = _ := by rw [← integral_sub hi1 hi2]; simp_rw [smul_sub]
  rw [heq]
  calc ‖∫ y, ρ y • (F (z - ((0 : ℝ), y)) - F z)‖ ≤ ∫ y, ρ y * ε := by
        refine norm_integral_le_of_norm_le (hρ.integrable.mul_const ε)
          (Eventually.of_forall fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hρ0 y)]
        by_cases hy : ρ y = 0
        · simp [hy]
        refine mul_le_mul_of_nonneg_left (le_of_lt ?_) (hρ0 y)
        rw [← dist_eq_norm]
        refine hU ?_
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Prod.norm_def]
        simpa using hρs y hy
    _ = ε := by rw [integral_mul_const, hρ1, one_mul]

end ReactionDiffusionLib.Krylov

end
