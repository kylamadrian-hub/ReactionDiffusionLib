/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKMol
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Mollification in `x` converges in `L_2(ℝ^{d+1}_T)`

For `g ∈ L_2(ℝ^{d+1}_T)` and kernels `ρ_n ≥ 0` with `∫ ρ_n = 1` supported in balls of radii
`r_n → 0`, `xmol g ρ_n → g` in `L_2(ℝ^{d+1}_T)`. Proof: Cauchy–Schwarz gives
`‖xmol g ρ − g‖² ≤ ∫ ρ(x) ‖g(·, · − x) − g‖² dx`, and translations are continuous in `L_2`
(Mathlib's `Filter.Tendsto.compMeasurePreservingLp`, applied to the extension of `g` by zero).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ}

attribute [local instance] volume_isAddRightInvariant_prod

/-- Continuity of the translations in `x` in `L_2(ℝ^{d+1}_T)`. -/
theorem tendsto_lintegral_xshift_sub {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (halfSpace d T))) :
    Tendsto (fun x : Fin d → ℝ =>
      ∫⁻ z, ‖g (xshift x z) - g z‖ₑ ^ 2 ∂volume.restrict (halfSpace d T)) (𝓝 0) (𝓝 0) := by
  have hΩ := (isOpen_halfSpace d T).measurableSet
  set G := (halfSpace d T).indicator g
  have hG : MemLp G 2 (volume : Measure (ℝ × (Fin d → ℝ))) := by
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]; exact hg
  set F := hG.toLp G
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let gm : (Fin d → ℝ) → C(ℝ × (Fin d → ℝ), ℝ × (Fin d → ℝ)) :=
    fun x => ⟨fun z => z - ((0 : ℝ), x), by fun_prop⟩
  have hgm : ∀ x, MeasurePreserving (gm x) volume volume := fun x =>
    measurePreserving_sub_right volume _
  have hg0 : Lp.compMeasurePreserving (gm 0) (hgm 0) F = F := by
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving F (hgm 0)).trans ?_)
    refine Eventually.of_forall fun z => ?_
    simp [gm, Prod.mk_zero_zero]
  have hlim : Tendsto (fun x => Lp.compMeasurePreserving (gm x) (hgm x) F) (𝓝 0) (𝓝 F) := by
    have h := Filter.Tendsto.compMeasurePreservingLp (μ := volume) (ν := volume)
      (f := fun _ : Fin d → ℝ => F) (f₀ := F) (g := gm) (g₀ := gm 0) tendsto_const_nhds
      ((ContinuousMap.continuous_of_continuous_uncurry gm (by
        simp only [gm, ContinuousMap.coe_mk]; fun_prop)).tendsto 0) hgm (hgm 0) (by norm_num)
    rwa [hg0] at h
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim
  have hsq : Tendsto (fun x => eLpNorm (⇑(Lp.compMeasurePreserving (gm x) (hgm x) F) - ⇑F) 2
      volume ^ 2) (𝓝 0) (𝓝 0) := by
    have h2 := ((ENNReal.continuous_pow 2).tendsto 0).comp hlim
    rw [zero_pow two_ne_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq (fun _ => zero_le)
    fun x => ?_
  have hae : ⇑(Lp.compMeasurePreserving (gm x) (hgm x) F) - ⇑F =ᵐ[volume]
      fun z => G (z - ((0 : ℝ), x)) - G z := by
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hgm x),
      (hgm x).quasiMeasurePreserving.ae_eq_comp hG.coeFn_toLp, hG.coeFn_toLp] with z h1 h2 h3
    simp only [Pi.sub_apply]
    rw [h1, h3]
    simp only [Function.comp_apply] at h2 ⊢
    rw [h2]
    rfl
  have hGm : AEStronglyMeasurable (fun z => G (z - ((0 : ℝ), x)) - G z) volume :=
    (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
      (hgm x).quasiMeasurePreserving).sub hG.aestronglyMeasurable
  rw [eLpNorm_congr_ae hae, eLpNorm_two_sq hGm]
  calc ∫⁻ z, ‖g (xshift x z) - g z‖ₑ ^ 2 ∂volume.restrict (halfSpace d T)
      = ∫⁻ z in halfSpace d T, ‖G (z - ((0 : ℝ), x)) - G z‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun hΩ fun z hz => ?_
        have hz' : z - ((0 : ℝ), x) ∈ halfSpace d T := by
          simpa [halfSpace] using hz
        rw [show G (z - ((0 : ℝ), x)) = g (xshift x z) by
          simp only [G, indicator_of_mem hz', xshift_eq], show G z = g z from indicator_of_mem hz g]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Mollification in `x` converges in `L_2(ℝ^{d+1}_T)`.** -/
theorem tendsto_eLpNorm_xmol_sub {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (halfSpace d T))) {ρ : ℕ → (Fin d → ℝ) → ℝ} {r : ℕ → ℝ}
    (hρc : ∀ n, Continuous (ρ n)) (hρs : ∀ n, HasCompactSupport (ρ n))
    (hρ0 : ∀ n x, 0 ≤ ρ n x) (hρ1 : ∀ n, ∫ x, ρ n x = 1)
    (hρr : ∀ n x, ρ n x ≠ 0 → ‖x‖ < r n) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (xmol g (ρ n) - g) 2 (volume.restrict (halfSpace d T))) atTop
      (𝓝 0) := by
  set ν := volume.restrict (halfSpace d T)
  set g₀ := hg.aestronglyMeasurable.mk g
  have hg₀m : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀ : MemLp g₀ 2 ν := hg.ae_eq hg.aestronglyMeasurable.ae_eq_mk
  have hcongr : ∀ n, eLpNorm (xmol g (ρ n) - g) 2 ν = eLpNorm (xmol g₀ (ρ n) - g₀) 2 ν :=
    fun n => eLpNorm_congr_ae ((xmol_congr_ae hg.aestronglyMeasurable.ae_eq_mk _).sub
      hg.aestronglyMeasurable.ae_eq_mk)
  simp_rw [hcongr]
  set Φ : (Fin d → ℝ) → ℝ≥0∞ := fun x => ∫⁻ z, ‖g₀ (xshift x z) - g₀ z‖ₑ ^ 2 ∂ν
  have hΦ := tendsto_lintegral_xshift_sub hg₀
  have hρ1' : ∀ n, ∫⁻ x, ENNReal.ofReal (ρ n x) = 1 := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hρc n).integrable_of_hasCompactSupport (hρs n))
      (Eventually.of_forall (hρ0 n)), hρ1 n, ENNReal.ofReal_one]
  have hnρ : ∀ n x, ‖((ρ n x : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (ρ n x) := fun n x => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hρ0 n x)]
  -- the key bound
  have hkey : ∀ n, eLpNorm (xmol g₀ (ρ n) - g₀) 2 ν ^ 2 ≤
      ∫⁻ x, ENNReal.ofReal (ρ n x) * Φ x := by
    intro n
    have hm : Measurable (Function.uncurry fun z x =>
        ‖g₀ (xshift x z) - g₀ z‖ₑ ^ 2 * ENNReal.ofReal (ρ n x)) :=
      (((hg₀m.comp measurable_xshift_uncurry).sub (hg₀m.comp measurable_fst)).eNorm.pow_const
        2).mul (ENNReal.measurable_ofReal.comp ((hρc n).measurable.comp measurable_snd))
    have hpt : ∀ᵐ z ∂ν, ‖xmol g₀ (ρ n) z - g₀ z‖ₑ ^ 2 ≤
        ∫⁻ x, ‖g₀ (xshift x z) - g₀ z‖ₑ ^ 2 * ENNReal.ofReal (ρ n x) := by
      filter_upwards [ae_integrable_xmol hg₀ (hρc n) (hρs n)] with z hz
      have hρi : Integrable fun x => g₀ z * ((ρ n x : ℝ) : ℂ) :=
        ((Complex.continuous_ofReal.comp (hρc n)).integrable_of_hasCompactSupport
          ((hρs n).comp_left Complex.ofReal_zero)).const_mul _
      have e : xmol g₀ (ρ n) z - g₀ z =
          ∫ x, (g₀ (xshift x z) - g₀ z) * ((ρ n x : ℝ) : ℂ) := by
        simp only [sub_mul, xshift]
        rw [integral_sub hz hρi, integral_const_mul, integral_complex_ofReal, hρ1 n,
          Complex.ofReal_one, mul_one]
        rfl
      rw [e]
      calc ‖∫ x, (g₀ (xshift x z) - g₀ z) * ((ρ n x : ℝ) : ℂ)‖ₑ ^ 2
          ≤ (∫⁻ x, ‖g₀ (xshift x z) - g₀ z‖ₑ * ENNReal.ofReal (ρ n x)) ^ 2 := by
            gcongr
            refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
            simp_rw [eNorm_mul, hnρ]
        _ ≤ (∫⁻ x, ENNReal.ofReal (ρ n x)) *
              ∫⁻ x, ‖g₀ (xshift x z) - g₀ z‖ₑ ^ 2 * ENNReal.ofReal (ρ n x) :=
            sq_lintegral_mul_le volume (((hg₀m.comp (measurable_xshift_uncurry.comp
              (measurable_const.prodMk measurable_id))).sub measurable_const).eNorm.aemeasurable)
              (ENNReal.measurable_ofReal.comp (hρc n).measurable).aemeasurable
        _ = _ := by rw [hρ1' n, one_mul]
    rw [eLpNorm_two_sq ((aestronglyMeasurable_xmol hg₀.aestronglyMeasurable
      (hρc n).measurable).sub hg₀.aestronglyMeasurable)]
    calc ∫⁻ z, ‖(xmol g₀ (ρ n) - g₀) z‖ₑ ^ 2 ∂ν
        ≤ ∫⁻ z, (∫⁻ x, ‖g₀ (xshift x z) - g₀ z‖ₑ ^ 2 * ENNReal.ofReal (ρ n x)) ∂ν :=
          lintegral_mono_ae hpt
      _ = ∫⁻ x, (∫⁻ z, ‖g₀ (xshift x z) - g₀ z‖ₑ ^ 2 * ENNReal.ofReal (ρ n x) ∂ν) :=
          lintegral_lintegral_swap hm.aemeasurable
      _ = _ := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.eventually_nhds_iff.1 (ENNReal.tendsto_nhds_zero.1 hΦ _ hε2)
  filter_upwards [(tendsto_order.1 hr).2 δ hδ] with n hn
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
  refine (hkey n).trans ?_
  calc ∫⁻ x, ENNReal.ofReal (ρ n x) * Φ x ≤ ∫⁻ x, ENNReal.ofReal (ρ n x) * ε ^ 2 := by
        refine lintegral_mono fun x => ?_
        by_cases h0 : ρ n x = 0
        · simp [h0]
        · gcongr
          exact hδΦ (by simpa using (hρr n x h0).trans hn)
    _ = ε ^ 2 := by rw [lintegral_mul_const' _ _ (by finiteness), hρ1' n, one_mul]

end ReactionDiffusionLib.Krylov.HigherK

end
