/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.CutoffRemovalBounds

/-!
# Bounded classical solutions are mild

`mild_of_classical`: if `w ∈ C^{1,2}(ℝ²)` solves `w_t = D w_xx + c w_x + g` with `|w| ≤ M`,
`|g| ≤ F`, `g` continuous, then for `s < t`

    w(t, z) = ∫ G(D(t−s), z + c(t−s) − x) w(s, x) dx
              + ∫ₛᵗ ∫ G(D(t−τ), z + c(t−τ) − x) g(τ, x) dx dτ.

No growth assumption on the derivatives is needed. The localized identity (`localized_duhamel`)
holds for every cutoff radius `R`, and its three discrepancies with the formula are
`O(1/(R − R₁))` (`abs_cutoffTail_le`, `abs_cutoffError_le`); letting `R → ∞` gives the formula.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- A real number bounded by `C/(R − R₁)` for all large `R` is zero. -/
private theorem eq_zero_of_le_div {Δ C R₁ : ℝ}
    (h : ∀ R, R₁ + 1 < R → |Δ| ≤ C / (R - R₁)) : Δ = 0 := by
  by_contra hne
  have hpos : 0 < |Δ| := abs_pos.2 hne
  have hC : 0 ≤ C := by
    have := h (R₁ + 2) (by linarith)
    have h2 : (0 : ℝ) < R₁ + 2 - R₁ := by linarith
    have := (abs_nonneg Δ).trans this
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 h2)
  have hq : 0 ≤ 2 * C / |Δ| := by positivity
  have h1 := h (R₁ + 2 + 2 * C / |Δ|) (by linarith)
  rw [show R₁ + 2 + 2 * C / |Δ| - R₁ = 2 + 2 * C / |Δ| by ring] at h1
  have h2 : C / (2 + 2 * C / |Δ|) < |Δ| := by
    rw [div_lt_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hpos.ne']
    linarith
  linarith

/-- **Bounded classical solutions satisfy the Duhamel formula.** -/
theorem mild_of_classical {D c M F s t : ℝ} (hD : 0 < D) (hst : s < t)
    {w wt wx wxx g : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x) (z : ℝ) :
    w t z = (∫ x, heatKernel (D * (t - s)) (z + c * (t - s) - x) * w s x) +
      ∫ τ in s..t, ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * g τ x := by
  obtain ⟨χ, χ₁, χ₂, K₁, K₂, hχ, hχ₁, cχ, cχ₁, cχ₂, hone, hout, hχb, hK₁, hK₂⟩ := exists_cutoff
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0 0)
  have hK₁0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have hK₂0 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
  set R₁ := |z| + |c| * (t - s) + 1
  set Ts := D * (t - s)
  have hTs : 0 < Ts := by have := sub_pos.2 hst; positivity
  set P := ∫ x, heatKernel Ts (z + c * (t - s) - x) * w s x
  set Q : ℝ → ℝ := fun τ => ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * g τ x
  have hcs : ∀ τ, Continuous (w τ) := fun τ => cw.comp (Continuous.prodMk_right τ)
  have IQ : IntervalIntegrable Q volume s t :=
    intervalIntegrable_kernelInner (c := c) (z := z) hD hst.le cg.measurable hF
  have hcen : ∀ τ ∈ Icc s t, |z + c * (t - τ)| ≤ R₁ - 1 := by
    intro τ hτ
    calc |z + c * (t - τ)| ≤ |z| + |c * (t - τ)| := abs_add_le _ _
      _ = |z| + |c| * (t - τ) := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t - τ by linarith [hτ.2])]
      _ ≤ |z| + |c| * (t - s) := by gcongr; linarith [hτ.1]
      _ = R₁ - 1 := by simp only [R₁]; ring
  -- constants of the final bound
  set B₀ := 2 * Ts / √(π * Ts)
  set C := M * B₀ + (t - s) * (F * (2 * √(D * (t - s)))) +
    M * (D * K₂ + |c| * K₁) * (t - s) + 2 * D * M * K₁ / √(π * D) * (2 * √(t - s))
  refine sub_eq_zero.1 (eq_zero_of_le_div (C := C) (R₁ := R₁) fun R hR => ?_)
  have hR0 : 0 < R := by
    have : 0 ≤ R₁ := by positivity
    linarith
  have hR1 : 1 ≤ R := by have : 0 ≤ |z| + |c| * (t - s) := by positivity
                         simp only [R₁] at hR; linarith
  have hRR : 0 < R - R₁ := by linarith
  have hRle : R - R₁ ≤ R := by have : 0 ≤ R₁ := by positivity
                               linarith
  -- the localized identity at radius `R`
  have hloc := localized_duhamel (s := s) (R := R) (M := M) hD hst hR0 cw cwt cwx cwxx cg hwt hwx
    hwxx hM heq hχ hχ₁ cχ cχ₁ cχ₂ hout hχb z
  have hz1 : χ (z / R) = 1 := hone _ (by
    rw [abs_div, abs_of_pos hR0, div_le_one hR0]
    have : 0 ≤ |c| * (t - s) := mul_nonneg (abs_nonneg _) (by linarith)
    simp only [R₁] at hR; linarith)
  rw [hz1, one_mul] at hloc
  set QR : ℝ → ℝ := fun τ =>
    ∫ x, heatKernel (D * (t - τ)) (z + c * (t - τ) - x) * (χ (x / R) * g τ x)
  set E : ℝ → ℝ :=
    cutoffError D c t z (fun x => χ₁ (x / R) / R) (fun x => χ₂ (x / R) / R ^ 2) w
  have IQR : IntervalIntegrable QR volume s t :=
    intervalIntegrable_kernelInner (c := c) (z := z)
      (h := fun τ x => χ (x / R) * g τ x) hD hst.le
      (((cχ.comp (continuous_id.div_const R)).comp continuous_snd).mul cg).measurable
      fun τ x => by
        rw [abs_mul, abs_of_nonneg (hχb _).1]
        calc χ (x / R) * |g τ x| ≤ 1 * F := mul_le_mul (hχb _).2 (hF τ x) (abs_nonneg _) one_pos.le
          _ = F := one_mul F
  -- integrability of the error term
  set B₁ := M * (D * (K₂ / R ^ 2) + |c| * (K₁ / R))
  set B₂ := 2 * D * M * (K₁ / R) / √(π * D)
  have hEb : ∀ τ, τ < t → |E τ| ≤ B₁ + B₂ * (1 / √(t - τ)) := by
    intro τ hτ
    have := abs_cutoffError_le (z := z) (c := c) (w := w) hD hτ hR0 (hM τ) hK₁ hK₂
    have hsq : √(π * (D * (t - τ))) = √(π * D) * √(t - τ) := by
      rw [← mul_assoc, sqrt_mul (by positivity)]
    have h1 : 0 < √(t - τ) := sqrt_pos.2 (sub_pos.2 hτ)
    have h2 : 0 < √(π * D) := sqrt_pos.2 (by positivity)
    calc |E τ| ≤ _ := this
      _ = B₁ + B₂ * (1 / √(t - τ)) := by
        simp only [B₁, B₂]; rw [hsq]; field_simp
  obtain ⟨hii, hiv⟩ := inv_sqrt_integral' hst.le
  have IB : IntervalIntegrable (fun τ => B₁ + B₂ * (1 / √(t - τ))) volume s t :=
    intervalIntegrable_const.add (hii.const_mul B₂)
  have hEm : StronglyMeasurable E := by
    have hmm : Measurable fun p : ℝ × ℝ =>
        (D * heatKernel (D * (t - p.1)) (z + c * (t - p.1) - p.2) * (χ₂ (p.2 / R) / R ^ 2) -
          c * heatKernel (D * (t - p.1)) (z + c * (t - p.1) - p.2) * (χ₁ (p.2 / R) / R) +
          2 * D * hkD (D * (t - p.1)) (z + c * (t - p.1) - p.2) * (χ₁ (p.2 / R) / R)) *
          w p.1 p.2 := by
      have h1 : Measurable fun p : ℝ × ℝ => (D * (t - p.1), z + c * (t - p.1) - p.2) := by
        fun_prop
      have hG := measurable_heatKernel.comp h1
      have hK := measurable_hkD.comp h1
      have hc1 : Measurable fun p : ℝ × ℝ => χ₁ (p.2 / R) / R :=
        (cχ₁.measurable.comp (measurable_snd.div_const R)).div_const R
      have hc2 : Measurable fun p : ℝ × ℝ => χ₂ (p.2 / R) / R ^ 2 :=
        (cχ₂.measurable.comp (measurable_snd.div_const R)).div_const _
      exact ((((measurable_const.mul hG).mul hc2).sub ((measurable_const.mul hG).mul hc1)).add
        ((measurable_const.mul hK).mul hc1)).mul cw.measurable
    exact hmm.stronglyMeasurable.integral_prod_right'
  have hEt : E t = 0 := by simp [E, cutoffError, heatKernel_zero, hkD_zero]
  have hB0 : 0 ≤ B₁ := by positivity
  have hB20 : 0 ≤ B₂ := by positivity
  have IE : IntervalIntegrable E volume s t := by
    refine IB.mono_fun' hEm.aestronglyMeasurable ?_
    rw [uIoc_of_le hst.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => ?_)
    change ‖E τ‖ ≤ B₁ + B₂ * (1 / √(t - τ))
    rw [Real.norm_eq_abs]
    rcases hτ.2.lt_or_eq with hlt | heq'
    · exact hEb τ hlt
    · subst heq'
      rw [hEt, abs_zero]
      positivity
  rw [intervalIntegral.integral_add IQR IE] at hloc
  -- the three discrepancies
  set PR := ∫ x, heatKernel Ts (z + c * (t - s) - x) * (χ (x / R) * w s x)
  have hPR : |PR - P| ≤ M * B₀ / (R - R₁) := by
    have i1 := integrable_conv (φ := fun x => χ (x / R) * w s x) hTs
      ((cχ.comp (continuous_id.div_const R)).mul (hcs s)).aestronglyMeasurable
      (fun x => by
        rw [abs_mul, abs_of_nonneg (hχb _).1]
        calc χ (x / R) * |w s x| ≤ 1 * M := mul_le_mul (hχb _).2 (hM s x) (abs_nonneg _) one_pos.le
          _ = M := one_mul M) (z + c * (t - s))
    have i2 := integrable_conv hTs (hcs s).aestronglyMeasurable (hM s) (z + c * (t - s))
    have e : PR - P = ∫ x, heatKernel Ts (z + c * (t - s) - x) * ((χ (x / R) - 1) * w s x) := by
      rw [← integral_sub i1 i2]; congr 1; funext x; ring
    rw [e]
    have hcen' := hcen s ⟨le_rfl, hst.le⟩
    have h1 := abs_cutoffTail_le (h := w s) (χ := χ) (a := z + c * (t - s)) (R := R)
        hTs (by linarith)
      hone hχb (hM s)
    calc _ ≤ M * (2 * Ts / √(π * Ts)) / (R - |z + c * (t - s)|) := h1
      _ ≤ M * B₀ / (R - R₁) := by
        have : 0 ≤ M * B₀ := by positivity
        exact div_le_div_of_nonneg_left this hRR (by linarith)
  have hQR : |(∫ τ in s..t, QR τ) - ∫ τ in s..t, Q τ| ≤
      (t - s) * (F * (2 * √(D * (t - s)))) / (R - R₁) := by
    rw [← intervalIntegral.integral_sub IQR IQ]
    have hb : ∀ τ ∈ uIoc s t, ‖QR τ - Q τ‖ ≤ F * (2 * √(D * (t - s))) / (R - R₁) := by
      intro τ hτ
      rw [uIoc_of_le hst.le] at hτ
      rw [Real.norm_eq_abs]
      rcases hτ.2.lt_or_eq with hlt | heq'
      · set T := D * (t - τ)
        have hT : 0 < T := by have := sub_pos.2 hlt; positivity
        have hgc : Continuous (g τ) := cg.comp (Continuous.prodMk_right τ)
        have i1 := integrable_conv (φ := fun x => χ (x / R) * g τ x) hT
          ((cχ.comp (continuous_id.div_const R)).mul hgc).aestronglyMeasurable
          (fun x => by
            rw [abs_mul, abs_of_nonneg (hχb _).1]
            calc χ (x / R) * |g τ x| ≤ 1 * F :=
                  mul_le_mul (hχb _).2 (hF τ x) (abs_nonneg _) one_pos.le
              _ = F := one_mul F) (z + c * (t - τ))
        have i2 := integrable_conv hT hgc.aestronglyMeasurable (hF τ) (z + c * (t - τ))
        have e : QR τ - Q τ =
            ∫ x, heatKernel T (z + c * (t - τ) - x) * ((χ (x / R) - 1) * g τ x) := by
          simp only [QR, Q]
          rw [← integral_sub i1 i2]; congr 1; funext x; ring
        rw [e]
        have hcen' := hcen τ ⟨hτ.1.le, hτ.2⟩
        have h1 := abs_cutoffTail_le (h := g τ) (χ := χ) (a := z + c * (t - τ)) (R := R) hT
          (by linarith) hone hχb (hF τ)
        have h2 : 2 * T / √(π * T) ≤ 2 * √(D * (t - s)) := by
          refine (two_mul_div_sqrt_le hT).trans ?_
          have : T ≤ D * (t - s) := by
            simp only [T]; exact mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hD.le
          gcongr
        calc _ ≤ F * (2 * T / √(π * T)) / (R - |z + c * (t - τ)|) := h1
          _ ≤ F * (2 * √(D * (t - s))) / (R - R₁) := by
            have hnum : F * (2 * T / √(π * T)) ≤ F * (2 * √(D * (t - s))) :=
              mul_le_mul_of_nonneg_left h2 hF0
            have hden : R - R₁ ≤ R - |z + c * (t - τ)| := by linarith
            exact div_le_div₀ (by positivity) hnum hRR hden
      · subst heq'
        simp only [QR, Q, sub_self, mul_zero, heatKernel_zero, zero_mul, integral_zero,
          abs_zero]
        positivity
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hst)] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hE : |∫ τ in s..t, E τ| ≤
      (M * (D * K₂ + |c| * K₁) * (t - s) + 2 * D * M * K₁ / √(π * D) * (2 * √(t - s))) /
        (R - R₁) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hst.le
      (Eventually.of_forall fun τ hτ => by
        rw [Real.norm_eq_abs]
        rcases hτ.2.lt_or_eq with hlt | heq'
        · exact hEb τ hlt
        · subst heq'
          rw [hEt, abs_zero]
          positivity) IB
    rw [Real.norm_eq_abs] at h1
    rw [intervalIntegral.integral_add intervalIntegrable_const (hii.const_mul B₂),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hiv,
      smul_eq_mul] at h1
    refine h1.trans ?_
    -- `B₁ (t − s) + B₂ · 2√(t − s) ≤ (…)/(R − R₁)`
    have hR2 : 1 / R ^ 2 ≤ 1 / (R - R₁) := by
      rw [div_le_div_iff₀ (by positivity) hRR]; nlinarith
    have hR3 : 1 / R ≤ 1 / (R - R₁) := one_div_le_one_div_of_le hRR hRle
    have e1 : B₁ = M * D * K₂ * (1 / R ^ 2) + M * |c| * K₁ * (1 / R) := by
      simp only [B₁]; field_simp
    have e2 : B₂ = 2 * D * M * K₁ / √(π * D) * (1 / R) := by
      simp only [B₂]; field_simp
    have hts : 0 ≤ t - s := by linarith
    have hsq : 0 ≤ 2 * √(t - s) := by positivity
    have hk : 0 ≤ 2 * D * M * K₁ / √(π * D) := by positivity
    rw [e1, e2, div_eq_mul_one_div _ (R - R₁)]
    have a1 : M * D * K₂ * (1 / R ^ 2) ≤ M * D * K₂ * (1 / (R - R₁)) :=
      mul_le_mul_of_nonneg_left hR2 (by positivity)
    have a2 : M * |c| * K₁ * (1 / R) ≤ M * |c| * K₁ * (1 / (R - R₁)) :=
      mul_le_mul_of_nonneg_left hR3 (by positivity)
    have a3 : 2 * D * M * K₁ / √(π * D) * (1 / R) ≤
        2 * D * M * K₁ / √(π * D) * (1 / (R - R₁)) := mul_le_mul_of_nonneg_left hR3 hk
    have b1 := mul_le_mul_of_nonneg_right (add_le_add a1 a2) hts
    have b2 := mul_le_mul_of_nonneg_right a3 hsq
    nlinarith [b1, b2]
  -- combine
  have hΔ : w t z - (P + ∫ τ in s..t, Q τ) =
      (PR - P) + ((∫ τ in s..t, QR τ) - ∫ τ in s..t, Q τ) + ∫ τ in s..t, E τ := by
    rw [hloc]; ring
  change |w t z - (P + ∫ τ in s..t, Q τ)| ≤ C / (R - R₁)
  rw [hΔ]
  calc _ ≤ |PR - P| + |(∫ τ in s..t, QR τ) - ∫ τ in s..t, Q τ| + |∫ τ in s..t, E τ| :=
        abs_add_three _ _ _
    _ ≤ M * B₀ / (R - R₁) + (t - s) * (F * (2 * √(D * (t - s)))) / (R - R₁) +
        (M * (D * K₂ + |c| * K₁) * (t - s) + 2 * D * M * K₁ / √(π * D) * (2 * √(t - s))) /
          (R - R₁) := add_le_add (add_le_add hPR hQR) hE
    _ = C / (R - R₁) := by simp only [C]; ring

end ReactionDiffusionLib.Heat
