/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# An `L¹` interpolation inequality for first derivatives (internal)

For `v ∈ C²(ℝⁿ)`, a direction `e` and `ℓ > 0`,
`∫ |D_e v| ≤ (2/ℓ) ∫ |v| + ℓ ∫ |D_e D_e v|` (`lintegral_enorm_fderiv_le`). Choosing `ℓ` gives
the Landau-type inequality `‖D_e v‖₁ ≤ 3 ‖v‖₁^{1/2} ‖D_e² v‖₁^{1/2}`
(`lintegral_enorm_fderiv_le_sqrt`), the case `m = r = 1` of Chen's Lemma 2.2 (Ch. 2), which
Chen obtains from `1 < r, m < ∞` "by a limiting process".

The proof is one-dimensional: for `g(s) = v(x + s e)`,
`ℓ |g'(0)| ≤ |g(ℓ)| + |g(0)| + ℓ ∫₀^ℓ |g''|` (`mul_norm_deriv_le`); integrating in `x` and using the
translation invariance of Lebesgue measure gives the inequality.

This is an input for the endpoint `p = 1` of the parabolic Sobolev embedding.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Lemma 2.2, p. 25.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The derivative along a line. -/
theorem hasDerivAt_comp_line {w : 𝔼 → ℂ} (hw : Differentiable ℝ w) (x e : 𝔼) (s : ℝ) :
    HasDerivAt (fun s : ℝ => w (x + s • e)) (fderiv ℝ w (x + s • e) e) s := by
  have hp : HasDerivAt (fun s : ℝ => x + s • e) e s := by
    simpa using HasDerivAt.const_add x (HasDerivAt.smul_const (hasDerivAt_id s) e)
  exact (hw (x + s • e)).hasFDerivAt.comp_hasDerivAt s hp

/-- **The one-dimensional estimate.** For `g ∈ C²(ℝ)` and `ℓ > 0`,
`ℓ |g'(0)| ≤ |g(ℓ)| + |g(0)| + ℓ ∫₀^ℓ |g''|`. -/
theorem mul_norm_deriv_le {g g' g'' : ℝ → ℂ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : ∀ s, HasDerivAt g' (g'' s) s) (hc : Continuous g'') {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ * ‖g' 0‖ ≤ ‖g ℓ‖ + ‖g 0‖ + ℓ * ∫ r in (0)..ℓ, ‖g'' r‖ := by
  have hc' : Continuous g' := continuous_iff_continuousAt.2 fun s => (hg' s).continuousAt
  have hI : ∫ s in (0)..ℓ, g' s = g ℓ - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
      (hc'.intervalIntegrable _ _)
  set M := ∫ r in (0)..ℓ, ‖g'' r‖
  have hdiff : ∀ s ∈ uIoc 0 ℓ, ‖g' s - g' 0‖ ≤ M := by
    intro s hs
    rw [uIoc_of_le hℓ.le] at hs
    have h1 : ∫ r in (0)..s, g'' r = g' s - g' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg' r)
        (hc.intervalIntegrable _ _)
    rw [← h1]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1.le).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2
      (ae_of_all _ fun r => norm_nonneg _) (hc.norm.intervalIntegrable _ _)
  have hJ : ‖∫ s in (0)..ℓ, (g' s - g' 0)‖ ≤ M * |ℓ - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hdiff
  have hsplit : ∫ s in (0)..ℓ, (g' s - g' 0) = (g ℓ - g 0) - ℓ • g' 0 := by
    rw [intervalIntegral.integral_sub (hc'.intervalIntegrable _ _)
      intervalIntegrable_const, hI, intervalIntegral.integral_const, sub_zero]
  rw [hsplit, sub_zero, abs_of_pos hℓ] at hJ
  have : ‖ℓ • g' 0‖ ≤ ‖g ℓ‖ + ‖g 0‖ + M * ℓ := by
    calc ‖ℓ • g' 0‖ = ‖(g ℓ - g 0) - ((g ℓ - g 0) - ℓ • g' 0)‖ := by congr 1; abel
      _ ≤ ‖g ℓ - g 0‖ + ‖(g ℓ - g 0) - ℓ • g' 0‖ := norm_sub_le _ _
      _ ≤ ‖g ℓ‖ + ‖g 0‖ + M * ℓ := by
          have := norm_sub_le (g ℓ) (g 0)
          linarith
  rw [norm_smul, Real.norm_of_nonneg hℓ.le] at this
  linarith

/-- Translation invariance of the Lebesgue integral of `‖f‖ₑ`. -/
theorem lintegral_enorm_add_right (f : 𝔼 → ℂ) (a : 𝔼) :
    ∫⁻ x, ‖f (x + a)‖ₑ = ∫⁻ x, ‖f x‖ₑ := by
  have := lintegral_add_right_eq_self (μ := volume) (fun x => ‖f x‖ₑ) a
  simpa using this

/-- **The `L¹` interpolation inequality.** For `v ∈ C²(ℝⁿ)`, a direction `e` and `ℓ > 0`,
`∫ |D_e v| ≤ (2/ℓ) ∫ |v| + ℓ ∫ |D_e D_e v|`. -/
theorem lintegral_enorm_fderiv_le {v : 𝔼 → ℂ} (hv : ContDiff ℝ 2 v) (e : 𝔼) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    ∫⁻ x, ‖fderiv ℝ v x e‖ₑ ≤ ENNReal.ofReal (2 / ℓ) * (∫⁻ x, ‖v x‖ₑ) +
      ENNReal.ofReal ℓ * ∫⁻ x, ‖fderiv ℝ (fun y => fderiv ℝ v y e) x e‖ₑ := by
  set w : 𝔼 → ℂ := fun y => fderiv ℝ v y e
  have hw1 : ContDiff ℝ 1 w :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have dv : Differentiable ℝ v := hv.differentiable (by norm_num)
  have dw : Differentiable ℝ w := hw1.differentiable one_ne_zero
  set W : 𝔼 → ℂ := fun y => fderiv ℝ w y e
  have hWc : Continuous W := (hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the pointwise estimate
  have hpt : ∀ x, ‖fderiv ℝ v x e‖ₑ ≤ ENNReal.ofReal (1 / ℓ) * (‖v (x + ℓ • e)‖ₑ + ‖v x‖ₑ) +
      ∫⁻ r in Ioc 0 ℓ, ‖W (x + r • e)‖ₑ := by
    intro x
    have hcl : Continuous fun r : ℝ => W (x + r • e) := by fun_prop
    have h := mul_norm_deriv_le (g := fun s => v (x + s • e)) (g' := fun s => w (x + s • e))
      (g'' := fun s => W (x + s • e)) (fun s => hasDerivAt_comp_line dv x e s)
      (fun s => hasDerivAt_comp_line dw x e s) hcl hℓ
    simp only [zero_smul, add_zero] at h
    have hint : IntegrableOn (fun r => W (x + r • e)) (Ioc 0 ℓ) :=
      hcl.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hreal : ‖fderiv ℝ v x e‖ ≤ 1 / ℓ * (‖v (x + ℓ • e)‖ + ‖v x‖) +
        ∫ r in Ioc 0 ℓ, ‖W (x + r • e)‖ := by
      rw [intervalIntegral.integral_of_le hℓ.le] at h
      have hx : ‖fderiv ℝ v x e‖ = (ℓ * ‖w x‖) / ℓ := by rw [mul_div_cancel_left₀ _ hℓ.ne']
      rw [hx, div_mul_eq_mul_div, one_mul, div_add' _ _ _ hℓ.ne',
        div_le_div_iff_of_pos_right hℓ]
      linarith
    calc ‖fderiv ℝ v x e‖ₑ = ENNReal.ofReal ‖fderiv ℝ v x e‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (1 / ℓ * (‖v (x + ℓ • e)‖ + ‖v x‖) +
            ∫ r in Ioc 0 ℓ, ‖W (x + r • e)‖) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (integral_nonneg fun _ => norm_nonneg _),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (norm_nonneg _)
              (norm_nonneg _), ofReal_norm, ofReal_norm,
            ofReal_integral_norm_eq_lintegral_eNorm hint]
  -- integrate
  have hmv : Measurable fun x : 𝔼 => ‖v x‖ₑ := dv.continuous.measurable.eNorm
  have hmv' : Measurable fun x : 𝔼 => ‖v (x + ℓ • e)‖ₑ := hmv.comp (measurable_add_const _)
  have hWs : ∀ r : ℝ, ∫⁻ x, ‖W (x + r • e)‖ₑ = ∫⁻ x, ‖W x‖ₑ := fun r =>
    lintegral_enorm_add_right W (r • e)
  have hsw : AEMeasurable (Function.uncurry fun (x : 𝔼) (r : ℝ) => ‖W (x + r • e)‖ₑ)
      (volume.prod (volume.restrict (Ioc 0 ℓ))) :=
    (hWc.comp (continuous_fst.add (continuous_snd.smul continuous_const))).measurable.eNorm
      |>.aemeasurable
  calc ∫⁻ x, ‖fderiv ℝ v x e‖ₑ
      ≤ ∫⁻ x, (ENNReal.ofReal (1 / ℓ) * (‖v (x + ℓ • e)‖ₑ + ‖v x‖ₑ) +
          ∫⁻ r in Ioc 0 ℓ, ‖W (x + r • e)‖ₑ) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / ℓ) * ((∫⁻ x, ‖v (x + ℓ • e)‖ₑ) + ∫⁻ x, ‖v x‖ₑ) +
          ∫⁻ x, ∫⁻ r in Ioc 0 ℓ, ‖W (x + r • e)‖ₑ := by
        rw [lintegral_add_left
            (f := fun x => ENNReal.ofReal (1 / ℓ) * (‖v (x + ℓ • e)‖ₑ + ‖v x‖ₑ))
            ((hmv'.add hmv).const_mul _),
          lintegral_const_mul (f := fun x => ‖v (x + ℓ • e)‖ₑ + ‖v x‖ₑ) _ (hmv'.add hmv),
          lintegral_add_left (f := fun x => ‖v (x + ℓ • e)‖ₑ) hmv']
    _ = ENNReal.ofReal (1 / ℓ) * ((∫⁻ x, ‖v x‖ₑ) + ∫⁻ x, ‖v x‖ₑ) +
          ∫⁻ r in Ioc 0 ℓ, ∫⁻ x, ‖W x‖ₑ := by
        rw [lintegral_enorm_add_right v (ℓ • e), lintegral_lintegral_swap hsw]
        simp_rw [hWs]
    _ = ENNReal.ofReal (2 / ℓ) * (∫⁻ x, ‖v x‖ₑ) + ENNReal.ofReal ℓ * ∫⁻ x, ‖W x‖ₑ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← two_mul, ← mul_assoc,
          mul_comm _ (ENNReal.ofReal ℓ)]
        congr 2
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- **The Landau inequality in `L¹`.** For `v ∈ C²(ℝⁿ)` with `∫ |v| < ∞` and
`∫ |D_e D_e v| < ∞`, `∫ |D_e v| ≤ 3 (∫ |v|)^{1/2} (∫ |D_e D_e v|)^{1/2}`. -/
theorem lintegral_enorm_fderiv_le_sqrt {v : 𝔼 → ℂ} (hv : ContDiff ℝ 2 v) (e : 𝔼)
    (hA : ∫⁻ x, ‖v x‖ₑ ≠ ⊤) (hB : ∫⁻ x, ‖fderiv ℝ (fun y => fderiv ℝ v y e) x e‖ₑ ≠ ⊤) :
    ∫⁻ x, ‖fderiv ℝ v x e‖ₑ ≤ 3 * ((∫⁻ x, ‖v x‖ₑ) *
      ∫⁻ x, ‖fderiv ℝ (fun y => fderiv ℝ v y e) x e‖ₑ) ^ (1 / 2 : ℝ) := by
  set A := ∫⁻ x, ‖v x‖ₑ
  set B := ∫⁻ x, ‖fderiv ℝ (fun y => fderiv ℝ v y e) x e‖ₑ
  set L := ∫⁻ x, ‖fderiv ℝ v x e‖ₑ
  set a := A.toReal
  set b := B.toReal
  have hA' : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA).symm
  have hB' : B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hB).symm
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have key : ∀ ℓ : ℝ, 0 < ℓ → L ≤ ENNReal.ofReal (2 * a / ℓ + ℓ * b) := by
    intro ℓ hℓ
    refine (lintegral_enorm_fderiv_le hv e hℓ).trans_eq ?_
    change ENNReal.ofReal (2 / ℓ) * A + ENNReal.ofReal ℓ * B = _
    rw [hA', hB', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hℓ.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rcases ha.eq_or_lt with ha0 | ha0
  · -- `a = 0`: `L ≤ ℓ b` for every `ℓ > 0`
    refine le_trans ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    have hl : 0 < (ε : ℝ) / (b + 1) := by positivity
    refine (key _ hl).trans ?_
    rw [← ha0, zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_zero, zero_div, zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rcases hb.eq_or_lt with hb0 | hb0
  · -- `b = 0`: `L ≤ 2a/ℓ` for every `ℓ > 0`
    refine le_trans ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    have hl : 0 < 2 * a / ε + 1 := by positivity
    refine (key _ hl).trans ?_
    rw [← hb0, mul_zero, add_zero, zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hl]
    have : 2 * a = (2 * a / ε) * ε := by field_simp
    nlinarith
  · -- `ℓ = √a / √b`
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s * s = a :=
      ⟨√a, Real.sqrt_pos.2 ha0, Real.mul_self_sqrt ha⟩
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t * t = b :=
      ⟨√b, Real.sqrt_pos.2 hb0, Real.mul_self_sqrt hb⟩
    have hl : 0 < s / t := div_pos hs0 ht0
    refine (key _ hl).trans_eq ?_
    have h1 : 2 * a / (s / t) + s / t * b = 3 * (s * t) := by
      rw [← hs, ← ht]
      field_simp
      ring
    have h2 : (a * b) ^ (1 / 2 : ℝ) = s * t := by
      rw [← Real.sqrt_eq_rpow, ← hs, ← ht,
        show s * s * (t * t) = (s * t) * (s * t) by ring]
      exact Real.sqrt_mul_self (by positivity)
    rw [h1, hA', hB', ← ENNReal.ofReal_mul ha,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), h2,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
