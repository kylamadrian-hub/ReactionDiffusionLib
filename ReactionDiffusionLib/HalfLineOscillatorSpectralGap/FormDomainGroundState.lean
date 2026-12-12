/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.HalfLineOscillatorSpectralGap.HalfLineOscillatorFormDefs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Calculus in integral form, and the ground state

* integration by parts for functions in integral form (`integral_deriv_mul_eq_sub_of_integralForm`,
  `integral_deriv_mul_sq_eq_sub_of_integralForm`);
* boundary terms of improper integrals (`integral_Ioi_eq_zero_of_boundary`);
* the ground state is in the form domain and `Q(e₀) = 0`
  (`isFormDomain_groundState_and_form_eq_zero`).
-/

public section

namespace ReactionDiffusionLib.SpectralGap

open Set Filter Topology MeasureTheory

/-! ## Calculus for functions in integral form -/

theorem absolutelyContinuousOnInterval_of_integralForm {u u' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu' : IntervalIntegrable u' volume a b)
    (hu : ∀ x ∈ Icc a b, u x = u a + ∫ t in a..x, u' t) :
    AbsolutelyContinuousOnInterval u a b := by
  have h1 := hu'.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => u a) a b :=
    (LipschitzWith.const (u a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have h2 := h0.add h1
  refine h2.congr ?_
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact (hu x hx).symm

theorem ae_hasDerivAt_of_integralForm {u u' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu' : IntervalIntegrable u' volume a b)
    (hu : ∀ x ∈ Icc a b, u x = u a + ∫ t in a..x, u' t) :
    ∀ᵐ x, x ∈ Ioo a b → HasDerivAt u (u' x) x := by
  filter_upwards [hu'.ae_hasDerivAt_integral] with x hx hxab
  have hx' : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hxab
  have h := (hx hx' a left_mem_uIcc).const_add (u a)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hxab.1 hxab.2] with y hy
  exact hu y (Ioo_subset_Icc_self hy)

theorem continuousOn_of_integralForm {u u' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu' : IntervalIntegrable u' volume a b)
    (hu : ∀ x ∈ Icc a b, u x = u a + ∫ t in a..x, u' t) :
    ContinuousOn u (Icc a b) := by
  have h := (intervalIntegral.continuousOn_primitive_interval' hu' left_mem_uIcc).const_add (u a)
  rw [uIcc_of_le hab] at h
  exact h.congr hu

theorem intervalIntegrable_deriv_mul_of_integralForm {u u' v v' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hu : ∀ x ∈ Icc a b, u x = u a + ∫ t in a..x, u' t)
    (hv : ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, v' t) :
    IntervalIntegrable (fun x => u' x * v x + u x * v' x) volume a b := by
  have hcu := continuousOn_of_integralForm hab hu' hu
  have hcv := continuousOn_of_integralForm hab hv' hv
  rw [← uIcc_of_le hab] at hcu hcv
  exact (hu'.mul_continuousOn hcv).add (hv'.continuousOn_mul hcu)

/-- Integration by parts for functions in integral form. -/
theorem integral_deriv_mul_eq_sub_of_integralForm {u u' v v' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hu : ∀ x ∈ Icc a b, u x = u a + ∫ t in a..x, u' t)
    (hv : ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, v' t) :
    ∫ x in a..b, (u' x * v x + u x * v' x) = u b * v b - u a * v a := by
  rw [← (absolutelyContinuousOnInterval_of_integralForm hab hu' hu).integral_deriv_mul_eq_sub
      (absolutelyContinuousOnInterval_of_integralForm hab hv' hv)]
  apply intervalIntegral.integral_congr_ae
  have hb : ∀ᵐ x : ℝ, x ∉ ({b} : Set ℝ) := (countable_singleton b).ae_notMem volume
  filter_upwards [ae_hasDerivAt_of_integralForm hab hu' hu,
      ae_hasDerivAt_of_integralForm hab hv' hv, hb]
    with x h1 h2 h3 hx
  rw [uIoc_of_le hab] at hx
  have hx' : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 (by simpa using h3)⟩
  rw [(h1 hx').deriv, (h2 hx').deriv]

/-- Integral form of a product. -/
theorem integralForm_mul {u u' v v' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hu : ∀ x ∈ Icc a b, u x = u a + ∫ t in a..x, u' t)
    (hv : ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, v' t) :
    ∀ x ∈ Icc a b, u x * v x = u a * v a + ∫ t in a..x, (u' t * v t + u t * v' t) := by
  intro x hx
  have hsub : uIcc a x ⊆ uIcc a b := by
    rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hx.2
  have h := integral_deriv_mul_eq_sub_of_integralForm hx.1 (hu'.mono_set hsub) (hv'.mono_set hsub)
    (fun y hy => hu y ⟨hy.1, hy.2.trans hx.2⟩) (fun y hy => hv y ⟨hy.1, hy.2.trans hx.2⟩)
  linarith

/-- `ψ v²` identity. -/
theorem integral_deriv_mul_sq_eq_sub_of_integralForm {ψ ψ' v v' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hψ' : IntervalIntegrable ψ' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hψ : ∀ x ∈ Icc a b, ψ x = ψ a + ∫ t in a..x, ψ' t)
    (hv : ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, v' t) :
    ∫ x in a..b, (ψ' x * v x ^ 2 + 2 * ψ x * v x * v' x) = ψ b * v b ^ 2 - ψ a * v a ^ 2 := by
  have h1 := integralForm_mul hab hψ' hv' hψ hv
  have hi := intervalIntegrable_deriv_mul_of_integralForm hab hψ' hv' hψ hv
  have h2 := integral_deriv_mul_eq_sub_of_integralForm (u := fun x => ψ x * v x) hab hi hv' h1 hv
  have e : ∀ x, (ψ' x * v x + ψ x * v' x) * v x + ψ x * v x * v' x =
      ψ' x * v x ^ 2 + 2 * ψ x * v x * v' x := fun x => by ring
  simp only [e] at h2
  rw [h2]; ring

theorem intervalIntegrable_deriv_mul_sq_of_integralForm {ψ ψ' v v' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hψ' : IntervalIntegrable ψ' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hψ : ∀ x ∈ Icc a b, ψ x = ψ a + ∫ t in a..x, ψ' t)
    (hv : ∀ x ∈ Icc a b, v x = v a + ∫ t in a..x, v' t) :
    IntervalIntegrable (fun x => ψ' x * v x ^ 2 + 2 * ψ x * v x * v' x) volume a b := by
  have h1 := integralForm_mul hab hψ' hv' hψ hv
  have hi := intervalIntegrable_deriv_mul_of_integralForm hab hψ' hv' hψ hv
  have h2 := intervalIntegrable_deriv_mul_of_integralForm (u := fun x => ψ x * v x) hab hi hv' h1 hv
  refine h2.congr ?_
  intro x _; simp only; ring

/-! ## Boundary terms and improper integrals -/

theorem exists_mul_lt_of_integrableOn_Ioi {h : ℝ → ℝ} (hint : IntegrableOn h (Ioi 0)) :
    ∀ δ > 0, ∃ z ∈ Ioo 0 δ, z * h z < δ := by
  intro δ hδ
  by_contra hcon
  push Not at hcon
  have hsub : Ioc 0 (δ / 2) ⊆ Ioo 0 δ := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 (δ / 2)) := by
    refine Integrable.mono' ((hint.mono_set (hsub.trans Ioo_subset_Ioi_self)).div_const δ)
      measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    have h1 := hcon x (hsub hx)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), le_div_iff₀ hδ]
    calc x⁻¹ * δ ≤ x⁻¹ * (x * h x) := by gcongr
      _ = h x := by field_simp
  have hii : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 (δ / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hi
  rcases intervalIntegrable_inv_iff.mp hii with h | h
  · linarith
  · exact h (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)

theorem exists_gt_lt_of_integrableOn_Ioi {h : ℝ → ℝ} (hint : IntegrableOn h (Ioi 0)) :
    ∀ δ > 0, ∀ R₀ : ℝ, ∃ R > R₀, h R < δ := by
  intro δ hδ R₀
  by_contra hcon
  push Not at hcon
  have hsub : Ioi (max R₀ 0) ⊆ Ioi 0 := Ioi_subset_Ioi (le_max_right _ _)
  have hi : IntegrableOn (fun _ : ℝ => δ) (Ioi (max R₀ 0)) := by
    refine Integrable.mono' (hint.mono_set hsub) aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos hδ]
    exact hcon x (lt_of_le_of_lt (le_max_left _ _) hx)
  rw [integrableOn_const_iff] at hi
  rcases hi with h | h
  · simp at h; linarith
  · simp at h

theorem integral_Ioi_eq_zero_of_boundary {G H : ℝ → ℝ} (hH : IntegrableOn H (Ioi 0))
    (hG : ∀ ε R, 0 < ε → ε ≤ R → G R - G ε = ∫ x in ε..R, H x)
    (h0 : ∀ δ > 0, ∃ ε ∈ Ioo 0 δ, |G ε| < δ)
    (hinf : ∀ δ > 0, ∀ R₀ : ℝ, ∃ R > R₀, |G R| < δ) :
    ∫ x in Ioi 0, H x = 0 := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x in Ioi 0, H x := ⟨_, rfl⟩
  rw [← hI]
  by_contra hne
  have hδ : 0 < |I| / 4 := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = |I| / 4 := ⟨_, rfl⟩
  rw [← hδdef] at hδ
  have hii : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable H volume a b := by
    intro a b ha hab
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hH.mono_set ?_)
    intro x hx; exact lt_of_le_of_lt ha hx.1
  have hcont := intervalIntegral.continuousOn_primitive_interval' (hii 0 1 le_rfl zero_le_one)
    left_mem_uIcc
  have hcw : ContinuousWithinAt (fun t => ∫ x in (0:ℝ)..t, H x) (uIcc 0 1) 0 :=
    hcont 0 left_mem_uIcc
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨η, hη, hηp⟩ := hcw δ hδ
  have htail := intervalIntegral_tendsto_integral_Ioi 0 hH tendsto_id
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨R₀, hR₀⟩ := htail δ hδ
  obtain ⟨ε, hε, hGε⟩ := h0 (min δ (min η 1)) (by positivity)
  obtain ⟨R, hR, hGR⟩ := hinf δ hδ (max R₀ 1)
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hεη : ε < η := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hεδ : |G ε| < δ := lt_of_lt_of_le hGε (min_le_left _ _)
  have hεR : ε ≤ R := by linarith [le_max_right R₀ 1]
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x in (0:ℝ)..R, H x := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ x in (0:ℝ)..ε, H x := ⟨_, rfl⟩
  have hsplit : A = B + ∫ x in ε..R, H x := by
    rw [hA, hB]
    exact (intervalIntegral.integral_add_adjacent_intervals (hii 0 ε le_rfl hε.1.le)
      (hii ε R hε.1.le hεR)).symm
  have h1 : |B| < δ := by
    have := hηp (x := ε) (by rw [uIcc_of_le zero_le_one]; exact ⟨hε.1.le, hε1.le⟩)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hεη)
    rw [hB]
    simpa [Real.dist_eq] using this
  have h2 : |A - I| < δ := by
    have := hR₀ R (le_trans (le_max_left _ _) hR.le)
    rw [hA, hI]
    simpa [Real.dist_eq] using this
  have h3 := hG ε R hε.1 hεR
  rw [← h3] at hsplit
  have e : I = -(A - I) + B + G R - G ε := by rw [hsplit]; ring
  have : |I| < 4 * δ := by
    calc |I| = |-(A - I) + B + G R - G ε| := by rw [← e]
      _ ≤ |A - I| + |B| + |G R| + |G ε| := by
          have := abs_sub (-(A - I) + B + G R) (G ε)
          have := abs_add_three (-(A - I)) B (G R)
          rw [abs_neg] at this
          linarith
      _ < δ + δ + δ + δ := by linarith
      _ = 4 * δ := by ring
  rw [hδdef] at this
  linarith

/-! ## Part (a) -/

theorem inverseSquareExponent_spec {𝔞 : ℝ} (ha : 0 ≤ 𝔞) :
    1 ≤ inverseSquareExponent 𝔞 ∧ inverseSquareExponent 𝔞 ^ 2 - inverseSquareExponent 𝔞 = 𝔞 := by
  unfold inverseSquareExponent
  have hs : 1 ≤ Real.sqrt (1 + 4 * 𝔞) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * 𝔞 by linarith)
    rwa [Real.sqrt_one] at this
  have hs2 : Real.sqrt (1 + 4 * 𝔞) ^ 2 = 1 + 4 * 𝔞 := Real.sq_sqrt (by linarith)
  constructor
  · linarith
  · nlinarith

theorem rpow_shift_identities (p : ℝ) {z : ℝ} (hz : 0 < z) :
    z ^ (p - 1) = z ^ p / z ∧ z ^ (p + 1) = z ^ p * z ∧ z ^ (p - 1 - 1) = z ^ p / z ^ 2 ∧
    z ^ (2 * p) = (z ^ p) ^ 2 ∧ z ^ (2 * p + 2) = (z ^ p) ^ 2 * z ^ 2 ∧
    z ^ (2 * p - 2) = (z ^ p) ^ 2 / z ^ 2 := by
  have h1 := Real.rpow_sub_one hz.ne' p
  have h2 := Real.rpow_add_one hz.ne' p
  have h3 : z ^ (p - 1 - 1) = z ^ p / z ^ 2 := by
    rw [Real.rpow_sub_one hz.ne', h1]; field_simp
  have h4 : z ^ (2 * p) = (z ^ p) ^ 2 := by
    rw [two_mul, Real.rpow_add hz, sq]
  have h5 : z ^ (2 * p + 2) = (z ^ p) ^ 2 * z ^ 2 := by
    rw [Real.rpow_add hz, h4]; norm_cast
  have h6 : z ^ (2 * p - 2) = (z ^ p) ^ 2 / z ^ 2 := by
    rw [Real.rpow_sub hz, h4]; norm_cast
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem exp_neg_sq_div_eight_sq (z : ℝ) : Real.exp (-(z ^ 2) / 8) ^ 2 = Real.exp
    (-(1 / 4) * z ^ 2) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

theorem groundState_pos (𝔞 : ℝ) {z : ℝ} (hz : 0 < z) : 0 < groundState 𝔞 z := by
  unfold groundState; positivity

theorem groundState_apply_zero {𝔞 : ℝ} (ha : 0 ≤ 𝔞) : groundState 𝔞 0 = 0 := by
  unfold groundState
  rw [Real.zero_rpow (by linarith [(inverseSquareExponent_spec ha).1])]; simp

theorem groundStateDeriv_eq_logDeriv_mul (𝔞 : ℝ) {z : ℝ} (hz : 0 < z) :
    groundStateDeriv 𝔞 z =
      (inverseSquareExponent 𝔞 / z - z / 4) * groundState 𝔞 z := by
  obtain ⟨h1, h2, -⟩ := rpow_shift_identities (inverseSquareExponent 𝔞) hz
  unfold groundStateDeriv groundState
  rw [h1, h2]; field_simp

theorem continuous_groundState {𝔞 : ℝ} (ha : 0 ≤ 𝔞) : Continuous (groundState 𝔞) := by
  have hp := (inverseSquareExponent_spec ha).1
  unfold groundState
  exact (Real.continuous_rpow_const (by linarith)).mul (by fun_prop)

theorem continuous_groundStateDeriv {𝔞 : ℝ} (ha : 0 ≤ 𝔞) :
    Continuous (groundStateDeriv 𝔞) := by
  have hp := (inverseSquareExponent_spec ha).1
  unfold groundStateDeriv
  exact ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).sub
    ((Real.continuous_rpow_const (by linarith)).div_const 4)).mul (by fun_prop)

theorem hasDerivAt_exp_neg_sq_div_eight (z : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 8))
      (Real.exp (-(z ^ 2) / 8) * (-(2 * z) / 8)) z := by
  have := ((hasDerivAt_pow 2 z).neg.div_const 8).exp
  convert this using 1
  simp

theorem hasDerivAt_groundState {𝔞 : ℝ} (ha : 0 ≤ 𝔞) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (groundState 𝔞) (groundStateDeriv 𝔞 z) z := by
  have hp := (inverseSquareExponent_spec ha).1
  set p := inverseSquareExponent 𝔞 with hpdef
  have h1 := Real.hasDerivAt_rpow_const (x := z) (p := p) (Or.inr hp)
  have h := h1.mul (hasDerivAt_exp_neg_sq_div_eight z)
  unfold groundState groundStateDeriv
  rw [← hpdef]
  convert h using 1
  rw [Real.rpow_add_one' hz (by linarith)]
  ring

/-- Second derivative identity: `(e₀ e₀')' = e₀'² + V e₀²` on `(0, ∞)`. -/
theorem hasDerivAt_groundState_mul_deriv {𝔞 : ℝ} (ha : 0 ≤ 𝔞) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => groundState 𝔞 x * groundStateDeriv 𝔞 x)
      (groundStateDeriv 𝔞 z ^ 2 + blowupPotential 𝔞 z * groundState 𝔞 z ^ 2) z := by
  obtain ⟨hp, hpa⟩ := inverseSquareExponent_spec ha
  set p := inverseSquareExponent 𝔞 with hpdef
  have hd1 := Real.hasDerivAt_rpow_const (x := z) (p := p - 1) (Or.inl hz.ne')
  have hd2 := Real.hasDerivAt_rpow_const (x := z) (p := p + 1) (Or.inl hz.ne')
  have hE := hasDerivAt_exp_neg_sq_div_eight z
  have hd' : HasDerivAt (groundStateDeriv 𝔞)
      ((p * ((p - 1) * z ^ (p - 1 - 1)) - (p + 1) * z ^ (p + 1 - 1) / 4) * Real.exp (-(z ^ 2) / 8) +
        (p * z ^ (p - 1) - z ^ (p + 1) / 4) * (Real.exp (-(z ^ 2) / 8) * (-(2 * z) / 8))) z := by
    unfold groundStateDeriv
    rw [← hpdef]
    exact ((hd1.const_mul p).sub (hd2.div_const 4)).mul hE
  have h := (hasDerivAt_groundState ha hz.le).mul hd'
  convert h using 1
  obtain ⟨r1, r2, r3, -⟩ := rpow_shift_identities p hz
  have r4 : z ^ (p + 1 - 1) = z ^ p := by rw [add_sub_cancel_right]
  unfold groundState groundStateDeriv blowupPotential
  rw [← hpdef, r1, r2, r3, r4, ← hpa]
  field_simp
  ring

/-- The ground state is in the form domain. -/
theorem isFormDomain_groundState {𝔞 : ℝ} (ha : 0 ≤ 𝔞) :
    IsFormDomain (groundState 𝔞) (groundStateDeriv 𝔞) := by
  obtain ⟨hp, hpa⟩ := inverseSquareExponent_spec ha
  set p := inverseSquareExponent 𝔞 with hpdef
  have hG : ∀ s : ℝ, -1 < s →
      IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-(1 / 4) * x ^ 2)) (Ioi 0) :=
    fun s hs => integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) hs
  have i0 := hG (2 * p - 2) (by linarith)
  have i1 := hG (2 * p) (by linarith)
  have i2 := hG (2 * p + 2) (by linarith)
  refine ⟨fun z _ => (continuous_groundStateDeriv ha).intervalIntegrable 0 z, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro z hz
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := groundState 𝔞)
      (fun x hx => hasDerivAt_groundState ha (by
        rw [uIcc_of_le hz] at hx; exact hx.1))
      ((continuous_groundStateDeriv ha).intervalIntegrable 0 z), groundState_apply_zero ha,
      sub_zero]
  · refine IntegrableOn.congr_fun (((i0.const_mul (p ^ 2)).sub (i1.const_mul (p / 2))).add
      (i2.const_mul (1 / 16))) (fun z hz => ?_) measurableSet_Ioi
    obtain ⟨r1, r2, -, r4, r5, r6⟩ := rpow_shift_identities p (show (0:ℝ) < z from hz)
    have hz' : z ≠ 0 := (show (0:ℝ) < z from hz).ne'
    simp only [Pi.add_apply, Pi.sub_apply]
    unfold groundStateDeriv
    rw [← hpdef, r1, r2, r4, r5, r6, mul_pow, ← exp_neg_sq_div_eight_sq]
    field_simp
    ring
  · refine i1.congr_fun (fun z hz => ?_) measurableSet_Ioi
    obtain ⟨-, -, -, r4, -⟩ := rpow_shift_identities p (show (0:ℝ) < z from hz)
    simp only
    unfold groundState
    rw [← hpdef, r4, mul_pow, ← exp_neg_sq_div_eight_sq]
  · refine i2.congr_fun (fun z hz => ?_) measurableSet_Ioi
    obtain ⟨-, -, -, -, r5, -⟩ := rpow_shift_identities p (show (0:ℝ) < z from hz)
    simp only
    unfold groundState
    rw [← hpdef, r5, mul_pow, ← exp_neg_sq_div_eight_sq]; ring
  · refine i0.congr_fun (fun z hz => ?_) measurableSet_Ioi
    obtain ⟨-, -, -, -, -, r6⟩ := rpow_shift_identities p (show (0:ℝ) < z from hz)
    simp only
    unfold groundState
    rw [← hpdef, r6, mul_pow, ← exp_neg_sq_div_eight_sq]; ring

/-- The integrand of the quadratic form is integrable on the form domain. -/
theorem IsFormDomain.integrableOn_form_integrand (𝔞 : ℝ) {w w' : ℝ → ℝ} (hw : IsFormDomain w w') :
    IntegrableOn (fun z => w' z ^ 2 + blowupPotential 𝔞 z * w z ^ 2) (Ioi 0) := by
  refine IntegrableOn.congr_fun (hw.sq_deriv.add (((hw.sq_mul.const_mul (1 / 16)).add
    (hw.sq_div.const_mul 𝔞)).sub (hw.sq.const_mul ((2 * inverseSquareExponent 𝔞 + 1) / 4))))
    (fun z _ => ?_) measurableSet_Ioi
  simp only [blowupPotential, Pi.add_apply, Pi.sub_apply]
  ring

theorem abs_mul_le_add_sq_div_two (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- `Q(e₀) = 0`. -/
theorem halfLineForm_groundState {𝔞 : ℝ} (ha : 0 ≤ 𝔞) :
    halfLineForm 𝔞 (groundState 𝔞) (groundStateDeriv 𝔞) = 0 := by
  have hD := isFormDomain_groundState ha
  have hcF : Continuous (fun x => groundState 𝔞 x * groundStateDeriv 𝔞 x) :=
    (continuous_groundState ha).mul (continuous_groundStateDeriv ha)
  have hFi : IntegrableOn (fun x => groundState 𝔞 x * groundStateDeriv 𝔞 x) (Ioi 0) := by
    refine Integrable.mono' ((hD.sq.add hD.sq_deriv).div_const 2)
      hcF.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_mul_le_add_sq_div_two _ _
  have hderiv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => groundState 𝔞 x * groundStateDeriv 𝔞 x)
      (groundStateDeriv 𝔞 x ^ 2 + blowupPotential 𝔞 x * groundState 𝔞 x ^ 2) x :=
    fun x hx => hasDerivAt_groundState_mul_deriv ha hx
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv
    (IsFormDomain.integrableOn_form_integrand 𝔞 hD) hFi
  unfold halfLineForm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcF.continuousWithinAt hderiv
    (IsFormDomain.integrableOn_form_integrand 𝔞 hD) hlim, groundState_apply_zero ha]
  simp

theorem isFormDomain_groundState_and_form_eq_zero {𝔞 : ℝ} (ha : 0 ≤ 𝔞) :
    IsFormDomain (groundState 𝔞) (groundStateDeriv 𝔞) ∧
      halfLineForm 𝔞 (groundState 𝔞) (groundStateDeriv 𝔞) = 0 :=
  ⟨isFormDomain_groundState ha, halfLineForm_groundState ha⟩

end ReactionDiffusionLib.SpectralGap
