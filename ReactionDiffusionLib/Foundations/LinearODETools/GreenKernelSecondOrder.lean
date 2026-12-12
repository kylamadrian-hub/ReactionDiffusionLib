/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.VariationOfConstants
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Green kernel of `D y'' + c y' − σ y`

For `ρ₋ < 0 < ρ₊` (the roots of `D ρ² + c ρ − σ = 0` when `D, σ > 0`) let
`k(t) = e^{ρ₋ t}` for `t ≥ 0` and `k(t) = e^{ρ₊ t}` for `t < 0`, and for bounded measurable `h`

  `(T h)(ξ) = [D (ρ₊ − ρ₋)]⁻¹ ∫ h(s) k(ξ − s) ds`.

Proved here:

* `greenOp_mono`: `T` is order-preserving;
* `greenOp_comp_add`: `T` commutes with translations, and `greenOp_antitone`: it maps
  nonincreasing functions to nonincreasing functions;
* `tendsto_greenOp`: dominated convergence;
* `greenOp_eq_dec`, `hasDerivAt_greenOpDecomp`, `hasDerivAt_greenOpDecomp'`, `greenOp_ode`: for
  continuous bounded `h`, `T h` is `C²` and `D (T h)'' + c (T h)' − σ T h = −h`.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology MeasureTheory intervalIntegral

/-- The kernel `k(t) = e^{ρ₋ t}` (`t ≥ 0`), `e^{ρ₊ t}` (`t < 0`). -/
noncomputable def greenK (ρm ρp t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (ρm * t) else Real.exp (ρp * t)

/-- The operator `T h (ξ) = [D (ρ₊ − ρ₋)]⁻¹ ∫ h(s) k(ξ − s) ds`. -/
noncomputable def greenOp (D ρm ρp : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (D * (ρp - ρm))⁻¹ * ∫ s, h s * greenK ρm ρp (ξ - s)

theorem greenK_pos (ρm ρp t : ℝ) : 0 < greenK ρm ρp t := by
  unfold greenK; split_ifs <;> exact Real.exp_pos _

theorem measurable_greenK (ρm ρp : ℝ) : Measurable (greenK ρm ρp) := by
  unfold greenK
  exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

theorem integrable_greenK {ρm ρp : ℝ} (hm : ρm < 0) (hp : 0 < ρp) :
    Integrable (greenK ρm ρp) := by
  have h1 : IntegrableOn (greenK ρm ρp) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_exp_mul_Ioi hm 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [greenK, le_of_lt (mem_Ioi.1 ht)]
  have h2 : IntegrableOn (greenK ρm ρp) (Iio 0) := by
    refine ((integrableOn_exp_mul_Iic hp 0).mono_set Iio_subset_Iic_self).congr_fun
      (fun t ht => ?_) measurableSet_Iio
    simp [greenK, not_le.2 (mem_Iio.1 ht)]
  have := h2.union h1
  rwa [Iio_union_Ici, integrableOn_univ] at this

/-- `s ↦ h(s) k(ξ − s)` is integrable for bounded measurable `h`. -/
theorem integrable_green {ρm ρp : ℝ} (hm : ρm < 0) (hp : 0 < ρp) {h : ℝ → ℝ} {B : ℝ}
    (hh : Measurable h) (hB : ∀ s, |h s| ≤ B) (ξ : ℝ) :
    Integrable (fun s => h s * greenK ρm ρp (ξ - s)) := by
  have hk : Integrable (fun s => greenK ρm ρp (ξ - s)) :=
    (integrable_greenK hm hp).comp_sub_left ξ
  exact hk.bdd_mul hh.aestronglyMeasurable (Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs]; exact hB s)

theorem greenOp_mono {D ρm ρp : ℝ} (hD : 0 < D) (hm : ρm < 0) (hp : 0 < ρp)
    {h₁ h₂ : ℝ → ℝ} {B : ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hB₁ : ∀ s, |h₁ s| ≤ B) (hB₂ : ∀ s, |h₂ s| ≤ B) (hle : ∀ s, h₁ s ≤ h₂ s) (ξ : ℝ) :
    greenOp D ρm ρp h₁ ξ ≤ greenOp D ρm ρp h₂ ξ := by
  unfold greenOp
  have hA : 0 ≤ (D * (ρp - ρm))⁻¹ := by
    have : 0 < D * (ρp - ρm) := mul_pos hD (by linarith)
    positivity
  apply mul_le_mul_of_nonneg_left _ hA
  exact integral_mono (integrable_green hm hp hh₁ hB₁ ξ) (integrable_green hm hp hh₂ hB₂ ξ)
    (fun s => mul_le_mul_of_nonneg_right (hle s) (greenK_pos _ _ _).le)

/-- `T` commutes with translations. -/
theorem greenOp_comp_add (D ρm ρp : ℝ) (h : ℝ → ℝ) (τ ξ : ℝ) :
    greenOp D ρm ρp (fun s => h (s + τ)) ξ = greenOp D ρm ρp h (ξ + τ) := by
  unfold greenOp
  congr 1
  have := integral_add_right_eq_self (μ := volume)
    (fun u => h u * greenK ρm ρp (ξ + τ - u)) τ
  rw [← this]
  congr 1
  funext s
  congr 2
  ring

/-- `T` maps nonincreasing functions to nonincreasing functions. -/
theorem greenOp_antitone {D ρm ρp : ℝ} (hD : 0 < D) (hm : ρm < 0) (hp : 0 < ρp)
    {h : ℝ → ℝ} {B : ℝ} (hh : Measurable h) (hB : ∀ s, |h s| ≤ B) (hanti : Antitone h) :
    Antitone (greenOp D ρm ρp h) := by
  intro ξ ξ' hξ
  have h1 := greenOp_comp_add D ρm ρp h (ξ' - ξ) ξ
  rw [show ξ + (ξ' - ξ) = ξ' by ring] at h1
  rw [← h1]
  exact greenOp_mono hD hm hp (hh.comp (measurable_add_const _)) hh (fun s => hB _) hB
    (fun s => hanti (by linarith)) ξ

/-- Dominated convergence for `T`. -/
theorem tendsto_greenOp {D ρm ρp : ℝ} (hm : ρm < 0) (hp : 0 < ρp) {hn : ℕ → ℝ → ℝ}
    {h : ℝ → ℝ} {B : ℝ} (hmeas : ∀ n, Measurable (hn n)) (hB : ∀ n s, |hn n s| ≤ B)
    (hlim : ∀ s, Tendsto (fun n => hn n s) atTop (𝓝 (h s))) (ξ : ℝ) :
    Tendsto (fun n => greenOp D ρm ρp (hn n) ξ) atTop (𝓝 (greenOp D ρm ρp h ξ)) := by
  unfold greenOp
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun s => B * greenK ρm ρp (ξ - s))
  · exact fun n => ((hmeas n).mul ((measurable_greenK ρm ρp).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  · exact ((integrable_greenK hm hp).comp_sub_left ξ).const_mul B
  · intro n
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (greenK_pos _ _ _)]
    exact mul_le_mul_of_nonneg_right (hB n s) (greenK_pos _ _ _).le
  · exact Eventually.of_forall fun s => (hlim s).mul_const _

/-- `|T h| ≤ [D (ρ₊ − ρ₋)]⁻¹ B ∫ k` for `|h| ≤ B`. -/
theorem abs_greenOp_le {D ρm ρp : ℝ} (hD : 0 < D) (hm : ρm < 0) (hp : 0 < ρp) {h : ℝ → ℝ}
    {B : ℝ} (hB : ∀ s, |h s| ≤ B) (ξ : ℝ) :
    |greenOp D ρm ρp h ξ| ≤ (D * (ρp - ρm))⁻¹ * (B * ∫ t, greenK ρm ρp t) := by
  unfold greenOp
  have hA : 0 < (D * (ρp - ρm))⁻¹ := inv_pos.2 (mul_pos hD (by linarith))
  rw [abs_mul, abs_of_pos hA]
  apply mul_le_mul_of_nonneg_left _ hA.le
  have hk := (integrable_greenK hm hp).comp_sub_left ξ
  calc |∫ s, h s * greenK ρm ρp (ξ - s)| ≤ ∫ s, B * greenK ρm ρp (ξ - s) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hk.const_mul B) (Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (greenK_pos _ _ _)]
        exact mul_le_mul_of_nonneg_right (hB s) (greenK_pos _ _ _).le
    _ = B * ∫ t, greenK ρm ρp t := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        exact integral_sub_left_eq_self (greenK ρm ρp) (μ := volume) ξ

/-! ### Decomposition and derivatives for continuous `h` -/

/-- The left constant `I₋ = ∫_{s ≤ 0} e^{−ρ₋ s} h(s) ds`. -/
noncomputable def greenLeftConst (ρm : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ s in Iic 0, Real.exp (-(ρm * s)) * h s

/-- The right constant `I₊ = ∫_{s > 0} e^{−ρ₊ s} h(s) ds`. -/
noncomputable def greenRightConst (ρp : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ s in Ioi 0, Real.exp (-(ρp * s)) * h s

theorem integrableOn_Iic_green {ρm : ℝ} (hm : ρm < 0) {h : ℝ → ℝ} {B : ℝ}
    (hh : Measurable h) (hB : ∀ s, |h s| ≤ B) (a : ℝ) :
    IntegrableOn (fun s => Real.exp (-(ρm * s)) * h s) (Iic a) := by
  have he : IntegrableOn (fun s => Real.exp (-ρm * s)) (Iic a) :=
    integrableOn_exp_mul_Iic (by linarith) a
  have := Integrable.bdd_mul (f := h) (c := B) he hh.aestronglyMeasurable
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hB s)
  refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Iic
  simp [mul_comm]

theorem integrableOn_Ioi_green {ρp : ℝ} (hp : 0 < ρp) {h : ℝ → ℝ} {B : ℝ}
    (hh : Measurable h) (hB : ∀ s, |h s| ≤ B) (a : ℝ) :
    IntegrableOn (fun s => Real.exp (-(ρp * s)) * h s) (Ioi a) := by
  have he : IntegrableOn (fun s => Real.exp (-ρp * s)) (Ioi a) :=
    integrableOn_exp_mul_Ioi (by linarith) a
  have := Integrable.bdd_mul (f := h) (c := B) he hh.aestronglyMeasurable
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hB s)
  refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
  simp [mul_comm]

/-- The decomposed form of `T h`, built from `expConv` (module `VarConst`). -/
noncomputable def greenOpDecomp (D ρm ρp : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (D * (ρp - ρm))⁻¹ *
    (greenLeftConst ρm h * Real.exp (ρm * ξ) + expConv ρm 0 h ξ +
      (greenRightConst ρp h * Real.exp (ρp * ξ) - expConv ρp 0 h ξ))

theorem greenOp_eq_dec {D ρm ρp : ℝ} (hm : ρm < 0) (hp : 0 < ρp) {h : ℝ → ℝ} {B : ℝ}
    (hh : Measurable h) (hB : ∀ s, |h s| ≤ B) (ξ : ℝ) :
    greenOp D ρm ρp h ξ = greenOpDecomp D ρm ρp h ξ := by
  unfold greenOp greenOpDecomp
  refine congrArg (fun X => (D * (ρp - ρm))⁻¹ * X) ?_
  have hint := integrable_green hm hp hh hB ξ
  rw [← integral_Iic_add_Ioi (b := ξ) hint.integrableOn hint.integrableOn]
  -- the left piece
  have hL : ∫ s in Iic ξ, h s * greenK ρm ρp (ξ - s) =
      Real.exp (ρm * ξ) * ∫ s in Iic ξ, Real.exp (-(ρm * s)) * h s := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic (fun s hs => ?_)
    have : 0 ≤ ξ - s := by linarith [mem_Iic.1 hs]
    simp only [greenK, this, ite_true]
    rw [show ρm * (ξ - s) = ρm * ξ + -(ρm * s) by ring, Real.exp_add]
    ring
  have hR : ∫ s in Ioi ξ, h s * greenK ρm ρp (ξ - s) =
      Real.exp (ρp * ξ) * ∫ s in Ioi ξ, Real.exp (-(ρp * s)) * h s := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have : ¬ 0 ≤ ξ - s := by linarith [mem_Ioi.1 hs]
    simp only [greenK, this, ite_false]
    rw [show ρp * (ξ - s) = ρp * ξ + -(ρp * s) by ring, Real.exp_add]
    ring
  have hL' : ∫ s in Iic ξ, Real.exp (-(ρm * s)) * h s =
      greenLeftConst ρm h + ∫ s in (0 : ℝ)..ξ, Real.exp (-(ρm * s)) * h s := by
    rw [← integral_Iic_sub_Iic (integrableOn_Iic_green hm hh hB 0)
      (integrableOn_Iic_green hm hh hB ξ)]
    unfold greenLeftConst; ring
  have hR' : ∫ s in Ioi ξ, Real.exp (-(ρp * s)) * h s =
      greenRightConst ρp h - ∫ s in (0 : ℝ)..ξ, Real.exp (-(ρp * s)) * h s := by
    rw [← integral_Ioi_sub_Ioi' (integrableOn_Ioi_green hp hh hB 0)
      (integrableOn_Ioi_green hp hh hB ξ)]
    unfold greenRightConst; ring
  rw [hL, hR, hL', hR']
  unfold expConv
  ring

/-- The first derivative of the decomposed form. -/
noncomputable def greenOpDecomp' (D ρm ρp : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (D * (ρp - ρm))⁻¹ *
    (ρm * (greenLeftConst ρm h * Real.exp (ρm * ξ) + expConv ρm 0 h ξ) +
      ρp * (greenRightConst ρp h * Real.exp (ρp * ξ) - expConv ρp 0 h ξ))

/-- The second derivative of the decomposed form. -/
noncomputable def greenOpDecomp'' (D ρm ρp : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (D * (ρp - ρm))⁻¹ *
    (ρm ^ 2 * (greenLeftConst ρm h * Real.exp (ρm * ξ) + expConv ρm 0 h ξ) + ρm * h ξ +
      (ρp ^ 2 * (greenRightConst ρp h * Real.exp (ρp * ξ) - expConv ρp 0 h ξ) - ρp * h ξ))

theorem hasDerivAt_greenOpDecomp (D ρm ρp : ℝ) {h : ℝ → ℝ} (hc : Continuous h) (ξ : ℝ) :
    HasDerivAt (greenOpDecomp D ρm ρp h) (greenOpDecomp' D ρm ρp h ξ) ξ := by
  have em : HasDerivAt (fun x => Real.exp (ρm * x)) (Real.exp (ρm * ξ) * ρm) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ρm).exp
  have ep : HasDerivAt (fun x => Real.exp (ρp * x)) (Real.exp (ρp * ξ) * ρp) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ρp).exp
  have h1 := (((em.const_mul (greenLeftConst ρm h)).add (hasDerivAt_expConv (m := ρm)
      (ξ₀ := 0) hc ξ)).add
    ((ep.const_mul (greenRightConst ρp h)).sub (hasDerivAt_expConv (m := ρp)
        (ξ₀ := 0) hc ξ))).const_mul
    (D * (ρp - ρm))⁻¹
  have h2 : HasDerivAt (greenOpDecomp D ρm ρp h) _ ξ := h1
  exact h2.congr_deriv (by unfold greenOpDecomp'; ring)

theorem hasDerivAt_greenOpDecomp' (D ρm ρp : ℝ) {h : ℝ → ℝ} (hc : Continuous h) (ξ : ℝ) :
    HasDerivAt (greenOpDecomp' D ρm ρp h) (greenOpDecomp'' D ρm ρp h ξ) ξ := by
  have em : HasDerivAt (fun x => Real.exp (ρm * x)) (Real.exp (ρm * ξ) * ρm) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ρm).exp
  have ep : HasDerivAt (fun x => Real.exp (ρp * x)) (Real.exp (ρp * ξ) * ρp) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul ρp).exp
  have h1 := ((((em.const_mul (greenLeftConst ρm h)).add
    (hasDerivAt_expConv (m := ρm) (ξ₀ := 0) hc ξ)).const_mul ρm).add
    (((ep.const_mul (greenRightConst ρp h)).sub
      (hasDerivAt_expConv (m := ρp) (ξ₀ := 0) hc ξ)).const_mul ρp)).const_mul
    (D * (ρp - ρm))⁻¹
  have h2 : HasDerivAt (greenOpDecomp' D ρm ρp h) _ ξ := h1
  exact h2.congr_deriv (by unfold greenOpDecomp''; ring)

/-- The decomposed form solves `D y'' + c y' − σ y = −h` when `ρ₋ ≠ ρ₊` are the roots of
`D ρ² + c ρ − σ = 0`. -/
theorem greenOpDecomp_ode {D c σ ρm ρp : ℝ} (hD : D ≠ 0) (hne : ρm ≠ ρp)
    (hrm : D * ρm ^ 2 + c * ρm - σ = 0) (hrp : D * ρp ^ 2 + c * ρp - σ = 0)
    (h : ℝ → ℝ) (ξ : ℝ) :
    D * greenOpDecomp'' D ρm ρp h ξ + c * greenOpDecomp' D ρm ρp h ξ - σ *
    greenOpDecomp D ρm ρp h ξ = -h ξ := by
  unfold greenOpDecomp greenOpDecomp' greenOpDecomp''
  have hden : D * (ρp - ρm) ≠ 0 := mul_ne_zero hD (sub_ne_zero.2 (Ne.symm hne))
  set Pm := greenLeftConst ρm h * Real.exp (ρm * ξ) + expConv ρm 0 h ξ
  set Pp := greenRightConst ρp h * Real.exp (ρp * ξ) - expConv ρp 0 h ξ
  have key : D * (ρm ^ 2 * Pm + ρm * h ξ + (ρp ^ 2 * Pp - ρp * h ξ)) +
      c * (ρm * Pm + ρp * Pp) - σ * (Pm + Pp) = -(D * (ρp - ρm)) * h ξ := by
    linear_combination Pm * hrm + Pp * hrp
  calc D * ((D * (ρp - ρm))⁻¹ * (ρm ^ 2 * Pm + ρm * h ξ + (ρp ^ 2 * Pp - ρp * h ξ))) +
        c * ((D * (ρp - ρm))⁻¹ * (ρm * Pm + ρp * Pp)) - σ * ((D * (ρp - ρm))⁻¹ * (Pm + Pp))
      = (D * (ρp - ρm))⁻¹ * (D * (ρm ^ 2 * Pm + ρm * h ξ + (ρp ^ 2 * Pp - ρp * h ξ)) +
        c * (ρm * Pm + ρp * Pp) - σ * (Pm + Pp)) := by ring
    _ = -h ξ := by rw [key]; field_simp

/-- **`T h` is a `C²` solution.** For continuous bounded `h`, with `ρ₋ < 0 < ρ₊` the roots of
`D ρ² + c ρ − σ = 0`: `T h` has derivatives `T₁ = greenOpDecomp'`, `T₂ = greenOpDecomp''`, and
`D T₂ + c T₁ − σ T h = −h`. -/
theorem greenOp_ode {D c σ ρm ρp : ℝ} (hD : D ≠ 0) (hm : ρm < 0) (hp : 0 < ρp)
    (hrm : D * ρm ^ 2 + c * ρm - σ = 0) (hrp : D * ρp ^ 2 + c * ρp - σ = 0)
    {h : ℝ → ℝ} {B : ℝ} (hc : Continuous h) (hB : ∀ s, |h s| ≤ B) :
    (∀ ξ, HasDerivAt (greenOp D ρm ρp h) (greenOpDecomp' D ρm ρp h ξ) ξ) ∧
      (∀ ξ, HasDerivAt (greenOpDecomp' D ρm ρp h) (greenOpDecomp'' D ρm ρp h ξ) ξ) ∧
      ∀ ξ, D * greenOpDecomp'' D ρm ρp h ξ + c * greenOpDecomp' D ρm ρp h ξ -
        σ * greenOp D ρm ρp h ξ = -h ξ := by
  have heq : greenOp D ρm ρp h = greenOpDecomp D ρm ρp h :=
    funext (greenOp_eq_dec hm hp hc.measurable hB)
  refine ⟨fun ξ => heq ▸ hasDerivAt_greenOpDecomp D ρm ρp hc ξ,
    fun ξ => hasDerivAt_greenOpDecomp' D ρm ρp hc ξ, fun ξ => ?_⟩
  rw [heq]
  exact greenOpDecomp_ode hD (by linarith) hrm hrp h ξ

/-- `T h` is continuous for bounded measurable `h`. -/
theorem continuous_greenOp {D ρm ρp : ℝ} (hm : ρm < 0) (hp : 0 < ρp) {h : ℝ → ℝ} {B : ℝ}
    (hh : Measurable h) (hB : ∀ s, |h s| ≤ B) : Continuous (greenOp D ρm ρp h) := by
  have heq : greenOp D ρm ρp h = greenOpDecomp D ρm ρp h :=
    funext (greenOp_eq_dec hm hp hh hB)
  rw [heq]
  have hloc : ∀ (m : ℝ) (a b : ℝ), IntervalIntegrable (fun s => Real.exp (-(m * s)) * h s)
      volume a b := by
    intro m a b
    have hc : ContinuousOn (fun s => Real.exp (-(m * s))) (uIcc a b) := by fun_prop
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
    refine IntervalIntegrable.mono_fun' (g := fun _ => C * B) intervalIntegrable_const
      ((by fun_prop : Measurable fun s => Real.exp (-(m * s))).mul hh).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun s hs => ?_)
    change ‖Real.exp (-(m * s)) * h s‖ ≤ C * B
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hC s (uIoc_subset_uIcc hs)
    exact mul_le_mul h1 (hB s) (abs_nonneg _) ((abs_nonneg _).trans h1)
  unfold greenOpDecomp expConv
  have c1 := continuous_primitive (hloc ρm) 0
  have c2 := continuous_primitive (hloc ρp) 0
  fun_prop

end ReactionDiffusionLib.ODE

end
