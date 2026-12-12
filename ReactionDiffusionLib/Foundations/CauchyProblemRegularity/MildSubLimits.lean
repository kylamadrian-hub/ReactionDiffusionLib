/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MovingFrameMildSub
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildComPrinPositivity

/-!
# The limits that turn `dirichletSub_weighted_rect_ineq` into a mild subsolution inequality

From the rectangle inequality with the heat-kernel weight (`dirichletSub_weighted_rect_ineq`,
`MovingFrameMildSub`) we let `a → 0`, `R → ∞`, `η → 0` (dominated convergence with a
Gaussian bound, `ms_claimC`), change variables `w = Y(τ) + y` (`ms_cv`), and let `τ₂ → T`,
`τ₁ → 0` (the scaled form `scaledHeatConv` of the heat convolution is continuous in `τ` up to
`τ = T`, where it equals the value of the function). The result `movingDirichletSub_isMildSub` is
the hypothesis `hmild` of `cauchy_ge_of_mildSub` (`MildComPrinPositivity`) for
`V(τ, w) = v(τ, max (w − Y τ) 0)` (`dirichletSubFixedFrame`).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-! ## Elementary facts -/

lemma smoothTrunc_ge {η r : ℝ} (hη : 0 < η) : r - 2 * η ≤ smoothTrunc η r := by
  by_cases h : r ≤ 2 * η
  · linarith [smoothTrunc_nonneg hη r]
  · rw [not_le] at h
    unfold smoothTrunc
    rw [max_eq_left (by linarith), max_eq_left (by linarith), le_div_iff₀ (by positivity)]
    nlinarith

lemma smoothTrunc_sub_le {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) : |smoothTrunc η r - r| ≤ 2 * η := by
  rw [abs_le]
  constructor
  · linarith [smoothTrunc_ge (r := r) hη]
  · linarith [smoothTrunc_le_self hη hr]

lemma smoothTrunc'_eq_one {η r : ℝ} (hη : 0 < η) (hr : 2 * η ≤ r) : smoothTrunc' η r = 1 := by
  unfold smoothTrunc'
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  field_simp
  ring

/-- The sequence `η_n = 1/(n+1)`. -/
lemma tendsto_one_div_add_one : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma one_div_add_one_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity

private lemma ms_trn_tendsto {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => smoothTrunc (1 / ((n : ℝ) + 1)) r) atTop (𝓝 r) := by
  have h2 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_one.const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h2
  rw [Real.norm_eq_abs]
  exact smoothTrunc_sub_le (one_div_add_one_pos n) hr

private lemma ms_trn'_eventually {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, smoothTrunc' (1 / ((n : ℝ) + 1)) r = 1 := by
  have h2 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_one.const_mul 2
  filter_upwards [h2.eventually (gt_mem_nhds hr)] with n hn
  exact smoothTrunc'_eq_one (one_div_add_one_pos n) hn.le

lemma dirichletCutoff_bounds {R y : ℝ} (hR : 1 ≤ R) (hy0 : 0 ≤ y) (hyR : y ≤ R) :
    0 ≤ dirichletCutoff R y ∧ dirichletCutoff R y ≤ 1 ∧ |dirichletCutoff' R y| ≤ 3 ∧
    |dirichletCutoff'' R y| ≤ 6 := by
  have hR0 : 0 < R := by linarith
  have h1 : 0 ≤ 1 - y / R := by rw [sub_nonneg, div_le_one hR0]; exact hyR
  have h2 : 1 - y / R ≤ 1 := by have := div_nonneg hy0 hR0.le; linarith
  have hinv : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
  refine ⟨by unfold dirichletCutoff; positivity, ?_, ?_, ?_⟩
  · unfold dirichletCutoff; exact pow_le_one₀ h1 h2
  · unfold dirichletCutoff'
    have hq1 : (1 - y / R) ^ 2 ≤ 1 := pow_le_one₀ h1 h2
    have h3R : 3 / R ≤ 3 := div_le_self (by norm_num) hR
    have e : -3 / R * (1 - y / R) ^ 2 = -(3 / R * (1 - y / R) ^ 2) := by ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    calc 3 / R * (1 - y / R) ^ 2 ≤ 3 * 1 := mul_le_mul h3R hq1 (by positivity) (by norm_num)
      _ = 3 := by ring
  · unfold dirichletCutoff''
    rw [abs_div, abs_mul, abs_of_nonneg h1, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ R ^ 2 := by nlinarith
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    nlinarith

lemma dirichletCutoff_tendsto (y : ℝ) :
    Tendsto (fun n : ℕ => dirichletCutoff ((n : ℝ) + 1) y) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => dirichletCutoff' ((n : ℝ) + 1) y) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => dirichletCutoff'' ((n : ℝ) + 1) y) atTop (𝓝 0) := by
  have hq : Tendsto (fun n : ℕ => y / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_one.const_mul y
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    ring
  have hb : Tendsto (fun n : ℕ => 1 - y / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using hq.const_sub 1
  refine ⟨?_, ?_, ?_⟩
  · unfold dirichletCutoff; simpa using hb.pow 3
  · unfold dirichletCutoff'
    have := (tendsto_one_div_add_one.const_mul (-3)).mul (hb.pow 2)
    simp only [mul_zero, zero_mul] at this
    refine this.congr fun n => ?_
    ring
  · unfold dirichletCutoff''
    have := ((hb.const_mul 6).mul (tendsto_one_div_add_one.pow 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div_pow]
    ring

/-- Bound of the right-hand integrand. -/
private lemma ms_rhs_bound {L P β χ χ' χ'' t t' S Bβ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hχ' : |χ'| ≤ 3)
    (hχ'' : |χ''| ≤ 6) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht'0 : 0 ≤ t') (ht'1 : t' ≤ 1)
    (hS : |S| ≤ 2) (hβ : |β| ≤ Bβ) :
    |(L * χ + 2 * P * χ' + χ'' - β * χ') * t + χ * t' * S| ≤ |L| + 8 + 3 * Bβ + 6 * |P| := by
  have hA : |L * χ + 2 * P * χ' + χ'' - β * χ'| ≤ |L| + 6 * |P| + 6 + 3 * Bβ := by
    have e1 : |L * χ| ≤ |L| := by
      rw [abs_mul, abs_of_nonneg hχ0]; exact mul_le_of_le_one_right (abs_nonneg _) hχ1
    have e2 : |2 * P * χ'| ≤ 6 * |P| := by
      rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg P, abs_nonneg χ']
    have e3 : |β * χ'| ≤ 3 * Bβ := by
      rw [abs_mul]; nlinarith [abs_nonneg β, abs_nonneg χ']
    calc |L * χ + 2 * P * χ' + χ'' - β * χ'|
        ≤ |L * χ + 2 * P * χ' + χ''| + |β * χ'| := abs_sub _ _
      _ ≤ |L * χ + 2 * P * χ'| + |χ''| + |β * χ'| := by gcongr; exact abs_add_le _ _
      _ ≤ |L * χ| + |2 * P * χ'| + |χ''| + |β * χ'| := by gcongr; exact abs_add_le _ _
      _ ≤ |L| + 6 * |P| + 6 + 3 * Bβ := by linarith
  have hB : |χ * t' * S| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_nonneg ht'0]
    calc χ * t' * |S| ≤ 1 * 1 * 2 := by gcongr
      _ = 2 := by ring
  calc |(L * χ + 2 * P * χ' + χ'' - β * χ') * t + χ * t' * S|
      ≤ |(L * χ + 2 * P * χ' + χ'' - β * χ') * t| + |χ * t' * S| := abs_add_le _ _
    _ ≤ (|L| + 6 * |P| + 6 + 3 * Bβ) * 1 + 2 := by
        gcongr
        rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_mul hA ht1 ht0 ((abs_nonneg _).trans hA)
    _ = |L| + 8 + 3 * Bβ + 6 * |P| := by ring

/-! ## Gaussian domination, change of variables, scaled convolution -/

lemma heatWeight_gauss {L T z τ₁ τ₂ BY : ℝ} {Y : ℝ → ℝ} (h12 : τ₁ ≤ τ₂) (hτ₂ : τ₂ < T)
    (hBY : ∀ τ ∈ Icc τ₁ τ₂, |Y τ| ≤ BY) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ τ ∈ Icc τ₁ τ₂, ∀ y : ℝ,
      heatWeight L T z Y (τ, y) ≤ A * (1 + |y|) * Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) ∧
      heatWeight L T z Y (τ, y) * |heatWeightLogDerivY T z Y (τ, y)| ≤
        A * (1 + |y|) * Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) := by
  have hs₁p : 0 < T - τ₂ := by linarith
  have hs₂p : 0 < T - τ₁ := by linarith
  have hBY0 : 0 ≤ BY := (abs_nonneg _).trans (hBY τ₁ ⟨le_rfl, h12⟩)
  set Cc := |z| + BY with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set A₀ := Real.exp (|L| * (T - τ₁) + Cc ^ 2 / (4 * (T - τ₂))) /
    Real.sqrt (4 * Real.pi * (T - τ₂)) with hA₀def
  have hA₀ : 0 ≤ A₀ := by positivity
  refine ⟨A₀ * (1 + (Cc + 1) / (2 * (T - τ₂))), by positivity, fun τ hτ y => ?_⟩
  have hs1 : T - τ₂ ≤ T - τ := by linarith [hτ.2]
  have hs2 : T - τ ≤ T - τ₁ := by linarith [hτ.1]
  have hsp : 0 < T - τ := by linarith
  have hcC : |z - Y τ| ≤ Cc := by
    calc |z - Y τ| ≤ |z| + |Y τ| := abs_sub _ _
      _ ≤ Cc := by linarith [hBY τ hτ]
  have hc2 : (z - Y τ) ^ 2 ≤ Cc ^ 2 := by
    rw [← sq_abs (z - Y τ)]; exact pow_le_pow_left₀ (abs_nonneg _) hcC 2
  set e := Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) with he
  have he0 : 0 < e := Real.exp_pos _
  have hK : heatWeight L T z Y (τ, y) ≤ A₀ * e := by
    unfold heatWeight
    simp only
    have h1 : y ^ 2 / 2 - (z - Y τ) ^ 2 ≤ (z - Y τ - y) ^ 2 := by
      nlinarith [sq_nonneg (z - Y τ - y / 2)]
    have h2 : (y ^ 2 / 2 - (z - Y τ) ^ 2) / (4 * (T - τ)) ≤ (z - Y τ - y) ^ 2 / (4 * (T - τ)) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (y ^ 2 / 2 - (z - Y τ) ^ 2) / (4 * (T - τ)) =
        y ^ 2 / (8 * (T - τ)) - (z - Y τ) ^ 2 / (4 * (T - τ)) := by
      field_simp; ring
    have h4 : y ^ 2 / (8 * (T - τ₁)) ≤ y ^ 2 / (8 * (T - τ)) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
    have h5 : (z - Y τ) ^ 2 / (4 * (T - τ)) ≤ Cc ^ 2 / (4 * (T - τ₂)) :=
      div_le_div₀ (by positivity) hc2 (by positivity) (by linarith)
    have h6 : -(L * (T - τ)) ≤ |L| * (T - τ₁) := by
      nlinarith [neg_abs_le L, abs_nonneg L]
    have h7 : -(1 / (8 * (T - τ₁))) * y ^ 2 = -(y ^ 2 / (8 * (T - τ₁))) := by ring
    have hexp : -(L * (T - τ)) - (z - Y τ - y) ^ 2 / (4 * (T - τ)) ≤
        (|L| * (T - τ₁) + Cc ^ 2 / (4 * (T - τ₂))) + -(1 / (8 * (T - τ₁))) * y ^ 2 := by
      rw [h7]; linarith
    rw [hA₀def, he, div_mul_eq_mul_div, ← Real.exp_add]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 hexp)
      (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  have hP : |heatWeightLogDerivY T z Y (τ, y)| ≤ (Cc + 1) / (2 * (T - τ₂)) * (1 + |y|) := by
    unfold heatWeightLogDerivY
    simp only
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (T - τ))]
    have hnum : |z - Y τ - y| ≤ Cc + |y| := (abs_sub _ _).trans (by linarith)
    calc |z - Y τ - y| / (2 * (T - τ)) ≤ (Cc + |y|) / (2 * (T - τ₂)) :=
          div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
      _ ≤ (Cc + 1) * (1 + |y|) / (2 * (T - τ₂)) := by
          gcongr; nlinarith [abs_nonneg y]
      _ = (Cc + 1) / (2 * (T - τ₂)) * (1 + |y|) := by ring
  have hK0 := heatWeight_nonneg L T z Y (τ, y)
  have hy1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hq0 : 0 ≤ (Cc + 1) / (2 * (T - τ₂)) := by positivity
  constructor
  · calc heatWeight L T z Y (τ, y) ≤ A₀ * e := hK
      _ ≤ A₀ * (1 + (Cc + 1) / (2 * (T - τ₂))) * (1 + |y|) * e := by
          have : A₀ ≤ A₀ * (1 + (Cc + 1) / (2 * (T - τ₂))) * (1 + |y|) := by
            nlinarith [mul_nonneg hA₀ hq0, mul_nonneg (mul_nonneg hA₀ hq0) (abs_nonneg y)]
          exact mul_le_mul_of_nonneg_right this he0.le
  · calc heatWeight L T z Y (τ, y) * |heatWeightLogDerivY T z Y (τ, y)|
        ≤ (A₀ * e) * ((Cc + 1) / (2 * (T - τ₂)) * (1 + |y|)) :=
          mul_le_mul hK hP (abs_nonneg _) (by positivity)
      _ ≤ A₀ * (1 + (Cc + 1) / (2 * (T - τ₂))) * (1 + |y|) * e := by
          have h0 : 0 ≤ A₀ * e * (1 + |y|) := by positivity
          nlinarith

lemma ms_gauss_integrable {b A : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => A * (1 + |y|) * Real.exp (-b * y ^ 2)) := by
  have h1 := integrable_exp_neg_mul_sq hb
  have h2 := (integrable_mul_exp_neg_mul_sq hb).norm
  have : (fun y : ℝ => A * (1 + |y|) * Real.exp (-b * y ^ 2)) =
      fun y => A * (Real.exp (-b * y ^ 2) + ‖y * Real.exp (-b * y ^ 2)‖) := by
    funext y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    ring
  rw [this]
  exact (h1.add h2).const_mul A

/-- **Change of variables** `w = Y(τ) + y` (moving frame to fixed frame). -/
private lemma ms_cv {L T z τ : ℝ} {Y : ℝ → ℝ} (F : ℝ → ℝ) (hF0 : F 0 = 0) :
    ∫ y, (Ioi 0).indicator (fun y => heatWeight L T z Y (τ, y) * F y) y =
      Real.exp (-(L * (T - τ))) * ∫ w, heatKernel (T - τ) (z - w) * F (max (w - Y τ) 0) := by
  have h1 : ∫ w, heatKernel (T - τ) (z - w) * F (max (w - Y τ) 0) =
      ∫ y, heatKernel (T - τ) (z - Y τ - y) * F (max y 0) := by
    rw [← integral_add_right_eq_self
      (fun w => heatKernel (T - τ) (z - w) * F (max (w - Y τ) 0)) (Y τ)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [add_sub_cancel_right, show z - (y + Y τ) = z - Y τ - y by ring]
  rw [h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : 0 < y
  · rw [indicator_of_mem (show y ∈ Ioi 0 from hy), heatWeight_eq]
    simp only [max_eq_left hy.le]
    ring
  · rw [indicator_of_notMem (show y ∉ Ioi 0 from hy)]
    simp only [max_eq_right (not_lt.1 hy), hF0, mul_zero]

/-- The heat convolution in scaled form: `∫ G(1, t) V(τ, z − √(T − τ) t) dt`. -/
@[expose] noncomputable def scaledHeatConv (V : ℝ × ℝ → ℝ) (T z τ : ℝ) : ℝ :=
  ∫ t, heatKernel 1 t * V (τ, z - Real.sqrt (T - τ) * t)

private lemma ms_hk_scale {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Real.sqrt s * heatKernel s (Real.sqrt s * t) = heatKernel 1 t := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  unfold heatKernel
  rw [mul_pow, Real.sq_sqrt hs.le, show -(s * t ^ 2) / (4 * s) = -t ^ 2 / (4 * 1) by
    field_simp, show 4 * Real.pi * s = (4 * Real.pi * 1) * s by ring,
    Real.sqrt_mul (by positivity) s]
  field_simp

private lemma ms_hk_integral_one : ∫ t, heatKernel 1 t = 1 := by
  have h := Heat.integral_heatKernel_sub one_pos 0
  have e : (fun z : ℝ => heatKernel 1 (0 - z)) = fun t => heatKernel 1 t := by
    funext t; rw [zero_sub, Heat.heatKernel_neg]
  rw [e] at h
  exact h

private lemma ms_hk_integrable_one : Integrable (fun t => heatKernel 1 t) := by
  refine (Heat.integrable_heatKernel_sub one_pos 0).congr (ae_of_all _ fun t => ?_)
  simp only
  rw [zero_sub, Heat.heatKernel_neg]

lemma scaledHeatConv_eq {V : ℝ × ℝ → ℝ} {T z τ : ℝ} (hτ : τ < T) :
    ∫ w, heatKernel (T - τ) (z - w) * V (τ, w) = scaledHeatConv V T z τ := by
  have hs : 0 < T - τ := sub_pos.2 hτ
  set c := Real.sqrt (T - τ) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 hs
  have h1 : ∫ w, heatKernel (T - τ) (z - w) * V (τ, w) =
      ∫ u, heatKernel (T - τ) u * V (τ, z - u) := by
    rw [← integral_sub_left_eq_self (fun u => heatKernel (T - τ) u * V (τ, z - u)) volume z]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [sub_sub_cancel]
  have h2 := Measure.integral_comp_mul_left (fun u => heatKernel (T - τ) u * V (τ, z - u)) c
  rw [smul_eq_mul, abs_of_pos (inv_pos.2 hc)] at h2
  have h3 : ∫ u, heatKernel (T - τ) u * V (τ, z - u) =
      c * ∫ t, heatKernel (T - τ) (c * t) * V (τ, z - c * t) := by
    rw [h2]; field_simp
  rw [h1, h3, ← integral_const_mul]
  unfold scaledHeatConv
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← mul_assoc, hcdef, ms_hk_scale hs]

lemma scaledHeatConv_self {V : ℝ × ℝ → ℝ} {T z : ℝ} : scaledHeatConv V T z T = V (T, z) := by
  unfold scaledHeatConv
  simp only [sub_self, Real.sqrt_zero, zero_mul, sub_zero]
  rw [integral_mul_const, ms_hk_integral_one, one_mul]

lemma scaledHeatConv_continuous {V : ℝ × ℝ → ℝ} {B : ℝ} (hV : Continuous V) (hB : ∀ q, |V q| ≤ B)
    (T z : ℝ) : Continuous (scaledHeatConv V T z) := by
  have hGc : Continuous (fun t => heatKernel 1 t) := by
    exact (Heat.continuous_heatKernel _)
  refine continuous_of_dominated (bound := fun t => heatKernel 1 t * B) (fun τ => ?_)
    (fun τ => ae_of_all _ fun t => ?_) (ms_hk_integrable_one.mul_const B) (ae_of_all _ fun t => ?_)
  · exact (hGc.mul (hV.comp (continuous_const.prodMk
      (continuous_const.sub (continuous_const.mul continuous_id))))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hB _) (Heat.heatKernel_nonneg _ _)
  · exact continuous_const.mul (hV.comp (continuous_id.prodMk (continuous_const.sub
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const))))

/-- Choice of `a`: `v ≤ η` near the boundary `y = 0`, uniformly on a compact time interval. -/
private lemma ms_small_a {v : ℝ × ℝ → ℝ} {τ₁ τ₂ η : ℝ} (hc : ContinuousOn v (Ici 0 ×ˢ Ici 0))
    (hτ₁ : 0 ≤ τ₁) (hb : ∀ t, 0 ≤ t → v (t, 0) = 0) (hη : 0 < η) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc 0 a, v (τ, y) ≤ η := by
  have hK : IsCompact (Icc τ₁ τ₂ ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc τ₁ τ₂ ×ˢ Icc (0 : ℝ) 1 ⊆ Ici 0 ×ˢ Ici 0 := fun q hq =>
    ⟨hτ₁.trans hq.1.1, hq.2.1⟩
  have hu := hK.uniformContinuousOn_of_continuous (hc.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hδu⟩ := hu η hη
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun τ hτ y hy => ?_⟩
  have hy1 : y ≤ 1 := hy.2.trans (min_le_right _ _)
  have hyδ : y < δ := lt_of_le_of_lt (hy.2.trans (min_le_left _ _)) (by linarith)
  have h := hδu (τ, y) ⟨hτ, ⟨hy.1, hy1⟩⟩ (τ, 0) ⟨hτ, ⟨le_rfl, zero_le_one⟩⟩ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero,
      abs_of_nonneg hy.1]
    exact max_lt hδ hyδ)
  rw [hb τ (hτ₁.trans hτ.1), Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h.le

/-! ## Claim C: `a → 0`, `R → ∞`, `η → 0` -/

private lemma ms_toIndicator {F : ℝ → ℝ} {a R : ℝ} (ha : 0 < a) (haR : a ≤ R)
    (hF : ∀ y ∈ Ioc 0 a, F y = 0) : ∫ y in a..R, F y = ∫ y, (Ioc 0 R).indicator F y := by
  rw [intervalIntegral.integral_of_le haR, integral_indicator measurableSet_Ioc]
  exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_left ha.le) fun y hy => hF y ⟨hy.1.1, not_lt.1 fun h => hy.2 ⟨h, hy.1.2⟩⟩).symm

lemma smoothTrunc'_continuous (η : ℝ) : Continuous
    (smoothTrunc' η) := by unfold smoothTrunc'; fun_prop

private lemma msChi_continuous (R : ℝ) : Continuous
    (dirichletCutoff R) := by unfold dirichletCutoff; fun_prop
private lemma msChi'_continuous (R : ℝ) : Continuous
    (dirichletCutoff' R) := by unfold dirichletCutoff'; fun_prop
private lemma msChi''_continuous (R : ℝ) : Continuous
    (dirichletCutoff'' R) := by unfold dirichletCutoff''; fun_prop

lemma heatWeight_continuous_y {L T z τ : ℝ} {Y : ℝ → ℝ} (hτ : τ < T) :
    Continuous (fun y => heatWeight L T z Y (τ, y)) :=
  continuous_iff_continuousAt.2 fun y => (heatWeight_hasDerivAt_y hτ y).continuousAt

lemma heatWeightLogDerivY_continuous_y {T z τ : ℝ} {Y : ℝ → ℝ} : Continuous
    (fun y => heatWeightLogDerivY T z Y (τ, y)) := by
  change Continuous fun y : ℝ => (z - Y τ - y) / (2 * (T - τ)); fun_prop

private theorem ms_claimC {v : ℝ × ℝ → ℝ} {g β Y : ℝ → ℝ} {L T z τ₁ τ₂ : ℝ}
    (hsub : ∀ t₀, 0 < t₀ → IsAESub (fun r => β r.1) (fun r z => g r.2 * z - z ^ 2) v t₀)
    (hc : ContinuousOn v (Ici 0 ×ˢ Ici 0)) (hb : ∀ t, 0 ≤ t → v (t, 0) = 0)
    (h01 : ∀ t y, 0 ≤ t → 0 ≤ y → 0 ≤ v (t, y) ∧ v (t, y) ≤ 1)
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hY : ∀ τ, 0 < τ → HasDerivAt Y (β τ) τ) (hβ : ContinuousOn β (Ioi 0))
    (hτ₁ : 0 < τ₁) (h12 : τ₁ ≤ τ₂) (hτ₂ : τ₂ < T) :
    (∫ y, (Ioi 0).indicator (fun y => heatWeight L T z Y (τ₂, y) * v (τ₂, y)) y) -
      (∫ y, (Ioi 0).indicator (fun y => heatWeight L T z Y (τ₁, y) * v (τ₁, y)) y) ≤
    ∫ τ in τ₁..τ₂, ∫ y, (Ioi 0).indicator (fun y => heatWeight L T z Y (τ, y) *
      (L * v (τ, y) + (g y * v (τ, y) - v (τ, y) ^ 2))) y := by
  have hIc : IsCompact (Icc τ₁ τ₂) := isCompact_Icc
  have hτpos : ∀ τ ∈ Icc τ₁ τ₂, 0 < τ := fun τ hτ => hτ₁.trans_le hτ.1
  have hτT : ∀ τ ∈ Icc τ₁ τ₂, τ < T := fun τ hτ => hτ.2.trans_lt hτ₂
  have hYc : ContinuousOn Y (Icc τ₁ τ₂) := fun τ hτ =>
    (hY τ (hτpos τ hτ)).continuousAt.continuousWithinAt
  have hβc : ContinuousOn β (Icc τ₁ τ₂) := hβ.mono fun τ hτ => hτpos τ hτ
  obtain ⟨BY, hBY⟩ := hIc.exists_bound_of_continuousOn hYc
  obtain ⟨Bβ, hBβ⟩ := hIc.exists_bound_of_continuousOn hβc
  have hBβ' : ∀ τ ∈ Icc τ₁ τ₂, |β τ| ≤ Bβ := fun τ hτ => by
    simpa [Real.norm_eq_abs] using hBβ τ hτ
  have hBβ0 : 0 ≤ Bβ := (abs_nonneg _).trans (hBβ' τ₁ ⟨le_rfl, h12⟩)
  obtain ⟨A, hA0, hA⟩ := heatWeight_gauss (L := L) (z := z) h12 hτ₂
    (fun τ hτ => by simpa [Real.norm_eq_abs] using hBY τ hτ)
  have hb0 : 0 < 1 / (8 * (T - τ₁)) := by
    have : 0 < T - τ₁ := by linarith
    positivity
  set C₀ := |L| + 8 + 3 * Bβ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set D : ℝ → ℝ := fun y => (C₀ + 6) * A * (1 + |y|) *
    Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) with hD
  have hDi : Integrable D := ms_gauss_integrable hb0
  have hD0 : ∀ y, 0 ≤ D y := fun y => by simp only [hD]; positivity
  have hKD : ∀ τ ∈ Icc τ₁ τ₂, ∀ y, heatWeight L T z Y (τ, y) ≤ D y := fun τ hτ y => by
    have h1 := (hA τ hτ y).1
    have : A * (1 + |y|) * Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) ≤ D y := by
      simp only [hD]
      have : 0 ≤ A * (1 + |y|) * Real.exp (-(1 / (8 * (T - τ₁))) * y ^ 2) := by positivity
      nlinarith
    linarith
  have hKPD : ∀ τ ∈ Icc τ₁ τ₂, ∀ y,
      heatWeight L T z Y (τ, y) * (C₀ + 6 * |heatWeightLogDerivY T z Y (τ, y)|) ≤ D y :=
          fun τ hτ y => by
    have h1 := (hA τ hτ y).1
    have h2 := (hA τ hτ y).2
    simp only [hD]
    nlinarith [heatWeight_nonneg L T z Y (τ, y)]
  -- the sequence of truncation levels and boundary layers
  have hsmall : ∀ n : ℕ, ∃ a, 0 < a ∧ a ≤ 1 ∧
      ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Icc 0 a, v (τ, y) ≤ 1 / ((n : ℝ) + 1) :=
    fun n => ms_small_a hc hτ₁.le hb (one_div_add_one_pos n)
  choose a ha0 ha1 hav using hsmall
  have hR1 : ∀ n : ℕ, (1:ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  -- the integrands
  set FL : ℕ → ℝ → ℝ → ℝ := fun n τ y => heatWeight L T z Y (τ, y) *
      dirichletCutoff ((n : ℝ) + 1) y *
    smoothTrunc (1 / ((n : ℝ) + 1)) (v (τ, y)) with hFL
  set FR : ℕ → ℝ → ℝ → ℝ := fun n τ y => heatWeight L T z Y (τ, y) *
    ((L * dirichletCutoff ((n : ℝ) + 1) y + 2 * heatWeightLogDerivY T z Y (τ, y) * dirichletCutoff'
        ((n : ℝ) + 1) y +
      dirichletCutoff'' ((n : ℝ) + 1) y - β τ * dirichletCutoff' ((n : ℝ) + 1) y) * smoothTrunc
          (1 / ((n : ℝ) + 1)) (v (τ, y)) +
      dirichletCutoff ((n : ℝ) + 1) y * smoothTrunc' (1 / ((n : ℝ) + 1)) (v (τ, y)) *
        (g y * v (τ, y) - v (τ, y) ^ 2)) with hFR
  set fL : ℝ → ℝ → ℝ := fun τ y => heatWeight L T z Y (τ, y) * v (τ, y) with hfL
  set fR : ℝ → ℝ → ℝ := fun τ y => heatWeight L T z Y (τ, y) *
    (L * v (τ, y) + (g y * v (τ, y) - v (τ, y) ^ 2)) with hfR
  -- the inequality for each `n`
  have hineq : ∀ n : ℕ, (∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ₂) y) -
      (∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ₁) y) ≤
      ∫ τ in τ₁..τ₂, ∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y := by
    intro n
    obtain ⟨vt, vy, vyy, hd, hi⟩ := hsub (τ₁ / 2) (by positivity)
    have hsub' : ∀ᵐ q ∂(volume.restrict (quadrant (τ₁ / 2))),
        vt q - vyy q - β q.1 * vy q ≤ g q.2 * v q - v q ^ 2 := by
      filter_upwards [hi] with q hq
      linarith
    have haR : a n ≤ (n : ℝ) + 1 := (ha1 n).trans (hR1 n)
    have hsubR : Icc τ₁ τ₂ ×ˢ Icc (a n) ((n : ℝ) + 1) ⊆ Ici 0 ×ˢ Ici 0 := fun q hq =>
      ⟨hτ₁.le.trans hq.1.1, (ha0 n).le.trans hq.2.1⟩
    have hvm : AEStronglyMeasurable v (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc (a n) ((n : ℝ) + 1))) :=
      (hc.mono hsubR).aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
    have hSm : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2 * v q - v q ^ 2)
        (volume.restrict (Icc τ₁ τ₂ ×ˢ Icc (a n) ((n : ℝ) + 1))) :=
      ((hg.comp measurable_snd).aestronglyMeasurable.mul hvm).sub (hvm.pow 2)
    have hSb : ∀ q ∈ Icc τ₁ τ₂ ×ˢ Icc (a n) ((n : ℝ) + 1), |g q.2 * v q - v q ^ 2| ≤ 2 :=
      fun q hq => by
        obtain ⟨h1, h2⟩ := h01 q.1 q.2 (hsubR hq).1 (hsubR hq).2
        have := hg01 q.2
        rw [abs_le]; constructor <;> nlinarith
    have h := dirichletSub_weighted_rect_ineq (v := v) (S := fun q => g q.2 * v q - v q ^ 2)
        (β := β) (Y := Y)
      (L := L) (T := T) (z := z) hd hsub' (by linarith : τ₁ / 2 < τ₁) h12 hτ₂ (ha0 n) haR
      (one_div_add_one_pos n) hSm hSb hβc (fun τ hτ => hY τ (hτpos τ hτ))
      (fun τ hτ => hav n τ hτ (a n) ⟨(ha0 n).le, le_rfl⟩)
    have hzero : ∀ τ ∈ Icc τ₁ τ₂, ∀ y ∈ Ioc 0 (a n),
        smoothTrunc (1 / ((n : ℝ) + 1)) (v (τ, y)) = 0 ∧ smoothTrunc' (1 / ((n : ℝ) + 1))
            (v (τ, y)) = 0 :=
      fun τ hτ y hy => ⟨smoothTrunc_eq_zero (one_div_add_one_pos n) (hav n τ hτ y ⟨hy.1.le, hy.2⟩),
        smoothTrunc'_eq_zero (one_div_add_one_pos n) (hav n τ hτ y ⟨hy.1.le, hy.2⟩)⟩
    have hcL : ∀ τ ∈ Icc τ₁ τ₂, ∫ y in (a n)..((n : ℝ) + 1), heatWeight L T z Y (τ, y) *
        dirichletCutoff ((n : ℝ) + 1) y * smoothTrunc (1 / ((n : ℝ) + 1)) (v (τ, y)) =
        ∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ) y := fun τ hτ =>
      ms_toIndicator (ha0 n) haR fun y hy => by
        simp only [(hzero τ hτ y hy).1, mul_zero]
    have hcR : ∀ τ ∈ Icc τ₁ τ₂, ∫ y in (a n)..((n : ℝ) + 1), heatWeight L T z Y (τ, y) *
        ((L * dirichletCutoff ((n : ℝ) + 1) y + 2 * heatWeightLogDerivY T z Y (τ, y) *
            dirichletCutoff' ((n : ℝ) + 1) y +
          dirichletCutoff'' ((n : ℝ) + 1) y - β τ * dirichletCutoff' ((n : ℝ) + 1) y) *
            smoothTrunc (1 / ((n : ℝ) + 1)) (v (τ, y)) +
          dirichletCutoff ((n : ℝ) + 1) y * smoothTrunc' (1 / ((n : ℝ) + 1)) (v (τ, y)) *
            (g (τ, y).2 * v (τ, y) - v (τ, y) ^ 2)) =
        ∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y := fun τ hτ =>
      ms_toIndicator (ha0 n) haR fun y hy => by
        simp only [(hzero τ hτ y hy).1, (hzero τ hτ y hy).2, mul_zero, zero_mul, add_zero]
    rw [hcL τ₂ ⟨h12, le_rfl⟩, hcL τ₁ ⟨le_rfl, h12⟩] at h
    refine h.trans_eq (intervalIntegral.integral_congr fun τ hτ => ?_)
    rw [uIcc_of_le h12] at hτ
    exact hcR τ hτ
  -- measurability in `y`
  have hvy : ∀ τ ∈ Icc τ₁ τ₂, ∀ R : ℝ, ContinuousOn (fun y => v (τ, y)) (Ioc 0 R) :=
    fun τ hτ R => continuousOn_slice_y hc (fun y hy => ⟨(hτpos τ hτ).le, hy.1.le⟩)
  have hmeasL : ∀ τ ∈ Icc τ₁ τ₂, ∀ n : ℕ,
      AEStronglyMeasurable ((Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ)) volume := by
    intro τ hτ n
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    simp only [hFL]
    exact (((heatWeight_continuous_y (hτT τ hτ)).continuousOn).mul
      (msChi_continuous _).continuousOn).mul
      ((smoothTrunc_lipschitz (one_div_add_one_pos n)).continuous.comp_continuousOn (hvy τ hτ _))
  have hmeasR : ∀ τ ∈ Icc τ₁ τ₂, ∀ n : ℕ,
      AEStronglyMeasurable ((Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ)) volume := by
    intro τ hτ n
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    simp only [hFR]
    have hv := hvy τ hτ ((n : ℝ) + 1)
    have hvm := hv.aestronglyMeasurable (μ := volume) measurableSet_Ioc
    have hK := ((heatWeight_continuous_y (L := L) (z := z) (Y := Y) (hτT τ hτ)).continuousOn
      (s := Ioc 0 ((n : ℝ) + 1))).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    have hP := ((heatWeightLogDerivY_continuous_y (T := T) (z := z) (Y := Y) (τ := τ)).continuousOn
      (s := Ioc 0 ((n : ℝ) + 1))).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    have hχ := ((msChi_continuous ((n : ℝ) + 1)).continuousOn
      (s := Ioc 0 ((n : ℝ) + 1))).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    have hχ' := ((msChi'_continuous ((n : ℝ) + 1)).continuousOn
      (s := Ioc 0 ((n : ℝ) + 1))).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    have hχ'' := ((msChi''_continuous ((n : ℝ) + 1)).continuousOn
      (s := Ioc 0 ((n : ℝ) + 1))).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    have htrn := ((smoothTrunc_lipschitz (one_div_add_one_pos n)).continuous.comp_continuousOn
      hv).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    have htrn' := ((smoothTrunc'_continuous (1 / ((n : ℝ) + 1))).comp_continuousOn
      hv).aestronglyMeasurable (μ := volume) measurableSet_Ioc
    exact hK.mul (((((aestronglyMeasurable_const.mul hχ).add
      ((aestronglyMeasurable_const.mul hP).mul hχ')).add hχ'').sub
      (aestronglyMeasurable_const.mul hχ')).mul htrn |>.add
      ((hχ.mul htrn').mul ((hg.aestronglyMeasurable.mul hvm).sub (hvm.pow 2))))
  -- pointwise limits
  have hlimL : ∀ τ ∈ Icc τ₁ τ₂, ∀ y, Tendsto
      (fun n : ℕ => (Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ) y) atTop
      (𝓝 ((Ioi 0).indicator (fL τ) y)) := by
    intro τ hτ y
    by_cases hy : 0 < y
    · have hev : ∀ᶠ n : ℕ in atTop, FL n τ y = (Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ) y := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop y] with n hn
        exact (indicator_of_mem (show y ∈ Ioc 0 ((n : ℝ) + 1) from ⟨hy, by linarith⟩) _).symm
      rw [indicator_of_mem (show y ∈ Ioi 0 from hy)]
      refine Tendsto.congr' hev ?_
      have h1 := (dirichletCutoff_tendsto y).1
      have h2 := ms_trn_tendsto (h01 τ y (hτpos τ hτ).le hy.le).1
      have := ((tendsto_const_nhds (x := heatWeight L T z Y (τ, y))).mul h1).mul h2
      simpa [hFL, hfL] using this
    · have h0 : ∀ n : ℕ, (Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ) y = 0 := fun n =>
        indicator_of_notMem (show y ∉ Ioc 0 ((n : ℝ) + 1) from fun h => hy h.1) _
      simp only [h0, indicator_of_notMem (show y ∉ Ioi 0 from hy)]
      exact tendsto_const_nhds
  have hlimR : ∀ τ ∈ Icc τ₁ τ₂, ∀ y, Tendsto
      (fun n : ℕ => (Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y) atTop
      (𝓝 ((Ioi 0).indicator (fR τ) y)) := by
    intro τ hτ y
    by_cases hy : 0 < y
    · have hev : ∀ᶠ n : ℕ in atTop, FR n τ y = (Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop y] with n hn
        exact (indicator_of_mem (show y ∈ Ioc 0 ((n : ℝ) + 1) from ⟨hy, by linarith⟩) _).symm
      rw [indicator_of_mem (show y ∈ Ioi 0 from hy)]
      refine Tendsto.congr' hev ?_
      obtain ⟨h1, h2, h3⟩ := dirichletCutoff_tendsto y
      have hv01 := h01 τ y (hτpos τ hτ).le hy.le
      have h4 := ms_trn_tendsto hv01.1
      have h5 : Tendsto (fun n : ℕ => smoothTrunc' (1 / ((n : ℝ) + 1)) (v (τ, y)) *
          (g y * v (τ, y) - v (τ, y) ^ 2)) atTop (𝓝 (g y * v (τ, y) - v (τ, y) ^ 2)) := by
        rcases hv01.1.lt_or_eq with hvpos | hv0
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [ms_trn'_eventually hvpos] with n hn
          rw [hn, one_mul]
        · rw [← hv0]; simp
      have key := (tendsto_const_nhds (x := heatWeight L T z Y (τ, y))).mul
        ((((((tendsto_const_nhds (x := L)).mul h1).add
          ((tendsto_const_nhds (x := 2 * heatWeightLogDerivY T z Y (τ, y))).mul h2)).add h3).sub
          ((tendsto_const_nhds (x := β τ)).mul h2)).mul h4 |>.add (h1.mul h5))
      have key' : Tendsto (fun n : ℕ => FR n τ y) atTop _ := key.congr (fun n => by
        simp only [hFR]; ring)
      convert key' using 2
      simp only [hfR]
      ring
    · have h0 : ∀ n : ℕ, (Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y = 0 := fun n =>
        indicator_of_notMem (show y ∉ Ioc 0 ((n : ℝ) + 1) from fun h => hy h.1) _
      simp only [h0, indicator_of_notMem (show y ∉ Ioi 0 from hy)]
      exact tendsto_const_nhds
  -- domination
  have hbndL : ∀ τ ∈ Icc τ₁ τ₂, ∀ n : ℕ, ∀ y,
      ‖(Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ) y‖ ≤ D y := by
    intro τ hτ n y
    by_cases hy : y ∈ Ioc 0 ((n : ℝ) + 1)
    · rw [indicator_of_mem hy, Real.norm_eq_abs]
      obtain ⟨hc0, hc1, -, -⟩ := dirichletCutoff_bounds (hR1 n) hy.1.le hy.2
      have hv01 := h01 τ y (hτpos τ hτ).le hy.1.le
      have ht0 := smoothTrunc_nonneg (one_div_add_one_pos n) (v (τ, y))
      have ht1 : smoothTrunc (1 / ((n : ℝ) + 1)) (v (τ, y)) ≤ 1 :=
        (smoothTrunc_le_self (one_div_add_one_pos n) hv01.1).trans hv01.2
      have hK0 := heatWeight_nonneg L T z Y (τ, y)
      simp only [hFL]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hK0 hc0) ht0)]
      calc heatWeight L T z Y (τ, y) * dirichletCutoff ((n : ℝ) + 1) y * smoothTrunc (1 /
          ((n : ℝ) + 1)) (v (τ, y))
          ≤ heatWeight L T z Y (τ, y) * 1 * 1 := by gcongr
        _ ≤ D y := by rw [mul_one, mul_one]; exact hKD τ hτ y
    · rw [indicator_of_notMem hy, norm_zero]; exact hD0 y
  have hbndR : ∀ τ ∈ Icc τ₁ τ₂, ∀ n : ℕ, ∀ y,
      ‖(Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y‖ ≤ D y := by
    intro τ hτ n y
    by_cases hy : y ∈ Ioc 0 ((n : ℝ) + 1)
    · rw [indicator_of_mem hy, Real.norm_eq_abs]
      obtain ⟨hc0, hc1, hc', hc''⟩ := dirichletCutoff_bounds (hR1 n) hy.1.le hy.2
      have hv01 := h01 τ y (hτpos τ hτ).le hy.1.le
      have ht0 := smoothTrunc_nonneg (one_div_add_one_pos n) (v (τ, y))
      have ht1 : smoothTrunc (1 / ((n : ℝ) + 1)) (v (τ, y)) ≤ 1 :=
        (smoothTrunc_le_self (one_div_add_one_pos n) hv01.1).trans hv01.2
      have ht'0 := smoothTrunc'_nonneg (one_div_add_one_pos n) (v (τ, y))
      have ht'1 := smoothTrunc'_le_one (one_div_add_one_pos n) (v (τ, y))
      have hS : |g y * v (τ, y) - v (τ, y) ^ 2| ≤ 2 := by
        have := hg01 y
        rw [abs_le]; constructor <;> nlinarith [hv01.1, hv01.2]
      have hK0 := heatWeight_nonneg L T z Y (τ, y)
      have hr := ms_rhs_bound (L := L) (P := heatWeightLogDerivY T z Y (τ, y)) hc0 hc1 hc' hc''
          ht0 ht1 ht'0 ht'1
        hS (hBβ' τ hτ)
      simp only [hFR]
      rw [abs_mul, abs_of_nonneg hK0]
      calc heatWeight L T z Y (τ, y) * |(L * dirichletCutoff ((n : ℝ) + 1) y +
            2 * heatWeightLogDerivY T z Y (τ, y) * dirichletCutoff' ((n : ℝ) + 1) y +
                dirichletCutoff'' ((n : ℝ) + 1) y -
            β τ * dirichletCutoff' ((n : ℝ) + 1) y) * smoothTrunc (1 / ((n : ℝ) + 1)) (v (τ, y)) +
            dirichletCutoff ((n : ℝ) + 1) y * smoothTrunc' (1 / ((n : ℝ) + 1)) (v (τ, y)) *
              (g y * v (τ, y) - v (τ, y) ^ 2)|
          ≤ heatWeight L T z Y (τ, y) * (C₀ + 6 * |heatWeightLogDerivY T z Y (τ, y)|) :=
            mul_le_mul_of_nonneg_left (by rw [hC₀]; linarith [hr]) hK0
        _ ≤ D y := hKPD τ hτ y
    · rw [indicator_of_notMem hy, norm_zero]; exact hD0 y
  -- dominated convergence
  have hDCTL : ∀ τ ∈ Icc τ₁ τ₂, Tendsto
      (fun n : ℕ => ∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FL n τ) y) atTop
      (𝓝 (∫ y, (Ioi 0).indicator (fL τ) y)) := fun τ hτ =>
    tendsto_integral_of_dominated_convergence D (hmeasL τ hτ) hDi
      (fun n => ae_of_all _ (hbndL τ hτ n)) (ae_of_all _ (hlimL τ hτ))
  have hDCTR : ∀ τ ∈ Icc τ₁ τ₂, Tendsto
      (fun n : ℕ => ∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y) atTop
      (𝓝 (∫ y, (Ioi 0).indicator (fR τ) y)) := fun τ hτ =>
    tendsto_integral_of_dominated_convergence D (hmeasR τ hτ) hDi
      (fun n => ae_of_all _ (hbndR τ hτ n)) (ae_of_all _ (hlimR τ hτ))
  have hcontR : ∀ n : ℕ, ContinuousOn
      (fun τ => ∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y) (Icc τ₁ τ₂) := by
    intro n
    refine continuousOn_of_dominated (fun τ hτ => hmeasR τ hτ n)
      (fun τ hτ => ae_of_all _ (hbndR τ hτ n)) hDi (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Ioc 0 ((n : ℝ) + 1)
    · simp only [indicator_of_mem hy, hFR]
      have hK : ContinuousOn (fun τ => heatWeight L T z Y (τ, y)) (Icc τ₁ τ₂) :=
        continuousOn_slice_t (heatWeight_continuousOn (a := y) (R := y) hYc hτ₂)
          (fun s hs => ⟨hs, le_rfl, le_rfl⟩)
      have hP : ContinuousOn (fun τ => heatWeightLogDerivY T z Y (τ, y)) (Icc τ₁ τ₂) :=
        continuousOn_slice_t (heatWeightLogDerivY_continuousOn (a := y) (R := y) hYc hτ₂)
          (fun s hs => ⟨hs, le_rfl, le_rfl⟩)
      have hv : ContinuousOn (fun τ => v (τ, y)) (Icc τ₁ τ₂) :=
        continuousOn_slice_t hc (fun s hs => ⟨hτ₁.le.trans hs.1, hy.1.le⟩)
      have htrn := (smoothTrunc_lipschitz (one_div_add_one_pos n)).continuous.comp_continuousOn hv
      have htrn' := (smoothTrunc'_continuous (1 / ((n : ℝ) + 1))).comp_continuousOn hv
      exact hK.mul (((((continuousOn_const.add ((continuousOn_const.mul hP).mul
        continuousOn_const)).add continuousOn_const).sub (hβc.mul continuousOn_const)).mul
        htrn).add ((continuousOn_const.mul htrn').mul ((continuousOn_const.mul hv).sub
        (hv.pow 2))))
    · simp only [indicator_of_notMem hy]
      exact continuousOn_const
  have hDCTO : Tendsto
      (fun n : ℕ => ∫ τ in τ₁..τ₂, ∫ y, (Ioc 0 ((n : ℝ) + 1)).indicator (FR n τ) y) atTop
      (𝓝 (∫ τ in τ₁..τ₂, ∫ y, (Ioi 0).indicator (fR τ) y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∫ y, D y) (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => ?_) intervalIntegrable_const (ae_of_all _ fun τ hτ => ?_)
    · rw [uIoc_of_le h12]
      exact ((hcontR n).aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
    · refine ae_of_all _ fun τ hτ => ?_
      rw [uIoc_of_le h12] at hτ
      exact norm_integral_le_of_norm_le hDi (ae_of_all _ (hbndR τ (Ioc_subset_Icc_self hτ) n))
    · rw [uIoc_of_le h12] at hτ
      exact hDCTR τ (Ioc_subset_Icc_self hτ)
  exact le_of_tendsto_of_tendsto' ((hDCTL τ₂ ⟨h12, le_rfl⟩).sub (hDCTL τ₁ ⟨le_rfl, h12⟩))
    hDCTO hineq

/-! ## The mild subsolution inequality in the fixed frame -/

/-- The Dirichlet solution placed in the fixed frame: `V(τ, w) = v(τ, max (w − Y τ) 0)` for
`τ ≥ 0` (extended constantly to `τ < 0`, so that it is continuous everywhere). -/
@[expose] noncomputable def dirichletSubFixedFrame (v : ℝ × ℝ → ℝ) (Y : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  v (max q.1 0, max (q.2 - Y (max q.1 0)) 0)

/-- The frame, extended constantly to `τ < 0`. -/
@[expose] noncomputable def frameExt (Y : ℝ → ℝ) (τ : ℝ) : ℝ := Y (max τ 0)

lemma frameExt_continuous {Y : ℝ → ℝ} (hYc : ContinuousOn Y (Ici 0)) : Continuous (frameExt Y) :=
  hYc.comp_continuous (continuous_id.max continuous_const) fun τ => le_max_right τ 0

private lemma msV_continuous {v : ℝ × ℝ → ℝ} {Y : ℝ → ℝ} (hc : ContinuousOn v (Ici 0 ×ˢ Ici 0))
    (hYc : ContinuousOn Y (Ici 0)) : Continuous (dirichletSubFixedFrame v Y) := by
  have hm : Continuous (fun q : ℝ × ℝ => (max q.1 0, max (q.2 - frameExt Y q.1) 0)) :=
    (continuous_fst.max continuous_const).prodMk
      ((continuous_snd.sub ((frameExt_continuous hYc).comp continuous_fst)).max continuous_const)
  exact hc.comp_continuous hm fun q => ⟨show (0 : ℝ) ≤ max q.1 0 from le_max_right _ _,
    show (0 : ℝ) ≤ max (q.2 - frameExt Y q.1) 0 from le_max_right _ _⟩

private lemma msV_of_nonneg {v : ℝ × ℝ → ℝ} {Y : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (w : ℝ) :
    dirichletSubFixedFrame v Y (τ, w) = v (τ, max (w - Y τ) 0) := by
  unfold dirichletSubFixedFrame; simp only [max_eq_left hτ]

/-- **A Dirichlet subsolution in the moving frame is a mild subsolution.** A weak
subsolution `v` of `v_t = v_yy + β(t) v_y + g(y) v − v²` on the quadrants `t > t₀ > 0` (class
`HasAEDerivs`), continuous on `[0, ∞)²`, with `v(t, 0) = 0` and `0 ≤ v ≤ 1`, placed in the fixed
frame along a curve `Y` with `Y' = β`, is a mild subsolution: for every `L` and `T > 0`,
`V(T, z) ≤ e^{−LT} G_T ∗ V(0) (z) + ∫₀ᵀ e^{−L(T−τ)} G_{T−τ} ∗ [V (g(· − Y(τ)) − V) + L V](τ) dτ`.
This is the hypothesis `hmild` of `cauchy_ge_of_mildSub` (with `L = 2`). -/
theorem movingDirichletSub_isMildSub {v : ℝ × ℝ → ℝ} {g β Y : ℝ → ℝ} (L : ℝ)
    (hsub : ∀ t₀, 0 < t₀ → IsAESub (fun r => β r.1) (fun r z => g r.2 * z - z ^ 2) v t₀)
    (hc : ContinuousOn v (Ici 0 ×ˢ Ici 0)) (hb : ∀ t, 0 ≤ t → v (t, 0) = 0)
    (h01 : ∀ t y, 0 ≤ t → 0 ≤ y → 0 ≤ v (t, y) ∧ v (t, y) ≤ 1)
    (hg : Measurable g) (hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hY : ∀ τ, 0 < τ → HasDerivAt Y (β τ) τ) (hYc : ContinuousOn Y (Ici 0))
    (hβ : ContinuousOn β (Ioi 0)) :
    ∀ T z, 0 < T → dirichletSubFixedFrame v Y (T, z) ≤ Real.exp (-(L * T)) * heatConv T
    (fun w => dirichletSubFixedFrame v Y (0, w)) z +
      ∫ τ in (0 : ℝ)..T, Real.exp (-(L * (T - τ))) *
        ∫ w, heatKernel (T - τ) (z - w) *
            (dirichletSubFixedFrame v Y (τ, w) *
            (g (w - frameExt Y τ) - dirichletSubFixedFrame v Y (τ, w)) +
          L * dirichletSubFixedFrame v Y (τ, w)) := by
  intro T z hT
  obtain ⟨V, hV⟩ : ∃ V, V = dirichletSubFixedFrame v Y := ⟨_, rfl⟩
  rw [← hV]
  have hVc : Continuous V := hV ▸ msV_continuous hc hYc
  have hV01 : ∀ q, 0 ≤ V q ∧ V q ≤ 1 := fun q => by
    rw [hV]; exact h01 _ _ (le_max_right _ _) (le_max_right _ _)
  have hVτ : ∀ τ, 0 ≤ τ → ∀ w, V (τ, w) = v (τ, max (w - Y τ) 0) := fun τ hτ w => by
    rw [hV, msV_of_nonneg hτ]
  have hVB : ∀ q, |V q| ≤ 1 := fun q => by
    rw [abs_of_nonneg (hV01 q).1]; exact (hV01 q).2
  obtain ⟨H, hH⟩ : ∃ H : ℝ × ℝ → ℝ,
      H = fun q => V q * (g (q.2 - frameExt Y q.1) - V q) + L * V q := ⟨_, rfl⟩
  have hHm : Measurable H := by
    have hYm : Measurable (fun q : ℝ × ℝ => q.2 - frameExt Y q.1) :=
      measurable_snd.sub ((frameExt_continuous hYc).measurable.comp measurable_fst)
    rw [hH]
    exact (hVc.measurable.mul ((hg.comp hYm).sub hVc.measurable)).add
      (measurable_const.mul hVc.measurable)
  have hHB : ∀ q, |H q| ≤ 1 + |L| := fun q => by
    have h1 := hV01 q
    have h2 := hg01 (q.2 - frameExt Y q.1)
    have e1 : |V q * (g (q.2 - frameExt Y q.1) - V q)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have e2 : |L * V q| ≤ |L| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hVB q)
    rw [hH]
    calc |V q * (g (q.2 - frameExt Y q.1) - V q) + L * V q|
        ≤ |V q * (g (q.2 - frameExt Y q.1) - V q)| + |L * V q| := abs_add_le _ _
      _ ≤ 1 + |L| := add_le_add e1 e2
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun τ => Real.exp (-(L * (T - τ))) *
      ∫ w, heatKernel (T - τ) (z - w) * H (τ, w) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ,
      E = fun τ => Real.exp (-(L * (T - τ))) * scaledHeatConv V T z τ := ⟨_, rfl⟩
  -- the change of variables
  have hcvL : ∀ τ, 0 ≤ τ → τ < T →
      ∫ y, (Ioi 0).indicator (fun y => heatWeight L T z Y (τ, y) * v (τ, y)) y = E τ := by
    intro τ hτ0 hτT
    rw [ms_cv (fun y => v (τ, y)) (hb τ hτ0)]
    simp only [hE]
    rw [← scaledHeatConv_eq hτT]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hVτ τ hτ0]
  have hcvR : ∀ τ, 0 ≤ τ → τ < T →
      ∫ y, (Ioi 0).indicator (fun y => heatWeight L T z Y (τ, y) *
        (L * v (τ, y) + (g y * v (τ, y) - v (τ, y) ^ 2))) y = Ψ τ := by
    intro τ hτ0 hτT
    rw [ms_cv (fun y => L * v (τ, y) + (g y * v (τ, y) - v (τ, y) ^ 2)) (by
      simp only [hb τ hτ0]; ring), hΨ]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hH, hVτ τ hτ0, frameExt, max_eq_left hτ0]
    congr 1
    rcases le_total 0 (w - Y τ) with hw | hw
    · rw [max_eq_left hw]; ring
    · rw [max_eq_right hw, hb τ hτ0]; ring
  -- integrability of `Ψ` on `[0, T]`
  have hΨm : AEStronglyMeasurable Ψ volume := by
    rw [hΨ]
    have hec : Continuous (fun τ : ℝ => Real.exp (-(L * (T - τ)))) := by fun_prop
    exact hec.aestronglyMeasurable.mul
        (stronglyMeasurable_heatConv_param hHm T z).aestronglyMeasurable
  have hΨB : ∀ τ ∈ Icc 0 T, |Ψ τ| ≤ Real.exp (|L| * T) * (1 + |L|) := fun τ hτ => by
    rw [hΨ, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (dh_conv_abs_le _ _ fun w => hHB _)
      (abs_nonneg _) (Real.exp_pos _).le
    nlinarith [neg_abs_le L, abs_nonneg L, hτ.1, hτ.2]
  have hΨi : IntegrableOn Ψ (Icc 0 T) := by
    refine ⟨hΨm.restrict, HasFiniteIntegral.restrict_of_bounded (Real.exp (|L| * T) * (1 + |L|))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_⟩
    refine ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => ?_
    rw [Real.norm_eq_abs]; exact hΨB τ hτ
  have hΨii : ∀ τ ∈ Icc 0 T, IntervalIntegrable Ψ volume 0 τ := fun τ hτ =>
    (hΨi.mono_set (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)).intervalIntegrable
  obtain ⟨Prim, hPrim⟩ : ∃ Prim : ℝ → ℝ, Prim = fun τ => ∫ s in (0 : ℝ)..τ, Ψ s := ⟨_, rfl⟩
  have hPc : ContinuousOn Prim (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
      (by rw [uIcc_of_le hT.le]; exact hΨi)
    rw [uIcc_of_le hT.le] at this
    rw [hPrim]; exact this
  have hEc : Continuous E := by
    rw [hE]
    have hec : Continuous (fun τ : ℝ => Real.exp (-(L * (T - τ)))) := by fun_prop
    exact hec.mul (scaledHeatConv_continuous hVc hVB T z)
  -- the inequality between two positive times
  have hstep : ∀ τ₁ τ₂, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ < T → E τ₂ - E τ₁ ≤ Prim τ₂ - Prim τ₁ := by
    intro τ₁ τ₂ h1 h12 h2
    have hC := ms_claimC (L := L) (T := T) (z := z) hsub hc hb h01 hg hg01 hY hβ h1 h12 h2
    rw [hcvL τ₂ (h1.le.trans h12) h2, hcvL τ₁ h1.le (h12.trans_lt h2)] at hC
    have hR : ∫ τ in τ₁..τ₂, ∫ y, (Ioi 0).indicator (fun y => heatWeight L T z Y (τ, y) *
        (L * v (τ, y) + (g y * v (τ, y) - v (τ, y) ^ 2))) y = ∫ τ in τ₁..τ₂, Ψ τ := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le h12] at hτ
      exact hcvR τ (h1.le.trans hτ.1) (hτ.2.trans_lt h2)
    rw [hR, ← intervalIntegral.integral_interval_sub_left
      (hΨii τ₂ ⟨h1.le.trans h12, h2.le⟩) (hΨii τ₁ ⟨h1.le, (h12.trans_lt h2).le⟩)] at hC
    rw [hPrim]
    exact hC
  -- `τ₂ → T`
  have hupper : ∀ τ₁ ∈ Ioo 0 T, E T - E τ₁ ≤ Prim T - Prim τ₁ := by
    intro τ₁ hτ₁
    have hcont : ContinuousOn (fun τ₂ => Prim τ₂ - Prim τ₁ - (E τ₂ - E τ₁)) (Icc 0 T) :=
      (hPc.sub continuousOn_const).sub (hEc.continuousOn.sub continuousOn_const)
    have htend := ((hcont T ⟨hT.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT hT)).tendsto
    have hge : ∀ᶠ τ₂ in 𝓝[<] T, 0 ≤ Prim τ₂ - Prim τ₁ - (E τ₂ - E τ₁) := by
      filter_upwards [Ioo_mem_nhdsLT hτ₁.2] with τ₂ hτ₂
      linarith [hstep τ₁ τ₂ hτ₁.1 hτ₂.1.le hτ₂.2]
    have := ge_of_tendsto htend hge
    linarith
  -- `τ₁ → 0`
  have hlower : E T - E 0 ≤ Prim T - Prim 0 := by
    have hcont : ContinuousOn (fun τ₁ => Prim T - Prim τ₁ - (E T - E τ₁)) (Icc 0 T) :=
      (continuousOn_const.sub hPc).sub (continuousOn_const.sub hEc.continuousOn)
    have htend := ((hcont 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT hT)).tendsto
    have hge : ∀ᶠ τ₁ in 𝓝[>] 0, 0 ≤ Prim T - Prim τ₁ - (E T - E τ₁) := by
      filter_upwards [Ioo_mem_nhdsGT hT] with τ₁ hτ₁
      linarith [hupper τ₁ hτ₁]
    have := ge_of_tendsto htend hge
    linarith
  have hET : E T = V (T, z) := by
    rw [hE]
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, scaledHeatConv_self]
  have hE0 : E 0 = Real.exp (-(L * T)) * heatConv T (fun w => V (0, w)) z := by
    rw [hE]
    simp only [sub_zero]
    rw [← scaledHeatConv_eq hT]
    unfold heatConv
    simp only [sub_zero]
  have hP0 : Prim 0 = 0 := by rw [hPrim]; simp
  have hPT : Prim T = ∫ τ in (0 : ℝ)..T, Real.exp (-(L * (T - τ))) *
      ∫ w, heatKernel (T - τ) (z - w) * (V (τ, w) * (g (w - frameExt Y τ) - V (τ, w)) +
        L * V (τ, w)) := by
    rw [hPrim, hΨ, hH]
  rw [hET, hE0, hP0, hPT] at hlower
  linarith

end ReactionDiffusionLib.Cauchy
