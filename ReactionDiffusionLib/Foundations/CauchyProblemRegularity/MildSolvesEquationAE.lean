/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.MildSpaceRegularity
public import Mathlib.Analysis.BoundedVariation

/-!
# A whole-line mild solution that is Lipschitz in time solves the equation almost everywhere

Main result, `wholeLineMild_ae_equation`: let `u` be a mild solution of `u_t − u_xx = Q` on
`(a, b) × ℝ` (`IsWholeLineMild`: bounded, continuous, Duhamel formula restarted at every time),
where the source `Q` is only **bounded and measurable**. If `u` is Lipschitz in time, uniformly in
`x`, then for almost every `t ∈ (a, b)` and almost every `x`,
`∂_t u(t, x) − ∂_xx u(t, x) = Q(t, x)`, the derivatives being `deriv (fun r => u (r, x)) t` and
`deriv (deriv (fun y => u (t, y))) x`. (Under these hypotheses `u(t, ·)` is differentiable with a
Lipschitz derivative for every `t`: `wholeLineMild_hasDerivAt_space`,
`wholeLineMild_deriv_lipschitz`.)

Proof. Apply `G_ε ⋆` to the Duhamel formula restarted at `t` (`st_reg_restart`), divide by the
time step `h` and let `h → 0⁺`:
* `(G_ε ⋆ u(t + h) − G_ε ⋆ u(t))/h → G_ε ⋆ u_t(t)` (dominated convergence, `st_time_deriv`);
* `(G_{ε+h} ⋆ u(t) − G_ε ⋆ u(t))/h → (G_ε ⋆ u(t))'' = G_ε ⋆ u_xx(t)` (the heat equation for
  `G_ε ⋆ w`, `heatConv_heatEquation`, and `hasDerivAt_heatConv_of_lipschitz` twice);
* `(1/h) ∫₀ʰ G_{ε+h−τ} ⋆ Q(t + τ) dτ → G_ε ⋆ Q(t)` for almost every `t` (Lebesgue differentiation
  in `t`, `st_source_limit`).
Hence `G_ε ⋆ (u_t − u_xx − Q)(t) = 0` for almost every `t`, all `ε = 1/(k+1)` and all `x`, and
`ae_eq_zero_of_heatConv_eq_zero` concludes.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- **The Duhamel formula smoothed by `G_ε`.** -/
private lemma st_reg_restart {u Q : ℝ × ℝ → ℝ} {a b M : ℝ}
    (hu : IsWholeLineMild u Q a b M) {ε t h : ℝ}
    (hε : 0 < ε) (ht : a < t) (hh : 0 < h) (hth : t + h < b) (x : ℝ) :
    heatConv ε (fun y => u (t + h, y)) x = heatConv (ε + h) (fun y => u (t, y)) x +
      ∫ τ in (0:ℝ)..h, heatConv (ε + h - τ) (fun z => Q (t + τ, z)) x := by
  have ht' : t ∈ Ioo a b := ⟨ht, by linarith⟩
  have hwm : Measurable (fun y => u (t, y)) := (IsWholeLineMild.continuous_slice hu ht').measurable
  have hFm : Measurable (fun q : ℝ × ℝ => Q (t + q.1, q.2)) :=
    hu.src_measurable.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hR := heatConv_restart (u₀ := fun y => u (t, y)) (F := fun q =>
      Q (t + q.1, q.2)) (M := M) hwm
    (hu.bound t ht') hFm (fun q => hu.src_bound _) (t := ε + h) (τ := h) hh (by linarith) x
  rw [show ε + h - h = ε by ring] at hR
  have e : heatConv ε (fun y => u (t + h, y)) x = ∫ y, heatKernel ε (x - y) *
      (heatConv h (fun y => u (t, y)) y + duhamelTerm (fun q => Q (t + q.1, q.2)) h y) := by
    change (∫ y, heatKernel ε (x - y) * u (t + h, y)) = _
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [hu.restart t h y ht hh hth]
    rfl
  rw [e, hR]
  rfl

/-- **Lebesgue differentiation of the smoothed source.** For almost every `t`,
`(1/h) ∫₀ʰ G_{ε+h−τ} ⋆ Q(t + τ)(x) dτ → G_ε ⋆ Q(t)(x)` as `h → 0⁺`. -/
private lemma st_source_limit {Q : ℝ × ℝ → ℝ} {M : ℝ} (hQm : Measurable Q) (hQM : ∀ q, |Q q| ≤ M)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∀ᵐ t, Tendsto (fun h => h⁻¹ * ∫ τ in (0:ℝ)..h, heatConv (ε + h - τ) (fun z => Q (t + τ, z)) x)
      (𝓝[>] 0) (𝓝 (heatConv ε (fun z => Q (t, z)) x)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hQM (0, 0))
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun r => heatConv ε (fun z => Q (r, z)) x := ⟨_, rfl⟩
  have hqm : StronglyMeasurable q := by
    have hm : Measurable (fun p : ℝ × ℝ => heatKernel ε (x - p.2) * Q (p.1, p.2)) := by
      fun_prop
    rw [hq]
    exact hm.stronglyMeasurable.integral_prod_right'
  have hqM : ∀ r, |q r| ≤ M := fun r => by
    rw [hq]; exact dh_conv_abs_le ε x fun z => hQM _
  have hloc : LocallyIntegrable q volume :=
    (memLp_top_of_bound hqm.aestronglyMeasurable M
      (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hqM r)).locallyIntegrable le_top
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
  have h1 : Tendsto (fun h : ℝ => h⁻¹ • ((∫ r in t..t + h, q r) - ∫ r in t..t, q r)) (𝓝[>] 0)
      (𝓝 (q t)) := (ht t).tendsto_slope_zero_right
  have h1' : Tendsto (fun h : ℝ => h⁻¹ * ∫ τ in (0:ℝ)..h, q (t + τ)) (𝓝[>] 0) (𝓝 (q t)) := by
    refine h1.congr fun h => ?_
    rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul,
      intervalIntegral.integral_comp_add_left (fun r => q r) t, add_zero]
  have herr : Tendsto (fun h : ℝ => 96 * M / ε * h) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => 96 * M / ε * h) (𝓝 0) (𝓝 (96 * M / ε * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hHm : Measurable (fun p : ℝ × ℝ => Q (t + p.1, p.2)) :=
    hQm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hdiff : Tendsto (fun h : ℝ =>
      h⁻¹ * (∫ τ in (0:ℝ)..h, heatConv (ε + h - τ) (fun z => Q (t + τ, z)) x) -
        h⁻¹ * ∫ τ in (0:ℝ)..h, q (t + τ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0:ℝ) < h := hh
    have IA : IntervalIntegrable (fun τ => heatConv (ε + h - τ) (fun z => Q (t + τ, z)) x)
        volume 0 h :=
      intervalIntegrable_of_bdd_aestronglyMeasurable
        (stronglyMeasurable_heatConv_param (H := fun p : ℝ × ℝ => Q (t + p.1, p.2)) hHm (ε + h)
          x).aestronglyMeasurable (fun τ => dh_conv_abs_le _ _ fun z => hQM _) 0 h
    have IB : IntervalIntegrable (fun τ => q (t + τ)) volume 0 h :=
      intervalIntegrable_of_bdd_aestronglyMeasurable
        (hqm.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        (fun τ => hqM _) 0 h
    rw [← mul_sub, ← intervalIntegral.integral_sub IA IB, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos hh0]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h)
      (C := 96 * M / ε * h)
      (f := fun τ => heatConv (ε + h - τ) (fun z => Q (t + τ, z)) x - q (t + τ))
      (fun τ hτ => by
        rw [uIoc_of_le hh0.le] at hτ
        rw [Real.norm_eq_abs, hq]
        change |heatConv (ε + h - τ) (fun z => Q (t + τ, z)) x -
          heatConv ε (fun z => Q (t + τ, z)) x| ≤ 96 * M / ε * h
        rcases hτ.2.eq_or_lt with heq | hlt
        · rw [heq, add_sub_cancel_right, sub_self, abs_zero]; positivity
        · have h2 := heatConv_time_le (φ := fun z => Q (t + τ, z)) hε (show 0 < h - τ by linarith)
            (hQm.comp measurable_prodMk_left) (fun z => hQM (t + τ, z)) x
          rw [show ε + (h - τ) = ε + h - τ by ring] at h2
          refine h2.trans ?_
          rw [show 96 * M * (h - τ) / ε = 96 * M / ε * (h - τ) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith [hτ.1]) (by positivity))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh0] at hbd
    rw [inv_mul_le_iff₀ hh0, show h * (96 * M / ε * h) = 96 * M / ε * h * h by ring]
    exact hbd
  have hsum := h1'.add hdiff
  rw [add_zero] at hsum
  rw [hq] at hsum
  refine hsum.congr fun h => ?_
  ring

/-- **Time derivative under the heat convolution**, for a function that is Lipschitz in time. -/
private lemma st_time_deriv {v : ℝ × ℝ → ℝ} {M Λ ε : ℝ} (hvc : Continuous v) (hvM : ∀ q, |v q| ≤ M)
    (hΛ : 0 ≤ Λ) (hlip : ∀ t t' x, |v (t', x) - v (t, x)| ≤ Λ * |t' - t|) (hε : 0 < ε) (x : ℝ)
    {t₀ : ℝ} (hd : ∀ᵐ y, DifferentiableAt ℝ (fun r => v (r, y)) t₀) :
    HasDerivAt (fun t => heatConv ε (fun y => v (t, y)) x)
      (heatConv ε (fun y => deriv (fun r => v (r, y)) t₀) x) t₀ := by
  have hGc : Continuous (fun y => heatKernel ε (x - y)) :=
    (Heat.continuous_heatKernel _).comp (continuous_const.sub continuous_id)
  have hf : Continuous (Function.uncurry fun (y r : ℝ) => v (r, y)) :=
    hvc.comp (continuous_snd.prodMk continuous_fst)
  have hdm : Measurable (fun y => deriv (fun r => v (r, y)) t₀) :=
    (measurable_deriv_with_param hf).comp measurable_prodMk_right
  have hslice : ∀ t, Continuous (fun y => v (t, y)) := fun t =>
    hvc.comp (continuous_const.prodMk continuous_id)
  have h := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (F := fun t y => heatKernel ε (x - y) * v (t, y))
    (F' := fun y => heatKernel ε (x - y) * deriv (fun r => v (r, y)) t₀)
    (x₀ := t₀) (s := univ) (bound := fun y => Λ * heatKernel ε (x - y)) univ_mem
    (Eventually.of_forall fun t => (hGc.mul (hslice t)).aestronglyMeasurable)
    (integrable_heatKernel_mul ε x (hslice t₀).aestronglyMeasurable (fun y => hvM _))
    (hGc.measurable.mul hdm).aestronglyMeasurable ?_
        ((Heat.integrable_heatKernel_sub hε x).const_mul Λ) ?_
  · exact h.2
  · refine Eventually.of_forall fun y => LipschitzOnWith.of_dist_le_mul fun t _ t' _ => ?_
    have hG := Heat.heatKernel_nonneg ε (x - y)
    have h1 := hlip t' t y
    change dist (heatKernel ε (x - y) * v (t, y)) (heatKernel ε (x - y) * v (t', y)) ≤
      (Real.nnabs (Λ * heatKernel ε (x - y)) : ℝ) * dist t t'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg hΛ hG), ← mul_sub,
      abs_mul, abs_of_nonneg hG]
    calc heatKernel ε (x - y) * |v (t, y) - v (t', y)|
        ≤ heatKernel ε (x - y) * (Λ * |t - t'|) := mul_le_mul_of_nonneg_left h1 hG
      _ = Λ * heatKernel ε (x - y) * |t - t'| := by ring
  · filter_upwards [hd] with y hy
    exact hy.hasDerivAt.const_mul _

/-- The identity `G_ε ⋆ u_t(t) = G_ε ⋆ u_xx(t) + G_ε ⋆ Q(t)` at a time `t` where the time
derivative exists for almost every `y` and the smoothed source has its Lebesgue value. -/
private lemma st_core_point {v Q : ℝ × ℝ → ℝ} {a b M Λ Λ' ε : ℝ} (hv : IsWholeLineMild v Q a b M)
    (hvc : Continuous v) (hvM : ∀ q, |v q| ≤ M) (hΛ : 0 ≤ Λ)
    (hlip : ∀ t t' x, |v (t', x) - v (t, x)| ≤ Λ * |t' - t|) (hΛ' : 0 ≤ Λ') (hε : 0 < ε) (x : ℝ)
    {t : ℝ} (ht : t ∈ Ioo a b)
    (hpl : ∀ y y', |deriv (fun z => v (t, z)) y' - deriv (fun z => v (t, z)) y| ≤ Λ' * |y' - y|)
    (hd : ∀ᵐ y, DifferentiableAt ℝ (fun r => v (r, y)) t)
    (hsrc : Tendsto
      (fun h => h⁻¹ * ∫ τ in (0 : ℝ)..h, heatConv (ε + h - τ) (fun z => Q (t + τ, z)) x)
      (𝓝[>] 0) (𝓝 (heatConv ε (fun z => Q (t, z)) x))) :
    heatConv ε (fun y => deriv (fun r => v (r, y)) t) x =
      heatConv ε (deriv (deriv (fun z => v (t, z)))) x + heatConv ε (fun z => Q (t, z)) x := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun z => v (t, z) := ⟨_, rfl⟩
  rw [← hw] at hpl ⊢
  have hwc : Continuous w := by rw [hw]; exact hvc.comp (continuous_const.prodMk continuous_id)
  have hwM : ∀ y, |w y| ≤ M := fun y => by rw [hw]; exact hvM _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hwM 0)
  have hT : 0 < (t - a) / 2 := by linarith [ht.1]
  have hTa : a < t - (t - a) / 2 := by linarith [ht.1]
  obtain ⟨P, hPdef⟩ : ∃ P, P = 2 * M / Real.sqrt ((t - a) / 2) + 4 * M * Real.sqrt ((t - a) / 2) :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hwd : ∀ y, HasDerivAt w (deriv w y) y := fun y => by
    rw [hw]; exact (wholeLineMild_hasDerivAt_space hv hT hTa ht.2 y).1
  have hpM : ∀ y, |deriv w y| ≤ P := fun y => by
    rw [hw, hPdef]; exact (wholeLineMild_hasDerivAt_space hv hT hTa ht.2 y).2
  -- `w` is `P`-Lipschitz
  have hwlip : ∀ y y', |w y - w y'| ≤ P * |y - y'| := by
    intro y y'
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := w)
      (f' := fun z => deriv w z) (C := P) (fun z _ => (hwd z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hpM z) (mem_univ y') (mem_univ y)
    simpa [Real.norm_eq_abs] using h
  have hpm : Measurable (deriv w) := measurable_deriv w
  have hp'm : Measurable (deriv (deriv w)) := measurable_deriv _
  have hplip : LipschitzWith (Real.toNNReal Λ') (deriv w) := LipschitzWith.of_dist_le_mul
    fun y y' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hΛ']; exact hpl y' y
  have hpd : ∀ᵐ y, HasDerivAt (deriv w) (deriv (deriv w) y) y :=
    hplip.ae_differentiableAt_real.mono fun y hy => hy.hasDerivAt
  -- the second space derivative of `G_ε ⋆ w`
  have h1 : ∀ y, HasDerivAt (heatConv ε w) (heatConv ε (deriv w) y) y :=
    hasDerivAt_heatConv_of_lipschitz hε hP0 hwc.measurable hpm
      (fun y => integrable_heatKernel_mul ε y hwc.aestronglyMeasurable hwM) hwlip (ae_of_all _ hwd)
  have h2 : ∀ y, HasDerivAt (heatConv ε (deriv w)) (heatConv ε (deriv (deriv w)) y) y :=
    hasDerivAt_heatConv_of_lipschitz hε hΛ' hpm hp'm
      (fun y => integrable_heatKernel_mul ε y hpm.aestronglyMeasurable hpM)
          (fun y y' => hpl y' y) hpd
  have hxx : deriv (deriv (heatConv ε w)) x = heatConv ε (deriv (deriv w)) x := by
    have e1 : deriv (heatConv ε w) = heatConv ε (deriv w) := funext fun y => (h1 y).deriv
    rw [e1, (h2 x).deriv]
  -- the three limits
  have hΦ := st_time_deriv hvc hvM hΛ hlip hε x hd
  have hL : Tendsto (fun h : ℝ => h⁻¹ * (heatConv ε (fun y => v (t + h, y)) x -
      heatConv ε (fun y => v (t, y)) x)) (𝓝[>] 0)
      (𝓝 (heatConv ε (fun y => deriv (fun r => v (r, y)) t) x)) := by
    have := hΦ.tendsto_slope_zero_right
    simp only [smul_eq_mul] at this
    exact this
  have hH : Tendsto (fun h : ℝ => h⁻¹ * (heatConv (ε + h) w x - heatConv ε w x)) (𝓝[>] 0)
      (𝓝 (deriv (deriv (heatConv ε w)) x)) := by
    have := (heatConv_heatEquation hε hwc.measurable hwM x).tendsto_slope_zero_right
    simp only [smul_eq_mul] at this
    exact this
  have hsum := hH.add hsrc
  have hev : (fun h : ℝ => h⁻¹ * (heatConv ε (fun y => v (t + h, y)) x -
      heatConv ε (fun y => v (t, y)) x)) =ᶠ[𝓝[>] 0]
      fun h => h⁻¹ * (heatConv (ε + h) w x - heatConv ε w x) +
        h⁻¹ * ∫ τ in (0:ℝ)..h, heatConv (ε + h - τ) (fun z => Q (t + τ, z)) x := by
    have hmem : Ioo (0:ℝ) (b - t) ∈ 𝓝[>] (0:ℝ) :=
      Ioo_mem_nhdsGT (by linarith [ht.2])
    filter_upwards [hmem] with h hh
    rw [st_reg_restart hv hε ht.1 hh.1 (by linarith [hh.2]) x, hw]
    ring
  have huniq := tendsto_nhds_unique (hL.congr' hev) hsum
  rw [huniq, hxx]

/-- **The equation almost everywhere**, for a globally continuous function, Lipschitz in time,
that is a mild solution on `(a, b)`. -/
private theorem st_core {v Q : ℝ × ℝ → ℝ} {a b M Λ Λ' : ℝ} (hv : IsWholeLineMild v Q a b M)
    (hvc : Continuous v) (hvM : ∀ q, |v q| ≤ M) (hΛ : 0 ≤ Λ)
    (hlip : ∀ t t' x, |v (t', x) - v (t, x)| ≤ Λ * |t' - t|) (hΛ' : 0 ≤ Λ')
    (hpl : ∀ t ∈ Ioo a b, ∀ y y',
      |deriv (fun z => v (t, z)) y' - deriv (fun z => v (t, z)) y| ≤ Λ' * |y' - y|) :
    ∀ᵐ t, t ∈ Ioo a b → ∀ᵐ x,
      deriv (fun r => v (r, x)) t - deriv (deriv (fun z => v (t, z))) x = Q (t, x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hvM (0, 0))
  have hf : Continuous (Function.uncurry fun (y r : ℝ) => v (r, y)) :=
    hvc.comp (continuous_snd.prodMk continuous_fst)
  have htlip : ∀ y, LipschitzWith (Real.toNNReal Λ) (fun r => v (r, y)) := fun y =>
    LipschitzWith.of_dist_le_mul fun r r' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hΛ]; exact hlip r' r y
  have hDm : MeasurableSet {p : ℝ × ℝ | DifferentiableAt ℝ (fun r => v (r, p.1)) p.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hf
  have hS1 : ∀ᵐ t, ∀ᵐ y, DifferentiableAt ℝ (fun r => v (r, y)) t :=
    (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (p := fun y t => DifferentiableAt ℝ (fun r => v (r, y)) t) hDm).1
      (Eventually.of_forall fun y => (htlip y).ae_differentiableAt_real)
  have hS2 : ∀ᵐ t, ∀ k : ℕ, ∀ r : ℚ, Tendsto (fun h => h⁻¹ * ∫ τ in (0:ℝ)..h,
      heatConv (1 / ((k : ℝ) + 1) + h - τ) (fun z => Q (t + τ, z)) (r : ℝ)) (𝓝[>] 0)
      (𝓝 (heatConv (1 / ((k : ℝ) + 1)) (fun z => Q (t, z)) (r : ℝ))) := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro r
    exact st_source_limit hv.src_measurable hv.src_bound (by positivity) (r : ℝ)
  filter_upwards [hS1, hS2] with t h1 h2 ht
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun y => deriv (fun r => v (r, y)) t := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = deriv (deriv (fun z => v (t, z))) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ → ℝ, C = fun z => Q (t, z) := ⟨_, rfl⟩
  have hAm : Measurable A := by
    rw [hA]; exact (measurable_deriv_with_param hf).comp measurable_prodMk_right
  have hAM : ∀ y, |A y| ≤ Λ := fun y => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) (htlip y)
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ hΛ] at this
    rw [hA]; exact this
  have hBm : Measurable B := by rw [hB]; exact measurable_deriv _
  have hplip : LipschitzWith (Real.toNNReal Λ') (deriv (fun z => v (t, z))) :=
    LipschitzWith.of_dist_le_mul fun y y' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hΛ']; exact hpl t ht y' y
  have hBM : ∀ y, |B y| ≤ Λ' := fun y => by
    have := norm_deriv_le_of_lipschitz (x₀ := y) hplip
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ hΛ'] at this
    rw [hB]; exact this
  have hCm : Measurable C := by rw [hC]; exact hv.src_measurable.comp measurable_prodMk_left
  have hCM : ∀ y, |C y| ≤ M := fun y => by rw [hC]; exact hv.src_bound _
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun y => A y - B y - C y := ⟨_, rfl⟩
  have hRm : Measurable R := by rw [hR]; exact (hAm.sub hBm).sub hCm
  have hRM : ∀ y, |R y| ≤ Λ + Λ' + M := fun y => by
    have a1 := hAM y; have b1 := hBM y; have c1 := hCM y
    rw [hR]
    rw [abs_le] at a1 b1 c1 ⊢
    constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, c1.1, c1.2]
  have hsplit : ∀ ε x, heatConv ε R x = heatConv ε A x - heatConv ε B x - heatConv ε C x := by
    intro ε x
    have iA := integrable_heatKernel_mul ε x hAm.aestronglyMeasurable hAM
    have iB := integrable_heatKernel_mul ε x hBm.aestronglyMeasurable hBM
    have iC := integrable_heatKernel_mul ε x hCm.aestronglyMeasurable hCM
    have iAB : Integrable (fun y => heatKernel ε (x - y) * A y - heatKernel ε (x - y) * B y) :=
      iA.sub iB
    have e : (fun y => heatKernel ε (x - y) * R y) = fun y =>
        heatKernel ε (x - y) * A y - heatKernel ε (x - y) * B y - heatKernel ε (x - y) * C y := by
      funext y; rw [hR]; ring
    change (∫ y, heatKernel ε (x - y) * R y) = (∫ y, heatKernel ε (x - y) * A y) -
      (∫ y, heatKernel ε (x - y) * B y) - ∫ y, heatKernel ε (x - y) * C y
    rw [e, integral_sub iAB iC, integral_sub iA iB]
  have hzero_rat : ∀ k : ℕ, ∀ r : ℚ, heatConv (1 / ((k : ℝ) + 1)) R (r : ℝ) = 0 := by
    intro k r
    have h3 := st_core_point hv hvc hvM hΛ hlip hΛ' (ε := 1 / ((k : ℝ) + 1)) (by positivity)
      (r : ℝ) ht (hpl t ht) h1 (h2 k r)
    rw [hsplit, hA, hB, hC, h3]
    ring
  have hzero : ∀ k : ℕ, ∀ x, heatConv (1 / ((k : ℝ) + 1)) R x = 0 := by
    intro k
    have hc : Continuous (heatConv (1 / ((k : ℝ) + 1)) R) :=
      (differentiable_heatConv (by positivity) hRm hRM).1.continuous
    have he := Rat.denseRange_cast.equalizer hc (continuous_const (y := (0:ℝ)))
      (funext fun r => hzero_rat k r)
    intro x
    exact congrFun he x
  filter_upwards [ae_eq_zero_of_heatConv_eq_zero hRm hRM hzero] with x hx
  have hx' : deriv (fun r => v (r, x)) t - deriv (deriv (fun z => v (t, z))) x - Q (t, x) = 0 := by
    rw [hR, hA, hB, hC] at hx
    exact hx
  linarith

/-- **The equation almost everywhere for a mild solution that is Lipschitz in time**, on a
compact subinterval. -/
private theorem st_ae_equation_sub {u Q : ℝ × ℝ → ℝ} {a b M Λ : ℝ} (hu : IsWholeLineMild u Q a b M)
    (hΛ : 0 ≤ Λ)
    (hlip : ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, ∀ x, |u (t', x) - u (t, x)| ≤ Λ * |t' - t|)
    {a' b' : ℝ} (ha : a < a') (hab : a' < b') (hb : b' < b) :
    ∀ᵐ t, t ∈ Ioo a' b' → ∀ᵐ x,
      deriv (fun r => u (r, x)) t - deriv (deriv (fun z => u (t, z))) x = Q (t, x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu.src_bound (0, 0))
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t => max a' (min t b') := ⟨_, rfl⟩
  have hcmem : ∀ t, c t ∈ Ioo a b := fun t => by
    rw [hc]
    change a < max a' (min t b') ∧ max a' (min t b') < b
    exact ⟨lt_of_lt_of_le ha (le_max_left _ _),
      lt_of_le_of_lt (max_le hab.le (min_le_right _ _)) hb⟩
  have hcid : ∀ t ∈ Icc a' b', c t = t := fun t ht => by
    rw [hc]
    change max a' (min t b') = t
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hclip : ∀ t t', |c t' - c t| ≤ |t' - t| := fun t t' => by
    have h1 : LipschitzWith 1 c := by
      rw [hc]; exact ((LipschitzWith.id (α := ℝ)).min_const b').const_max a'
    have := h1.dist_le_mul t' t
    rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
  have hcc : Continuous c := by
    rw [hc]; exact continuous_const.max (continuous_id.min continuous_const)
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ × ℝ → ℝ, v = fun q => u (c q.1, q.2) := ⟨_, rfl⟩
  have hvc : Continuous v := by
    rw [hvdef]
    exact hu.continuousOn.comp_continuous ((hcc.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨hcmem q.1, mem_univ _⟩)
  have hvM : ∀ q, |v q| ≤ M := fun q => by rw [hvdef]; exact hu.bound _ (hcmem q.1) _
  have hvlip : ∀ t t' x, |v (t', x) - v (t, x)| ≤ Λ * |t' - t| := fun t t' x => by
    rw [hvdef]
    exact (hlip (c t) (hcmem t) (c t') (hcmem t') x).trans
      (mul_le_mul_of_nonneg_left (hclip t t') hΛ)
  have hvu : ∀ t ∈ Icc a' b', ∀ x, v (t, x) = u (t, x) := fun t ht x => by
    rw [hvdef]
    change u (c t, x) = u (t, x)
    rw [hcid t ht]
  have hv : IsWholeLineMild v Q a' b' M := by
    refine ⟨hu.src_measurable, hu.src_bound, hvc.continuousOn, fun t _ x => hvM _,
      fun t₁ T x h1 h2 h3 => ?_⟩
    have e1 : v (t₁ + T, x) = u (t₁ + T, x) := hvu _ ⟨by linarith, h3.le⟩ x
    have e2 : (fun y => v (t₁, y)) = fun y => u (t₁, y) :=
      funext fun y => hvu _ ⟨h1.le, by linarith⟩ y
    rw [e1, e2]
    exact hu.restart t₁ T x (by linarith) h2 (by linarith)
  have hcore := st_core hv hvc hvM hΛ hvlip (add_nonneg hΛ hM0)
    (fun t ht y y' => wholeLineMild_deriv_lipschitz hv (fun t _ t' _ x => hvlip t t' x) ht y y')
  filter_upwards [hcore] with t ht ht'
  filter_upwards [ht ht'] with x hx
  have e1 : deriv (fun r => u (r, x)) t = deriv (fun r => v (r, x)) t := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr
    exact (hvu r ⟨hr.1.le, hr.2.le⟩ x).symm
  have e2 : (fun z => u (t, z)) = fun z => v (t, z) :=
    funext fun z => (hvu t ⟨ht'.1.le, ht'.2.le⟩ z).symm
  rw [e1, e2]
  exact hx

/-- **The equation almost everywhere for a whole-line mild solution with a bounded measurable
source.** If `u` is a mild solution of `u_t − u_xx = Q` on `(a, b) × ℝ` (`IsWholeLineMild`; `Q`
bounded and measurable, not assumed continuous) and `u` is Lipschitz in time, then for almost every
`t ∈ (a, b)` and almost every `x`, `∂_t u − ∂_xx u = Q` at `(t, x)`. -/
theorem wholeLineMild_ae_equation {u Q : ℝ × ℝ → ℝ} {a b M Λ : ℝ}
    (hu : IsWholeLineMild u Q a b M) (hΛ : 0 ≤ Λ)
    (hlip : ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, ∀ x, |u (t', x) - u (t, x)| ≤ Λ * |t' - t|) :
    ∀ᵐ t, t ∈ Ioo a b → ∀ᵐ x,
      deriv (fun r => u (r, x)) t - deriv (deriv (fun z => u (t, z))) x = Q (t, x) := by
  have hk : ∀ᵐ t, ∀ k : ℕ, t ∈ Ioo (a + 1 / ((k : ℝ) + 1)) (b - 1 / ((k : ℝ) + 1)) → ∀ᵐ x,
      deriv (fun r => u (r, x)) t - deriv (deriv (fun z => u (t, z))) x = Q (t, x) := by
    rw [ae_all_iff]
    intro k
    have hk0 : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    by_cases hlt : a + 1 / ((k : ℝ) + 1) < b - 1 / ((k : ℝ) + 1)
    · exact st_ae_equation_sub hu hΛ hlip (by linarith) hlt (by linarith)
    · exact Eventually.of_forall fun t ht => absurd (ht.1.trans ht.2) hlt
  filter_upwards [hk] with t ht ht'
  obtain ⟨k, hk1⟩ := exists_nat_one_div_lt (show (0:ℝ) < min (t - a) (b - t) from
    lt_min (by linarith [ht'.1]) (by linarith [ht'.2]))
  have h1 := lt_of_lt_of_le hk1 (min_le_left _ _)
  have h2 := lt_of_lt_of_le hk1 (min_le_right _ _)
  exact ht k ⟨by linarith, by linarith⟩

end ReactionDiffusionLib.Cauchy
