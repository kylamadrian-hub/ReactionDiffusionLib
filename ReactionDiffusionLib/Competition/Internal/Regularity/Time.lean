/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Regularity.Diff
public import ReactionDiffusionLib.Competition.Internal.Cauchy.KernelHelpers

/-!
# The time derivative of a mild solution

Let `st_Mild w Q a b M`. If at time `t` the slice `φ = w(t, ·)` has bounded derivatives `φ'`,
`φ''` with `φ''` Lipschitz, and `Q` is Lipschitz in `x` on the slab and continuous in time at
`(t, x)`, then `s ↦ w(s, x)` has right derivative `φ''(x) + Q(t, x)` at `t`
(`lv_right_deriv`). With continuity in `t` of `w_xx + Q` this gives the two-sided derivative
(`hasDerivAt_of_right`, `lv_time_deriv`).

* `lv_heat_incr`: `|G_h ⋆ φ(x) − φ(x) − h φ''(x)| ≤ 13 C₂ √h h`, from
  `∂_s (G_s ⋆ φ) = G_s ⋆ φ''` (`st_conv_heat`, `st_conv_deriv` twice) and
  `|G_s ⋆ φ'' − φ''| ≤ 13 C₂ √s` (`st_conv_sub_le`);
* `lv_src_avg`: `|∫₀ʰ G_{h−τ} ⋆ Q(t + τ)(x) dτ − h Q(t, x)| ≤ ε h` for small `h`;
* `hasDerivAt_of_right`: a continuous function with a continuous right derivative on an open
  interval is differentiable there (`constant_of_has_deriv_right_zero` and the fundamental
  theorem of calculus).
-/

public section

open ReactionDiffusionLib.Cauchy ReactionDiffusionLib.Heat

namespace ReactionDiffusionLib.Competition.Internal.Regularity

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy Real

/-- A Lipschitz function is continuous. -/
theorem lv_continuous_of_lip {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, |f x - f y| ≤ C * |x - y|) : Continuous f := by
  refine Metric.continuous_iff.2 fun y ε hε => ⟨ε / (C + 1), by positivity, fun z hz => ?_⟩
  rw [Real.dist_eq] at hz ⊢
  have hC1 : 0 < C + 1 := by linarith
  calc |f z - f y| ≤ C * |z - y| := h z y
    _ ≤ (C + 1) * |z - y| := by nlinarith [abs_nonneg (z - y)]
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := by field_simp

/-- **Increment of the heat semigroup on `C²` data** with Lipschitz second derivative. -/
theorem lv_heat_incr {φ φ' φ'' : ℝ → ℝ} {M K₁ K₂ C₂ : ℝ}
    (hφm : Measurable φ) (hφM : ∀ y, |φ y| ≤ M)
    (hφ' : ∀ y, HasDerivAt φ (φ' y) y) (hφ'' : ∀ y, HasDerivAt φ' (φ'' y) y)
    (hK₁ : ∀ y, |φ' y| ≤ K₁) (hK₂ : ∀ y, |φ'' y| ≤ K₂)
    (hC₂ : 0 ≤ C₂) (hlip : ∀ x y, |φ'' x - φ'' y| ≤ C₂ * |x - y|) {h : ℝ} (hh : 0 < h)
    (x : ℝ) : |heatConv h φ x - φ x - h * φ'' x| ≤ 13 * C₂ * √h * h := by
  have hK₁0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have hK₂0 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
  have hφ'm : Measurable φ' :=
    (continuous_iff_continuousAt.2 fun y => (hφ'' y).continuousAt).measurable
  have hφ''m : Measurable φ'' := (lv_continuous_of_lip hC₂ hlip).measurable
  have hlipφ := lip_of_hasDerivAt hφ' hK₁
  have hlipφ' := lip_of_hasDerivAt hφ'' hK₂
  have hder : ∀ s, 0 < s → HasDerivAt (fun s => heatConv s φ x) (heatConv s φ'' x) s := by
    intro s hs
    have h1 := heatConv_heatEquation hs hφm hφM x
    have e1 : deriv (heatConv s φ) = heatConv s φ' := funext fun y =>
      (hasDerivAt_heatConv_of_lipschitz hs hK₁0 hφm hφ'm
        (fun x => integrable_heatKernel_mul s x hφm.aestronglyMeasurable hφM) hlipφ
        (ae_of_all _ hφ') y).deriv
    have e2 : deriv (heatConv s φ') x = heatConv s φ'' x :=
      (hasDerivAt_heatConv_of_lipschitz hs hK₂0 hφ'm hφ''m
        (fun x => integrable_heatKernel_mul s x hφ'm.aestronglyMeasurable hK₁) hlipφ'
        (ae_of_all _ hφ'') x).deriv
    rw [e1, e2] at h1
    exact h1
  have key : ∀ ε ∈ Ioo 0 h, |heatConv h φ x - φ x - h * φ'' x| ≤
      13 * C₂ * √h * h + (13 * K₁ * √ε + ε * K₂) := by
    intro ε hε
    have hf : ∀ s ∈ Icc ε h, HasDerivWithinAt (fun s => heatConv s φ x - s * φ'' x)
        (heatConv s φ'' x - φ'' x) (Icc ε h) s := fun s hs =>
      (((hder s (by linarith [hε.1, hs.1])).sub
        ((hasDerivAt_id s).mul_const (φ'' x))).congr_deriv (by simp)).hasDerivWithinAt
    have hb : ∀ s ∈ Icc ε h, ‖heatConv s φ'' x - φ'' x‖ ≤ 13 * C₂ * √h := fun s hs => by
      have hs0 : 0 < s := by linarith [hε.1, hs.1]
      rw [Real.norm_eq_abs]
      refine (st_conv_sub_le hs0 hC₂
        (fun x => integrable_heatKernel_mul s x hφ''m.aestronglyMeasurable hK₂) hlip x).trans ?_
      have := Real.sqrt_le_sqrt hs.2
      gcongr
    have hmv := (convex_Icc ε h).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
      (left_mem_Icc.2 hε.2.le) (right_mem_Icc.2 hε.2.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hε.2)] at hmv
    have h0 := st_conv_sub_le hε.1 hK₁0
      (fun x => integrable_heatKernel_mul ε x hφm.aestronglyMeasurable hφM) hlipφ x
    have h3 : |ε * φ'' x| ≤ ε * K₂ := by
      rw [abs_mul, abs_of_pos hε.1]; exact mul_le_mul_of_nonneg_left (hK₂ x) hε.1.le
    have hsq : 0 ≤ 13 * C₂ * √h := by positivity
    have e : heatConv h φ x - φ x - h * φ'' x = ((heatConv h φ x - h * φ'' x) -
        (heatConv ε φ x - ε * φ'' x)) + (heatConv ε φ x - φ x) - ε * φ'' x := by ring
    rw [e]
    have a1 := abs_sub ((heatConv h φ x - h * φ'' x) - (heatConv ε φ x - ε * φ'' x) +
      (heatConv ε φ x - φ x)) (ε * φ'' x)
    have a2 := abs_add_le ((heatConv h φ x - h * φ'' x) - (heatConv ε φ x - ε * φ'' x))
      (heatConv ε φ x - φ x)
    have a3 : 13 * C₂ * √h * (h - ε) ≤ 13 * C₂ * √h * h :=
      mul_le_mul_of_nonneg_left (by linarith [hε.1]) hsq
    linarith
  have hlim : Tendsto (fun ε => 13 * C₂ * √h * h + (13 * K₁ * √ε + ε * K₂)) (𝓝[>] 0)
      (𝓝 (13 * C₂ * √h * h)) := by
    have : Tendsto (fun ε : ℝ => 13 * C₂ * √h * h + (13 * K₁ * √ε + ε * K₂)) (𝓝 0)
        (𝓝 (13 * C₂ * √h * h + (13 * K₁ * √0 + 0 * K₂))) :=
      ((continuous_const.add ((continuous_const.mul continuous_sqrt).add
        (continuous_id.mul continuous_const))).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT hh] with ε hε using key ε hε)

/-- First absolute moment of the heat kernel. -/
theorem lv_abs_moment {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Integrable (fun z => ReactionDiffusionLib.heatKernel s (x - z) * |z - x|) ∧
      ∫ z, ReactionDiffusionLib.heatKernel s (x - z) * |z - x| = 2 * s / √(π * s) := by
  have e : (fun y => |y| * ReactionDiffusionLib.heatKernel s y) = fun y => 2 * s * |hkD s y| := by
    funext y
    unfold hkD
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s),
      abs_of_nonneg (heatKernel_nonneg s y)]
    field_simp
  have hi : Integrable (fun y => |y| * ReactionDiffusionLib.heatKernel s y) := by
    rw [e]; exact ((integrable_hkD hs).abs.const_mul (2 * s))
  have e2 : (fun z => ReactionDiffusionLib.heatKernel s (x - z) * |z - x|) =
      fun z => (fun y => |y| * ReactionDiffusionLib.heatKernel s y) (x - z) := by
    funext z; simp only; rw [abs_sub_comm]; ring
  rw [e2]
  refine ⟨hi.comp_sub_left x, ?_⟩
  rw [integral_sub_left_eq_self (fun y => |y| * ReactionDiffusionLib.heatKernel s y) volume x]
  exact integral_abs_mul_heatKernel hs

theorem lv_two_s_le {s : ℝ} (hs : 0 < s) : 2 * s / √(π * s) ≤ 2 * √s := by
  have hss : 0 < √s := Real.sqrt_pos.2 hs
  have hpi : 1 ≤ √π := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith [pi_gt_three])
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity)), Real.sqrt_mul pi_pos.le]
  have h2 : √s * √s = s := Real.mul_self_sqrt hs.le
  nlinarith [mul_le_mul_of_nonneg_left hpi (by positivity : (0 : ℝ) ≤ 2 * s)]

/-- One heat convolution of the source, compared with `Q(t, x)`. -/
theorem lv_src_point {Q : ℝ × ℝ → ℝ} {M B ε s σ x : ℝ} (hQm : Measurable Q)
    (hQM : ∀ q, |Q q| ≤ M) (hs : 0 < s) (hB : 0 ≤ B) (c : ℝ)
    (hQ : ∀ z, |Q (σ, z) - c| ≤ B * |z - x| + ε) :
    |(∫ z, ReactionDiffusionLib.heatKernel s (x - z) * Q (σ, z)) - c| ≤ B * (2 * √s) + ε := by
  obtain ⟨hmi, hmo⟩ := lv_abs_moment hs x
  have hGi := integrable_heatKernel_sub hs x
  have hQσm : Measurable (fun z => Q (σ, z)) := hQm.comp (measurable_const.prodMk measurable_id)
  have hi1 : Integrable (fun z => ReactionDiffusionLib.heatKernel s (x - z) * Q (σ, z)) :=
    integrable_heatKernel_mul s x hQσm.aestronglyMeasurable fun z => hQM _
  have e : (∫ z, ReactionDiffusionLib.heatKernel s (x - z) * Q (σ, z)) - c =
      ∫ z, ReactionDiffusionLib.heatKernel s (x - z) * (Q (σ, z) - c) := by
    rw [show (fun z => ReactionDiffusionLib.heatKernel s (x - z) * (Q (σ, z) - c)) =
      fun z => ReactionDiffusionLib.heatKernel s (x - z) * Q (σ, z) -
          ReactionDiffusionLib.heatKernel s (x - z) * c by
        funext z; ring, integral_sub hi1 (hGi.mul_const c), integral_mul_const,
      integral_heatKernel_sub hs x, one_mul]
  rw [e]
  have hdom : Integrable (fun z => B * (ReactionDiffusionLib.heatKernel s (x - z) * |z - x|) +
      ε * ReactionDiffusionLib.heatKernel s (x - z)) := (hmi.const_mul B).add (hGi.const_mul ε)
  calc |∫ z, ReactionDiffusionLib.heatKernel s (x - z) * (Q (σ, z) - c)|
      ≤ ∫ z, B * (ReactionDiffusionLib.heatKernel s (x - z) * |z - x|) + ε *
          ReactionDiffusionLib.heatKernel s (x - z) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hdom (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
        have := mul_le_mul_of_nonneg_left (hQ z) (heatKernel_nonneg s (x - z))
        linarith
    _ = B * (2 * s / √(π * s)) + ε := by
        rw [integral_add (hmi.const_mul B) (hGi.const_mul ε), integral_const_mul,
          integral_const_mul, hmo, integral_heatKernel_sub hs x, mul_one]
    _ ≤ B * (2 * √s) + ε := by gcongr; exact lv_two_s_le hs

/-- **Average of the source over a short time step.** -/
theorem lv_src_avg {Q : ℝ × ℝ → ℝ} {a b B M : ℝ} (hQm : Measurable Q) (hQM : ∀ q, |Q q| ≤ M)
    (hB : 0 ≤ B) (hQL : ∀ t ∈ Ioo a b, ∀ x y, |Q (t, x) - Q (t, y)| ≤ B * |x - y|)
    {t x : ℝ} (ht : t ∈ Ioo a b) (hQc : ContinuousAt (fun s => Q (s, x)) t) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ h, 0 < h → h < δ →
      |(∫ τ in (0 : ℝ)..h, ∫ z, ReactionDiffusionLib.heatKernel (h - τ) (x - z) * Q (t + τ, z)) - h
          * Q (t, x)| ≤
        ε * h := by
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.1 hQc (ε / 2) (by positivity)
  set δ₂ := (ε / (4 * (B + 1))) ^ 2 with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  refine ⟨min (min δ₁ δ₂) (b - t), lt_min (lt_min hδ₁ hδ₂0) (by linarith [ht.2]),
    fun h hh hhδ => ?_⟩
  have hh1 : h < δ₁ := (hhδ.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hh2 : h < δ₂ := (hhδ.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hh3 : h < b - t := hhδ.trans_le (min_le_right _ _)
  have hQm' : Measurable (fun p : ℝ × ℝ => Q (t + p.1, p.2)) :=
    hQm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hii : IntervalIntegrable
      (fun τ => ∫ z, ReactionDiffusionLib.heatKernel (h - τ) (x - z) * Q (t + τ, z)) volume 0 h :=
    intervalIntegrable_of_bdd_aestronglyMeasurable (stronglyMeasurable_heatConv_param hQm' h
        x).aestronglyMeasurable
      (fun τ => dh_conv_abs_le _ _ fun z => hQM _) 0 h
  have e : (∫ τ in (0 : ℝ)..h, ∫ z, ReactionDiffusionLib.heatKernel (h - τ) (x - z) * Q (t + τ, z))
      -
      h * Q (t, x) = ∫ τ in (0 : ℝ)..h,
        ((∫ z, ReactionDiffusionLib.heatKernel (h - τ) (x - z) * Q (t + τ, z)) - Q (t, x)) := by
    rw [intervalIntegral.integral_sub hii intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [e, ← Real.norm_eq_abs]
  have hsq : B * (2 * √h) ≤ ε / 2 := by
    have h1 : √h < ε / (4 * (B + 1)) := by
      rw [show ε / (4 * (B + 1)) = √δ₂ by rw [hδ₂, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt hh.le hh2
    have h2 : B * (2 * √h) ≤ (B + 1) * (2 * (ε / (4 * (B + 1)))) := by
      gcongr; linarith
    calc B * (2 * √h) ≤ (B + 1) * (2 * (ε / (4 * (B + 1)))) := h2
      _ = ε / 2 := by field_simp; ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hh.le
    (f := fun τ => (∫ z, ReactionDiffusionLib.heatKernel (h - τ) (x - z) * Q (t + τ, z)) - Q (t, x))
    (g := fun _ => ε) ?_ intervalIntegrable_const
  · simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hbound
  filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) h] with τ hne hτ
  have hs : 0 < h - τ := sub_pos.2 (lt_of_le_of_ne hτ.2 hne)
  have hτt : t + τ ∈ Ioo a b := ⟨by linarith [ht.1, hτ.1], by linarith [hτ.2]⟩
  rw [Real.norm_eq_abs]
  have hct : |Q (t + τ, x) - Q (t, x)| < ε / 2 := by
    have := hc (x := t + τ) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;>
      linarith [hτ.1, hτ.2])
    rwa [Real.dist_eq] at this
  have hpt := lv_src_point (σ := t + τ) (ε := ε / 2) hQm hQM hs hB (Q (t, x)) fun z => by
    have h1 := hQL _ hτt z x
    calc |Q (t + τ, z) - Q (t, x)| ≤ |Q (t + τ, z) - Q (t + τ, x)| +
          |Q (t + τ, x) - Q (t, x)| := abs_sub_le _ _ _
      _ ≤ B * |z - x| + ε / 2 := by linarith
  have hsh : B * (2 * √(h - τ)) ≤ B * (2 * √h) := by
    gcongr; linarith [hτ.1]
  linarith

/-- **Right derivative in time** of a mild solution whose slice is `C²` with Lipschitz second
derivative. -/
theorem lv_right_deriv {w Q : ℝ × ℝ → ℝ} {a b M B K₁ K₂ C₂ : ℝ} (hw : IsWholeLineMild w Q a b M)
    (hB : 0 ≤ B) (hQL : ∀ t ∈ Ioo a b, ∀ x y, |Q (t, x) - Q (t, y)| ≤ B * |x - y|)
    {t : ℝ} (ht : t ∈ Ioo a b) {φ' φ'' : ℝ → ℝ}
    (hφ' : ∀ y, HasDerivAt (fun y => w (t, y)) (φ' y) y) (hφ'' : ∀ y, HasDerivAt φ' (φ'' y) y)
    (hK₁ : ∀ y, |φ' y| ≤ K₁) (hK₂ : ∀ y, |φ'' y| ≤ K₂)
    (hC₂ : 0 ≤ C₂) (hlip : ∀ x y, |φ'' x - φ'' y| ≤ C₂ * |x - y|) (x : ℝ)
    (hQc : ContinuousAt (fun s => Q (s, x)) t) :
    HasDerivWithinAt (fun s => w (s, x)) (φ'' x + Q (t, x)) (Ici t) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hsrc⟩ := lv_src_avg hw.src_measurable hw.src_bound hB hQL ht
    (hQc) (ε := c / 2) (by positivity)
  set δ' := (c / (2 * (13 * C₂ + 1))) ^ 2 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hmem : Ico t (t + min (min δ δ') (b - t)) ∈ 𝓝[Ici t] t :=
    Ico_mem_nhdsGE (by have := lt_min (lt_min hδ hδ'0) (sub_pos.2 ht.2); linarith)
  filter_upwards [hmem] with y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hty
  · simp
  set h := y - t with hhdef
  have hh : 0 < h := sub_pos.2 hty
  have hhm : h < min (min δ δ') (b - t) := by rw [hhdef]; linarith [hy.2]
  have hh1 : h < δ := (hhm.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hh2 : h < δ' := (hhm.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hh3 : t + h < b := by linarith [hhm.trans_le (min_le_right _ _)]
  have hr := hw.restart t h x ht.1 hh hh3
  rw [show t + h = y by rw [hhdef]; ring] at hr
  have hφm : Measurable (fun y => w (t, y)) := (IsWholeLineMild.continuous_slice hw ht).measurable
  have hinc := lv_heat_incr hφm (hw.bound t ht) hφ' hφ'' hK₁ hK₂ hC₂ hlip hh x
  have hs := hsrc h hh hh1
  have hsq : 13 * C₂ * √h ≤ c / 2 := by
    have h1 : √h < c / (2 * (13 * C₂ + 1)) := by
      rw [show c / (2 * (13 * C₂ + 1)) = √δ' by rw [hδ', Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt hh.le hh2
    calc 13 * C₂ * √h ≤ (13 * C₂ + 1) * (c / (2 * (13 * C₂ + 1))) := by
          gcongr; linarith
      _ = c / 2 := by field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos hh, hr]
  have e : heatConv h (fun y => w (t, y)) x +
      (∫ τ in (0 : ℝ)..h, ∫ z, ReactionDiffusionLib.heatKernel (h - τ) (x - z) * Q (t + τ, z)) - w
          (t, x) -
      h * (φ'' x + Q (t, x)) = (heatConv h (fun y => w (t, y)) x - w (t, x) - h * φ'' x) +
      ((∫ τ in (0 : ℝ)..h, ∫ z, ReactionDiffusionLib.heatKernel (h - τ) (x - z) * Q (t + τ, z)) -
        h * Q (t, x)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : 13 * C₂ * √h * h ≤ c / 2 * h := mul_le_mul_of_nonneg_right hsq hh.le
  linarith

/-- **A continuous function with a continuous right derivative is differentiable.** -/
theorem hasDerivAt_of_right {g ρ : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Ioo a b))
    (hρ : ContinuousOn ρ (Ioo a b)) (hr : ∀ s ∈ Ioo a b, HasDerivWithinAt g (ρ s) (Ici s) s)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt g (ρ t) t := by
  set t₀ := (a + t) / 2 with ht₀
  set t₂ := (t + b) / 2 with ht₂
  have ht₀m : t₀ ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
  have hsub : Icc t₀ t₂ ⊆ Ioo a b := fun s hs =>
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have hI : ∀ s ∈ Ioo a b, HasDerivAt (fun s => ∫ r in t₀..s, ρ r) (ρ s) s := by
    intro s hs
    exact intervalIntegral.integral_hasDerivAt_right
      ((hρ.mono ((ordConnected_Ioo).uIcc_subset ht₀m hs)).intervalIntegrable)
      (hρ.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hρ.continuousAt (Ioo_mem_nhds hs.1 hs.2))
  have hconst := constant_of_has_deriv_right_zero (f := fun s => g s - ∫ r in t₀..s, ρ r)
    (a := t₀) (b := t₂)
    ((hg.mono hsub).sub (fun s hs => (hI s (hsub hs)).continuousAt.continuousWithinAt))
    (fun s hs => by
      have hs' : s ∈ Ioo a b := hsub (Ico_subset_Icc_self hs)
      have := (hr s hs').sub (hI s hs').hasDerivWithinAt
      rwa [sub_self] at this)
  have hev : (fun s => g t₀ + ∫ r in t₀..s, ρ r) =ᶠ[𝓝 t] g := by
    filter_upwards [Icc_mem_nhds (show t₀ < t by linarith [ht.1])
      (show t < t₂ by linarith [ht.2])] with s hs
    have := hconst s hs
    simp only [intervalIntegral.integral_same, sub_zero] at this
    linarith
  exact ((hI t ht).const_add (g t₀)).congr_of_eventuallyEq hev.symm

/-- **The time derivative of a mild solution**: `∂_t w = w_xx + Q` on the slab. -/
theorem lv_time_deriv {w Q wx wxx : ℝ × ℝ → ℝ} {a b M B K₁ K₂ C₂ : ℝ}
    (hw : IsWholeLineMild w Q a b M) (hB : 0 ≤ B)
    (hQL : ∀ t ∈ Ioo a b, ∀ x y, |Q (t, x) - Q (t, y)| ≤ B * |x - y|)
    (hwx : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun y => w (t, y)) (wx (t, x)) x)
    (hwxx : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun y => wx (t, y)) (wxx (t, x)) x)
    (hK₁ : ∀ t ∈ Ioo a b, ∀ x, |wx (t, x)| ≤ K₁) (hK₂ : ∀ t ∈ Ioo a b, ∀ x, |wxx (t, x)| ≤ K₂)
    (hC₂ : 0 ≤ C₂) (hlip : ∀ t ∈ Ioo a b, ∀ x y, |wxx (t, x) - wxx (t, y)| ≤ C₂ * |x - y|)
    (hQc : ContinuousOn Q (Ioo a b ×ˢ univ)) (hwxxc : ContinuousOn wxx (Ioo a b ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    HasDerivAt (fun s => w (s, x)) (wxx (t, x) + Q (t, x)) t := by
  have hsl : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (Ioo a b ×ˢ univ) →
      ContinuousOn (fun s => F (s, x)) (Ioo a b) := fun hF =>
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, mem_univ _⟩
  refine hasDerivAt_of_right (ρ := fun s => wxx (s, x) + Q (s, x)) (hsl hw.continuousOn)
    ((hsl hwxxc).add (hsl hQc)) (fun s hs => ?_) ht
  exact lv_right_deriv hw hB hQL hs (hwx s hs) (hwxx s hs) (hK₁ s hs) (hK₂ s hs) hC₂ (hlip s hs) x
    ((hsl hQc).continuousAt (Ioo_mem_nhds hs.1 hs.2))

end ReactionDiffusionLib.Competition.Internal.Regularity
