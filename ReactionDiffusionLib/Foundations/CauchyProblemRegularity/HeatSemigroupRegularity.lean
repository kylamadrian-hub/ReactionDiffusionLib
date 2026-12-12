/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.TimeLipKernelEstimates
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.HeatConvSecondDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Heat-kernel facts used to recover strong solutions from mild ones

The regularity results of this folder derive the field `strong` of `IsCauchySol`
(`W^{2,1}`-type derivatives
and the equation almost everywhere) from the Duhamel formula. This file contains the facts about
the heat semigroup `heatConv ε w = G_ε ⋆ w` that do not involve the equation:

* `differentiable_heatConv`, `heatConv_heatEquation`: `G_ε ⋆ w` is twice differentiable and
  `∂_ε (G_ε ⋆ w) = (G_ε ⋆ w)''` (from `hasDerivAt_heatConv_time`);
* `hasDerivAt_heatConv_of_lipschitz`: `(G_ε ⋆ f)' = G_ε ⋆ f'` for a Lipschitz `f` (`f'` its a.e.
  derivative);
* `st_conv_sub_le`: `|G_ε ⋆ f − f| ≤ 13 C √ε` for a `C`-Lipschitz `f`;
* `ae_eq_zero_of_heatConv_eq_zero`: a bounded measurable `f` with `G_ε ⋆ f = 0` along `ε = 1/(k+1)`
  vanishes almost everywhere;
* `lipschitz_of_heatConv_incr`: if `‖G_h ⋆ w − w‖_∞ ≤ C h` for small `h` and `w` is differentiable,
  then `w'` is `C`-Lipschitz (the generator of the heat semigroup on `L^∞` is `w ↦ w''`).
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- `G_ε ⋆ w` has derivative `∫ eqK(ε, x − z) w(z) dz`. -/
private lemma st_conv_hasDerivAt1 {ε M : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ y, |w y| ≤ M) (x : ℝ) :
    HasDerivAt (heatConv ε w) (∫ z, eqK ε (x - z) * w z) x := by
  have h := hasDerivAt_heatConv_drift (c := 0) hε hw.aestronglyMeasurable hM x
  simp only [sub_zero] at h
  exact h

/-- The derivative of `G_ε ⋆ w` has derivative `∫ hkDD(ε, x − z) w(z) dz`. -/
private lemma st_conv_hasDerivAt2 {ε M : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ y, |w y| ≤ M) (x : ℝ) :
    HasDerivAt (fun y => ∫ z, eqK ε (y - z) * w z)
      (∫ z, ReactionDiffusionLib.Heat.hkDD ε (x - z) * w z) x :=
  hasDerivAt_conv_heatKernelDeriv hε hw.aestronglyMeasurable hM x

private lemma st_deriv_conv {ε M : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ y, |w y| ≤ M) : deriv (heatConv ε w) = fun y => ∫ z, eqK ε (y - z) * w z :=
  funext fun x => (st_conv_hasDerivAt1 hε hw hM x).deriv

private lemma st_deriv2_conv {ε M : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ y, |w y| ≤ M) :
    deriv (deriv (heatConv ε w)) = fun y => ∫ z, ReactionDiffusionLib.Heat.hkDD ε
    (y - z) * w z := by
  rw [st_deriv_conv hε hw hM]
  exact funext fun x => (st_conv_hasDerivAt2 hε hw hM x).deriv

/-- `G_ε ⋆ w` is differentiable, and so is its derivative (replaces TauCeti's smoothness). -/
lemma differentiable_heatConv {ε M : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ y, |w y| ≤ M) :
    Differentiable ℝ (heatConv ε w) ∧ Differentiable ℝ (deriv (heatConv ε w)) := by
  refine ⟨fun x => (st_conv_hasDerivAt1 hε hw hM x).differentiableAt, ?_⟩
  rw [st_deriv_conv hε hw hM]
  exact fun x => (st_conv_hasDerivAt2 hε hw hM x).differentiableAt

/-- **The heat equation** for `G_ε ⋆ w`, `w` bounded: `∂_ε (G_ε ⋆ w)(x) = (G_ε ⋆ w)''(x)`. -/
lemma heatConv_heatEquation {ε M : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw : Measurable w)
    (hM : ∀ y, |w y| ≤ M) (x : ℝ) :
    HasDerivAt (fun s => heatConv s w x) (deriv (deriv (heatConv ε w)) x) ε := by
  rw [st_deriv2_conv hε hw hM]
  exact hasDerivAt_heatConv_time hε hw.aestronglyMeasurable hM x

/-- `G_ε ⋆ f (x) = ∫ G_ε(z) f(x − z) dz`. -/
private lemma st_conv_comm (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    heatConv ε f x = ∫ z, heatKernel ε z * f (x - z) := by
  unfold heatConv
  rw [← integral_sub_left_eq_self (fun z => heatKernel ε z * f (x - z)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [sub_sub_cancel]

/-- If `‖G_h ⋆ w − w‖_∞ ≤ C` then `‖G_{ε+h} ⋆ w − G_ε ⋆ w‖_∞ ≤ C`. -/
private lemma st_conv_add_sub {ε h M C : ℝ} (hε : 0 < ε) (hh : 0 < h) {w : ℝ → ℝ}
    (hw : Measurable w)
    (hM : ∀ y, |w y| ≤ M) (hinc : ∀ y, |heatConv h w y - w y| ≤ C) (x : ℝ) :
    |heatConv (ε + h) w x - heatConv ε w x| ≤ C := by
  have h1 := heatConv_heatConv hε hh x hw hM
  have hi1 : Integrable (fun y => heatKernel ε (x - y) * heatConv h w y) :=
    integrable_heatKernel_mul ε x (stronglyMeasurable_heatConv h hw).aestronglyMeasurable
      (fun y => dh_conv_abs_le h y hM)
  have hi2 : Integrable (fun y => heatKernel ε (x - y) * w y) :=
    integrable_heatKernel_mul ε x hw.aestronglyMeasurable hM
  have hsub : heatConv (ε + h) w x - heatConv ε w x =
      ∫ y, heatKernel ε (x - y) * (heatConv h w y - w y) := by
    rw [← h1]
    change (∫ y, heatKernel ε (x - y) * heatConv h w y) - (∫ y, heatKernel ε (x - y) * w y) = _
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; ring
  rw [hsub]
  exact dh_conv_abs_le ε x hinc

/-- **Derivative of the heat convolution of a Lipschitz function**: `(G_ε ⋆ f)' = G_ε ⋆ f'`,
where `f'` is the almost everywhere derivative of `f`. -/
theorem hasDerivAt_heatConv_of_lipschitz {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {f f' : ℝ → ℝ}
    (hfm : Measurable f)
    (hf'm : Measurable f') (hint : ∀ x, Integrable (fun y => heatKernel ε (x - y) * f y))
    (hlip : ∀ x y, |f x - f y| ≤ C * |x - y|) (hd : ∀ᵐ y, HasDerivAt f (f' y) y) (x₀ : ℝ) :
    HasDerivAt (heatConv ε f) (heatConv ε f' x₀) x₀ := by
  have hGc : Continuous (heatKernel ε) := (Heat.continuous_heatKernel _)
  have hfun : heatConv ε f = fun x => ∫ z, heatKernel ε z * f (x - z) := funext (st_conv_comm ε f)
  rw [hfun, st_conv_comm ε f' x₀]
  have hGi : Integrable (fun z => heatKernel ε z) := by
    have h := Heat.integrable_heatKernel_sub hε 0
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [zero_sub, Heat.heatKernel_neg]
  have hd' : ∀ᵐ z, HasDerivAt f (f' (x₀ - z)) (x₀ - z) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure ℝ) x₀).ae
      (p := fun y => HasDerivAt f (f' y) y) hd
  have hFm : ∀ x, AEStronglyMeasurable (fun z => heatKernel ε z * f (x - z)) volume := fun x =>
    (hGc.measurable.mul (hfm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hF'm : AEStronglyMeasurable (fun z => heatKernel ε z * f' (x₀ - z)) volume :=
    (hGc.measurable.mul (hf'm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hFi : Integrable (fun z => heatKernel ε z * f (x₀ - z)) := by
    have h1 := (hint x₀).comp_sub_left x₀
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp only [sub_sub_cancel]
  have hLip : ∀ᵐ z ∂(volume : Measure ℝ), LipschitzOnWith (Real.nnabs (C * heatKernel ε z))
      (fun x => heatKernel ε z * f (x - z)) univ := by
    refine Eventually.of_forall fun z => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    have hG := Heat.heatKernel_nonneg ε z
    have h1 := hlip (x - z) (y - z)
    rw [show x - z - (y - z) = x - y by ring] at h1
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg hC hG), ← mul_sub,
      abs_mul, abs_of_nonneg hG]
    calc heatKernel ε z * |f (x - z) - f (y - z)| ≤ heatKernel ε z * (C * |x - y|) :=
          mul_le_mul_of_nonneg_left h1 hG
      _ = C * heatKernel ε z * |x - y| := by ring
  have hDiff : ∀ᵐ z ∂(volume : Measure ℝ), HasDerivAt (fun x => heatKernel ε z * f (x - z))
      (heatKernel ε z * f' (x₀ - z)) x₀ := by
    filter_upwards [hd'] with z hz
    exact (HasDerivAt.comp_sub_const x₀ z hz).const_mul (heatKernel ε z)
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (F := fun x z => heatKernel ε z * f (x - z)) (F' := fun z => heatKernel ε z * f' (x₀ - z))
    (x₀ := x₀) (s := univ) (bound := fun z => C * heatKernel ε z) univ_mem
    (Eventually.of_forall hFm) hFi hF'm hLip (hGi.const_mul C) hDiff).2

/-- `|G_ε ⋆ f − f| ≤ 13 C √ε` for a `C`-Lipschitz function `f`. -/
private lemma st_conv_sub_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hint : ∀ x, Integrable (fun y => heatKernel ε (x - y) * f y))
    (hlip : ∀ x y, |f x - f y| ≤ C * |x - y|) (x : ℝ) :
    |heatConv ε f x - f x| ≤ 13 * C * Real.sqrt ε := by
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = Real.sqrt ε := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact Real.sqrt_pos.2 hε
  have hδ2 : δ * δ = ε := by rw [hδdef]; exact Real.mul_self_sqrt hε.le
  rw [← hδdef]
  have hGi := Heat.integrable_heatKernel_sub hε x
  have hG1 := Heat.integral_heatKernel_sub hε x
  obtain ⟨hS1, hS2⟩ := tl_hk_sq_moment hε x
  have hdec : heatConv ε f x - f x = ∫ y, heatKernel ε (x - y) * (f y - f x) := by
    have e : (fun y => heatKernel ε (x - y) * (f y - f x)) =
        fun y => heatKernel ε (x - y) * f y - f x * heatKernel ε (x - y) := by
      funext y; ring
    rw [e, integral_sub (hint x) (hGi.const_mul _), integral_const_mul, hG1, mul_one]
    rfl
  rw [hdec]
  have hb1 : Integrable (fun y => C / δ * (heatKernel ε (x - y) * (y - x) ^ 2)) :=
    hS1.const_mul _
  have hb2 : Integrable (fun y => C * δ * heatKernel ε (x - y)) := hGi.const_mul _
  have hb : Integrable (fun y => C / δ * (heatKernel ε (x - y) * (y - x) ^ 2) +
      C * δ * heatKernel ε (x - y)) := hb1.add hb2
  have hle := norm_integral_le_of_norm_le hb
    (f := fun y => heatKernel ε (x - y) * (f y - f x)) (Eventually.of_forall fun y => by
      have hG := Heat.heatKernel_nonneg ε (x - y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
      have h1 := hlip y x
      have h2 : |y - x| ≤ (y - x) ^ 2 / δ + δ := by
        rw [← sub_nonneg]
        have e : (y - x) ^ 2 / δ + δ - |y - x| = ((|y - x| - δ) ^ 2 + δ * |y - x|) / δ := by
          field_simp
          rw [← sq_abs (y - x)]; ring
        rw [e]
        have := abs_nonneg (y - x)
        positivity
      change heatKernel ε (x - y) * |f y - f x| ≤
        C / δ * (heatKernel ε (x - y) * (y - x) ^ 2) + C * δ * heatKernel ε (x - y)
      calc heatKernel ε (x - y) * |f y - f x|
          ≤ heatKernel ε (x - y) * (C * ((y - x) ^ 2 / δ + δ)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC)) hG
        _ = C / δ * (heatKernel ε (x - y) * (y - x) ^ 2) + C * δ * heatKernel ε (x - y) := by
            ring)
  rw [Real.norm_eq_abs] at hle
  refine hle.trans ?_
  rw [integral_add hb1 hb2, integral_const_mul, integral_const_mul, hG1, mul_one]
  have h3 : C / δ * ∫ y, heatKernel ε (x - y) * (y - x) ^ 2 ≤ C / δ * (12 * ε) :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  have h4 : C / δ * (12 * ε) = 12 * C * δ := by
    rw [← hδ2]; field_simp
  linarith

/-- A measurable function with `|Ψ(y)| ≤ M |y|` is integrable against the heat kernel. -/
private lemma st_lin_integrable {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) {Ψ : ℝ → ℝ} (hΨm : Measurable Ψ)
    (hΨ : ∀ y, |Ψ y| ≤ M * |y|) (x : ℝ) :
    Integrable (fun y => heatKernel ε (x - y) * Ψ y) := by
  have hGi := Heat.integrable_heatKernel_sub hε x
  obtain ⟨hS1, -⟩ := tl_hk_sq_moment hε x
  refine ((hGi.const_mul (M * (|x| + 1))).add (hS1.const_mul M)).mono' ?_
    (Eventually.of_forall fun y => ?_)
  · exact (((Heat.continuous_heatKernel _).comp (continuous_const.sub continuous_id)).measurable.mul
      hΨm).aestronglyMeasurable
  · have hG := Heat.heatKernel_nonneg ε (x - y)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
    have h1 : |y| ≤ |x| + |y - x| := by
      have := abs_add_le x (y - x)
      rwa [add_sub_cancel] at this
    have h2 : |y - x| ≤ 1 + (y - x) ^ 2 := by
      nlinarith [sq_nonneg (|y - x| - 1), sq_abs (y - x), abs_nonneg (y - x)]
    change heatKernel ε (x - y) * |Ψ y| ≤
      M * (|x| + 1) * heatKernel ε (x - y) + M * (heatKernel ε (x - y) * (y - x) ^ 2)
    calc heatKernel ε (x - y) * |Ψ y|
        ≤ heatKernel ε (x - y) * (M * (|x| + 1 + (y - x) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            ((hΨ y).trans (mul_le_mul_of_nonneg_left (by linarith) hM)) hG
      _ = M * (|x| + 1) * heatKernel ε (x - y) +
            M * (heatKernel ε (x - y) * (y - x) ^ 2) := by ring

/-- **Injectivity of the heat semigroup on bounded functions** (along `ε = 1/(k+1)`): if
`G_ε ⋆ f = 0` for these `ε`, then `f = 0` almost everywhere. -/
theorem ae_eq_zero_of_heatConv_eq_zero {M : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (h0 : ∀ k : ℕ, ∀ x, heatConv (1 / ((k : ℝ) + 1)) f x = 0) : ∀ᵐ x, f x = 0 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hfi : ∀ a b, IntervalIntegrable f volume a b :=
    intervalIntegrable_of_bdd_aestronglyMeasurable hf.aestronglyMeasurable hM
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun x => ∫ y in (0:ℝ)..x, f y := ⟨_, rfl⟩
  have hΨlip : ∀ x y, |Ψ x - Ψ y| ≤ M * |x - y| := by
    intro x y
    have e : Ψ x - Ψ y = ∫ z in y..x, f z := by
      rw [hΨ]
      exact intervalIntegral.integral_interval_sub_left (hfi 0 x) (hfi 0 y)
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (f := f)
      (C := M) (fun z _ => by rw [Real.norm_eq_abs]; exact hM z)
    rwa [Real.norm_eq_abs] at this
  have hΨ00 : Ψ 0 = 0 := by rw [hΨ]; simp
  have hΨ0 : ∀ y, |Ψ y| ≤ M * |y| := by
    intro y
    have := hΨlip y 0
    rwa [hΨ00, sub_zero, sub_zero] at this
  have hΨc : Continuous Ψ := by
    have : LipschitzWith (Real.toNNReal M) Ψ := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM0]; exact hΨlip x y
    exact this.continuous
  have hd : ∀ᵐ y, HasDerivAt Ψ (f y) y := by
    have hloc : LocallyIntegrable f volume :=
      (memLp_top_of_bound hf.aestronglyMeasurable M
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)).locallyIntegrable le_top
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
    rw [hΨ]; exact hx 0
  have hbound : ∀ k : ℕ, ∀ x y, |Ψ x - Ψ y| ≤ 26 * M * Real.sqrt (1 / ((k : ℝ) + 1)) := by
    intro k x y
    have hε : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hint := st_lin_integrable hε hM0 hΨc.measurable hΨ0
    have hder := hasDerivAt_heatConv_of_lipschitz hε hM0 hΨc.measurable hf hint hΨlip hd
    have hconst : heatConv (1 / ((k : ℝ) + 1)) Ψ x = heatConv (1 / ((k : ℝ) + 1)) Ψ y :=
      is_const_of_deriv_eq_zero (fun z => (hder z).differentiableAt)
        (fun z => by rw [(hder z).deriv, h0 k z]) x y
    have h1 := st_conv_sub_le hε hM0 hint hΨlip x
    have h2 := st_conv_sub_le hε hM0 hint hΨlip y
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hΨconst : ∀ x y, Ψ x = Ψ y := by
    intro x y
    have hlim : Tendsto (fun k : ℕ => 26 * M * Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [Real.sqrt_zero] at this
        exact this
      simpa using h1.const_mul (26 * M)
    have h3 : |Ψ x - Ψ y| ≤ 0 := ge_of_tendsto' hlim fun k => hbound k x y
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)
  filter_upwards [hd] with x hx
  have hfun : Ψ = fun _ => Ψ 0 := funext fun y => hΨconst y 0
  rw [hfun] at hx
  exact ((hasDerivAt_const x (Ψ 0)).unique hx).symm

/-- **The generator of the heat semigroup on `L^∞`.** If `w` is bounded and differentiable with
derivative `p`, and `‖G_h ⋆ w − w‖_∞ ≤ C h` for small `h > 0`, then `p` is `C`-Lipschitz. -/
theorem lipschitz_of_heatConv_incr {M C h₀ : ℝ} (hh₀ : 0 < h₀) {w p : ℝ → ℝ} (hwm : Measurable w)
    (hM : ∀ y, |w y| ≤ M) (hp : ∀ x, HasDerivAt w (p x) x)
    (hinc : ∀ h, 0 < h → h < h₀ → ∀ y, |heatConv h w y - w y| ≤ C * h) (x x' : ℝ) :
    |p x' - p x| ≤ C * |x' - x| := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hinc (h₀ / 2) (by positivity) (by linarith) 0)
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  -- the second derivative of `G_ε ⋆ w` is bounded by `C`
  have hU2 : ∀ ε, 0 < ε → ∀ y, |deriv (deriv (heatConv ε w)) y| ≤ C := by
    intro ε hε y
    have hd := heatConv_heatEquation hε hwm hM y
    have hmin : 0 < min h₀ (ε / 2) := lt_min hh₀ (half_pos hε)
    have hm1 := min_le_left h₀ (ε / 2)
    have hm2 := min_le_right h₀ (ε / 2)
    have hball : Ioo (ε - min h₀ (ε / 2)) (ε + min h₀ (ε / 2)) ∈ 𝓝 ε :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hlip : ∀ᶠ s in 𝓝 ε, ‖(fun s => heatConv s w y) s - (fun s => heatConv s w y) ε‖ ≤
        C * ‖s - ε‖ := by
      filter_upwards [hball] with s hs
      change |heatConv s w y - heatConv ε w y| ≤ C * |s - ε|
      rcases lt_trichotomy s ε with hlt | heq | hgt
      · have hs0 : 0 < s := by linarith [hs.1]
        have h1 := st_conv_add_sub hs0 (show 0 < ε - s by linarith) hwm hM
          (hinc (ε - s) (by linarith) (by linarith [hs.1])) y
        rw [show s + (ε - s) = ε by ring] at h1
        rw [abs_sub_comm, abs_of_neg (by linarith : s - ε < 0)]
        linarith
      · rw [heq]; simp
      · have h1 := st_conv_add_sub hε (show 0 < s - ε by linarith) hwm hM
          (hinc (s - ε) (by linarith) (by linarith [hs.2])) y
        rw [show ε + (s - ε) = s by ring] at h1
        rw [abs_of_pos (by linarith : 0 < s - ε)]
        exact h1
    have := hd.le_of_lip' hC hlip
    rwa [Real.norm_eq_abs] at this
  -- hence the first derivative is `C`-Lipschitz
  have hU1 : ∀ ε, 0 < ε → ∀ y y', |deriv (heatConv ε w) y' - deriv (heatConv ε w) y| ≤
      C * |y' - y| := by
    intro ε hε y y'
    have hdiff : Differentiable ℝ (deriv (heatConv ε w)) := (differentiable_heatConv hε hwm hM).2
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv (heatConv ε w)) (f' := fun z => deriv (deriv (heatConv ε w)) z) (C := C)
      (fun z _ => (hdiff z).hasDerivAt.hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hU2 ε hε z) (mem_univ y) (mem_univ y')
    simpa [Real.norm_eq_abs] using h
  -- increments of `G_ε ⋆ w`
  have hU0 : ∀ ε, 0 < ε → ∀ a, |(heatConv ε w (x' + a) - heatConv ε w x') -
      (heatConv ε w (x + a) - heatConv ε w x)| ≤ C * |a| * |x' - x| := by
    intro ε hε a
    have hdiff : Differentiable ℝ (heatConv ε w) := (differentiable_heatConv hε hwm hM).1
    have hC' : 0 ≤ C * |a| := mul_nonneg hC (abs_nonneg _)
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => heatConv ε w (z + a) - heatConv ε w z)
      (f' := fun z => deriv (heatConv ε w) (z + a) - deriv (heatConv ε w) z) (C := C * |a|)
      (fun z _ => by
        have h1 : HasDerivAt (fun z => heatConv ε w (z + a)) (deriv (heatConv ε w) (z + a)) z :=
          HasDerivAt.comp_add_const z a (hdiff (z + a)).hasDerivAt
        exact (h1.sub (hdiff z).hasDerivAt).hasDerivWithinAt)
      (fun z _ => by
        rw [Real.norm_eq_abs]
        have := hU1 ε hε z (z + a)
        rwa [show z + a - z = a by ring] at this) (mem_univ x) (mem_univ x')
    simpa [Real.norm_eq_abs] using h
  -- let `ε → 0`
  have hw0 : ∀ a, |(w (x' + a) - w x') - (w (x + a) - w x)| ≤ C * |a| * |x' - x| := by
    intro a
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨ε, hε, hεh, hεη⟩ : ∃ ε, 0 < ε ∧ ε < h₀ ∧ 4 * C * ε ≤ η := by
      refine ⟨min (h₀ / 2) (η / (4 * C + 1)), lt_min (by positivity) (by positivity),
        lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
      have h1 : min (h₀ / 2) (η / (4 * C + 1)) ≤ η / (4 * C + 1) := min_le_right _ _
      have h2 : 4 * C * (η / (4 * C + 1)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
    have e1 := hinc ε hε hεh (x' + a)
    have e2 := hinc ε hε hεh x'
    have e3 := hinc ε hε hεh (x + a)
    have e4 := hinc ε hε hεh x
    have e0 := hU0 ε hε a
    rw [abs_le] at e0 e1 e2 e3 e4 ⊢
    constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  -- let `a → 0`
  have hlim : Tendsto (fun a : ℝ => |a⁻¹ • (w (x' + a) - w x') - a⁻¹ • (w (x + a) - w x)|)
      (𝓝[≠] 0) (𝓝 |p x' - p x|) :=
    (((hp x').tendsto_slope_zero).sub ((hp x).tendsto_slope_zero)).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha0 : a ≠ 0 := ha
  have hapos : 0 < |a| := abs_pos.2 ha0
  rw [← smul_sub, smul_eq_mul, abs_mul, abs_inv]
  rw [inv_mul_le_iff₀ hapos]
  have := hw0 a
  linarith [this]

end ReactionDiffusionLib.Cauchy
