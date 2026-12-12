/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.DuhamelComPrinFromZero
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Heat kernel gradient, heat convolutions and drifting heat potentials

* `eqK`: the space derivative of the heat kernel, with bounds, continuity, measurability and
  `L¹` estimates (`abs_heatKernelDeriv_le`, `heatKernelDeriv_L1`, `eq_K_measurable`, ...);
* `hasDerivAt_heatConv_drift`, `eq_conv_abs_le`, `abs_conv_heatKernelDeriv_le`: convolution with the
  heat kernel;
* `hasDerivAt_heatPotential_drift`: derivative of a heat potential in a drifting frame;
* `eq_inv_sqrt_integral`, `abs_integral_le_of_inv_sqrt`: the integrable singularity `1/√(θ − ϑ)`.
-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory

/-- The space derivative of the heat kernel, `∂_u G(s, u) = −u/(2s) G(s, u)`. -/
@[expose] noncomputable def eqK (s u : ℝ) : ℝ := -(u / (2 * s)) * heatKernel s u

lemma eq_hk_hasDerivAt (s u : ℝ) : HasDerivAt (heatKernel s) (eqK s u) u := by
  rcases le_or_gt s 0 with hs | hs
  · have h0 : heatKernel s = fun _ => 0 := funext fun w => heatKernel_of_nonpos hs w
    rw [h0, eqK, heatKernel_of_nonpos hs, mul_zero]
    exact hasDerivAt_const _ _
  have h1 : HasDerivAt (fun w : ℝ => -(w ^ 2) / (4 * s)) (-(2 * u) / (4 * s)) u := by
    have := ((hasDerivAt_pow 2 u).neg).div_const (4 * s)
    simpa using this
  have h2 := (h1.exp).div_const (Real.sqrt (4 * Real.pi * s))
  unfold eqK heatKernel
  convert h2 using 1
  field_simp
  ring

/-- `|u| e^{−u²/(8s)} ≤ 2√s`. -/
private lemma eq_abs_mul_exp_le {s : ℝ} (hs : 0 < s) (u : ℝ) :
    |u| * Real.exp (-(u ^ 2) / (8 * s)) ≤ 2 * Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  set w := |u| / (2 * Real.sqrt s) with hw
  have hw0 : 0 ≤ w := by positivity
  have hu : |u| = 2 * Real.sqrt s * w := by rw [hw]; field_simp
  have hu2 : u ^ 2 / (8 * s) = w ^ 2 / 2 := by
    rw [← sq_abs, hu, mul_pow, mul_pow, Real.sq_sqrt hs.le]; field_simp; ring
  have hexp : w ≤ Real.exp (w ^ 2 / 2) := by
    have := Real.add_one_le_exp (w ^ 2 / 2)
    nlinarith [sq_nonneg (w - 1)]
  rw [hu, neg_div, hu2, Real.exp_neg]
  have he := Real.exp_pos (w ^ 2 / 2)
  rw [mul_assoc, mul_le_iff_le_one_right (by positivity), mul_inv_le_iff₀ he, one_mul]
  exact hexp

/-- `√(4π(2s)) ≤ 2√(4πs)`. -/
private lemma eq_sqrt_two_le (s : ℝ) :
    Real.sqrt (4 * Real.pi * (2 * s)) ≤ 2 * Real.sqrt (4 * Real.pi * s) := by
  rw [show 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) by ring, Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 ≤ 2 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

/-- `|∂G(s, u)| ≤ (2/√s) G(2s, u)`. -/
lemma abs_heatKernelDeriv_le {s : ℝ} (hs : 0 < s) (u : ℝ) :
    |eqK s u| ≤ 2 / Real.sqrt s * heatKernel (2 * s) u := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h4 : 0 < Real.sqrt (4 * Real.pi * s) := Real.sqrt_pos.2 (by positivity)
  have h8 : 0 < Real.sqrt (4 * Real.pi * (2 * s)) := Real.sqrt_pos.2 (by positivity)
  have h84 := eq_sqrt_two_le s
  have hkey := eq_abs_mul_exp_le hs u
  have hsplit : Real.exp (-(u ^ 2) / (4 * s)) =
      Real.exp (-(u ^ 2) / (8 * s)) * Real.exp (-(u ^ 2) / (8 * s)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hs2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  unfold eqK heatKernel
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * s),
    abs_of_pos (div_pos (Real.exp_pos _) h4), hsplit,
    show -u ^ 2 / (4 * (2 * s)) = -(u ^ 2) / (8 * s) by ring]
  set E := Real.exp (-(u ^ 2) / (8 * s)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set A := Real.sqrt (4 * Real.pi * s)
  set B := Real.sqrt (4 * Real.pi * (2 * s))
  calc |u| / (2 * s) * (E * E / A) = (|u| * E) * (E / (2 * s * A)) := by
        field_simp
    _ ≤ (2 * Real.sqrt s) * (E / (2 * s * A)) := by gcongr
    _ = E / (Real.sqrt s * A) := by
        rw [show (2:ℝ) * s = 2 * (Real.sqrt s * Real.sqrt s) by rw [hs2]]; field_simp
    _ ≤ 2 / Real.sqrt s * (E / B) := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 / Real.sqrt s * (E / B) * (Real.sqrt s * A) = E * (2 * A / B) := by
          field_simp
        rw [this]
        exact le_mul_of_one_le_right hE0.le ((one_le_div h8).2 h84)

/-- Gaussian domination under a bounded shift: `G(s, u + v) ≤ 2 e^{1/(4s)} G(2s, u)`,
`|v| ≤ 1`. -/
lemma heatKernel_add_le {s : ℝ} (hs : 0 < s) (u v : ℝ) (hv : |v| ≤ 1) :
    heatKernel s (u + v) ≤ 2 * Real.exp (1 / (4 * s)) * heatKernel (2 * s) u := by
  have h4 : 0 < Real.sqrt (4 * Real.pi * s) := Real.sqrt_pos.2 (by positivity)
  have h8 : 0 < Real.sqrt (4 * Real.pi * (2 * s)) := Real.sqrt_pos.2 (by positivity)
  have h84 := eq_sqrt_two_le s
  have hv2 : v ^ 2 ≤ 1 := by
    have := sq_abs v; nlinarith [abs_nonneg v]
  have hexp : Real.exp (-(u + v) ^ 2 / (4 * s)) ≤
      Real.exp (1 / (4 * s)) * Real.exp (-u ^ 2 / (4 * (2 * s))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [show 1 / (4 * s) + -u ^ 2 / (4 * (2 * s)) = (2 - u ^ 2) / (8 * s) by field_simp; ring,
      show -(u + v) ^ 2 / (4 * s) = (-2 * (u + v) ^ 2) / (8 * s) by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (u + 2 * v)]
  unfold heatKernel
  rw [div_le_iff₀ h4]
  calc Real.exp (-(u + v) ^ 2 / (4 * s))
      ≤ Real.exp (1 / (4 * s)) * Real.exp (-u ^ 2 / (4 * (2 * s))) := hexp
    _ = 2 * Real.exp (1 / (4 * s)) * (Real.exp (-u ^ 2 / (4 * (2 * s))) /
          Real.sqrt (4 * Real.pi * (2 * s))) * (Real.sqrt (4 * Real.pi * (2 * s)) / 2) := by
        field_simp
    _ ≤ 2 * Real.exp (1 / (4 * s)) * (Real.exp (-u ^ 2 / (4 * (2 * s))) /
          Real.sqrt (4 * Real.pi * (2 * s))) * Real.sqrt (4 * Real.pi * s) := by
        gcongr; linarith

/-- `x ↦ G(s, y − x − c)` is integrable with integral `1`. -/
lemma integrable_heatKernel_sub_sub {s : ℝ} (hs : 0 < s) (y c : ℝ) :
    Integrable (fun x => heatKernel s (y - x - c)) := by
  have := Heat.integrable_heatKernel_sub hs (y - c)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only; ring_nf

lemma integral_heatKernel_sub_sub {s : ℝ} (hs : 0 < s) (y c : ℝ) :
    ∫ x, heatKernel s (y - x - c) = 1 := by
  rw [← Heat.integral_heatKernel_sub hs (y - c)]
  congr 1; funext x; ring_nf

/-- **Derivative of a heat convolution** of a bounded measurable function. -/
theorem hasDerivAt_heatConv_drift {s c M : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : ∀ x, |f x| ≤ M) (y₀ : ℝ) :
    HasDerivAt (fun y => ∫ x, heatKernel s (y - x - c) * f x)
      (∫ x, eqK s (y₀ - x - c) * f x) y₀ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  set B : ℝ → ℝ := fun x => M * (2 / Real.sqrt s * (2 * Real.exp (1 / (4 * (2 * s))) *
    heatKernel (2 * (2 * s)) (y₀ - x - c))) with hB
  have hBi : Integrable B :=
    ((integrable_heatKernel_sub_sub (by positivity) y₀ c).const_mul _).const_mul _ |>.const_mul _
  have hmeasK : ∀ y, AEStronglyMeasurable (fun x => heatKernel s (y - x - c) * f x) volume :=
    fun y => ((by unfold heatKernel; fun_prop : Continuous fun x =>
      heatKernel s (y - x - c)).aestronglyMeasurable).mul hf
  have hint : Integrable (fun x => heatKernel s (y₀ - x - c) * f x) := by
    refine ((integrable_heatKernel_sub_sub hs y₀ c).mul_const M).mono' (hmeasK y₀)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM x) (Heat.heatKernel_nonneg _ _)
  have hK'meas : AEStronglyMeasurable (fun x => eqK s (y₀ - x - c) * f x) volume :=
    ((by unfold eqK heatKernel; fun_prop : Continuous fun x =>
      eqK s (y₀ - x - c)).aestronglyMeasurable).mul hf
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun y x => heatKernel s (y - x - c) * f x)
    (F' := fun y x => eqK s (y - x - c) * f x) (x₀ := y₀) (bound := B)
    (Metric.ball_mem_nhds y₀ one_pos) (Eventually.of_forall hmeasK) hint hK'meas ?_ hBi ?_
  · exact h.2
  · refine Eventually.of_forall fun x y hy => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hy
    simp only [Real.norm_eq_abs, hB, abs_mul]
    rw [mul_comm]
    refine mul_le_mul (hM x) ?_ (abs_nonneg _) hM0
    refine (abs_heatKernelDeriv_le hs _).trans ?_
    gcongr
    have := heatKernel_add_le (show 0 < 2 * s by positivity) (y₀ - x - c) (y - y₀) hy.le
    rw [show y₀ - x - c + (y - y₀) = y - x - c by ring] at this
    exact this
  · refine Eventually.of_forall fun x y _ => ?_
    have := (eq_hk_hasDerivAt s (y - x - c)).comp y
      (((hasDerivAt_id y).sub_const x).sub_const c)
    simpa using this.mul_const (f x)


private lemma eq_ii_sub {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  hf.mono_set (by
    rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Icc_subset_Icc hac hdb)

/-- `∫_m^θ dϑ/√(θ − ϑ) = 2√(θ − m)` (and the integrand is integrable). -/
private lemma eq_inv_sqrt_integral {θ m : ℝ} (hm : m ≤ θ) :
    IntervalIntegrable (fun ϑ => 1 / Real.sqrt (θ - ϑ)) volume m θ ∧
    ∫ ϑ in m..θ, 1 / Real.sqrt (θ - ϑ) = 2 * Real.sqrt (θ - m) := by
  set g : ℝ → ℝ := fun ϑ => -2 * Real.sqrt (θ - ϑ) with hg
  have hgc : ContinuousOn g (Icc m θ) := by
    apply Continuous.continuousOn; rw [hg]; fun_prop
  have hgd : ∀ x ∈ Ioo m θ, HasDerivAt g (1 / Real.sqrt (θ - x)) x := by
    intro x hx
    have hx0 : θ - x ≠ 0 := by linarith [hx.2]
    have h1 := (Real.hasDerivAt_sqrt hx0).comp x ((hasDerivAt_id x).const_sub θ)
    have h3 : HasDerivAt g (-2 * (1 / (2 * Real.sqrt (θ - x)) * -1)) x := h1.const_mul (-2)
    have hs : 0 < Real.sqrt (θ - x) := Real.sqrt_pos.2 (by linarith [hx.2])
    convert h3 using 1
    field_simp
  have hint : IntervalIntegrable (fun ϑ => 1 / Real.sqrt (θ - ϑ)) volume m θ := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := g) ?_ ?_ ?_
    · rw [uIcc_of_le hm]; exact hgc
    · intro x hx
      rw [min_eq_left hm, max_eq_right hm] at hx
      exact hgd x hx
    · intro x _; positivity
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm hgc hgd hint]
  simp [hg]

/-- If `|f(ϑ)| ≤ C/√(θ − ϑ)` on `[m, θ)`, then `|∫_m^θ f| ≤ 2C√(θ − m)`. -/
lemma abs_integral_le_of_inv_sqrt {f : ℝ → ℝ} {θ m C : ℝ} (hm : m ≤ θ)
    (hf : ∀ ϑ, m ≤ ϑ → ϑ < θ → |f ϑ| ≤ C / Real.sqrt (θ - ϑ)) :
    |∫ ϑ in m..θ, f ϑ| ≤ 2 * C * Real.sqrt (θ - m) := by
  obtain ⟨hi, hv⟩ := eq_inv_sqrt_integral hm
  have heq : (fun ϑ => C / Real.sqrt (θ - ϑ)) = fun ϑ => C * (1 / Real.sqrt (θ - ϑ)) := by
    funext ϑ; ring
  have hi' : IntervalIntegrable (fun ϑ => C / Real.sqrt (θ - ϑ)) volume m θ := by
    rw [heq]; exact hi.const_mul C
  have := intervalIntegral.norm_integral_le_of_norm_le hm (f := f)
    (g := fun ϑ => C / Real.sqrt (θ - ϑ)) ?_ hi'
  · rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [heq, intervalIntegral.integral_const_mul, hv]
    ring
  · filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) θ] with ϑ hne hϑ
    rw [Real.norm_eq_abs]
    exact hf ϑ hϑ.1.le (lt_of_le_of_ne hϑ.2 hne)

/-! ## Kernel properties -/

private lemma eq_K_continuous {s : ℝ} : Continuous (eqK s) := by
  unfold eqK heatKernel; fun_prop

private lemma eq_hk_jcont : ContinuousOn (fun p : ℝ × ℝ => heatKernel p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  unfold heatKernel
  have h1 : ContinuousAt (fun q : ℝ × ℝ => -q.2 ^ 2 / (4 * q.1)) p :=
    by fun_prop (disch := exact (mul_pos (by norm_num) hp1).ne')
  exact (Real.continuous_exp.continuousAt.comp h1).div
    (Real.continuous_sqrt.comp (by fun_prop)).continuousAt
    (Real.sqrt_pos.2 (by positivity)).ne'

private lemma eq_K_jcont : ContinuousOn (fun p : ℝ × ℝ => eqK p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  unfold eqK
  have h1 : ContinuousAt (fun q : ℝ × ℝ => q.2 / (2 * q.1)) p :=
    by fun_prop (disch := exact (mul_pos (by norm_num) hp1).ne')
  exact h1.neg.mul ((eq_hk_jcont p hp).continuousAt
    (prod_mem_nhds (Ioi_mem_nhds hp1) univ_mem))

/-- `G(s, w) w² ≤ 4√s`. -/
private lemma eq_hk_mul_sq_le {s : ℝ} (hs : 0 < s) (w : ℝ) :
    heatKernel s w * w ^ 2 ≤ 4 * Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h4 : Real.sqrt s ≤ Real.sqrt (4 * Real.pi * s) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  set x := w ^ 2 / (4 * s) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp x]
  have hw2 : w ^ 2 = 4 * s * x := by rw [hx]; field_simp
  unfold heatKernel
  rw [show -w ^ 2 / (4 * s) = -x by rw [hx]; ring, div_mul_eq_mul_div, hw2,
    div_le_iff₀ (by positivity)]
  have hs2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  calc Real.exp (-x) * (4 * s * x) = 4 * s * (x * Real.exp (-x)) := by ring
    _ ≤ 4 * s * 1 := by gcongr
    _ = 4 * Real.sqrt s * Real.sqrt s := by rw [mul_one, mul_assoc 4 (Real.sqrt s), hs2]
    _ ≤ 4 * Real.sqrt s * Real.sqrt (4 * Real.pi * s) := by gcongr

private lemma eq_hk_le_inv_sqrt {s : ℝ} (hs : 0 < s) (w : ℝ) :
    heatKernel s w ≤ 1 / Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h4 : Real.sqrt s ≤ Real.sqrt (4 * Real.pi * s) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  unfold heatKernel
  have he : Real.exp (-w ^ 2 / (4 * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ w ^ 2 / (4 * s) := by positivity
    rw [neg_div]; linarith
  calc Real.exp (-w ^ 2 / (4 * s)) / Real.sqrt (4 * Real.pi * s)
      ≤ 1 / Real.sqrt (4 * Real.pi * s) := by gcongr
    _ ≤ 1 / Real.sqrt s := by gcongr

/-- `|∂G(s, w)| w² ≤ 16`. -/
private lemma eq_K_mul_sq_le {s : ℝ} (hs : 0 < s) (w : ℝ) : |eqK s w| * w ^ 2 ≤ 16 := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h1 := abs_heatKernelDeriv_le hs w
  have h2 := eq_hk_mul_sq_le (show 0 < 2 * s by positivity) w
  have h3 : Real.sqrt (2 * s) ≤ 2 * Real.sqrt s := by
    rw [Real.sqrt_mul (by norm_num)]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
    exact mul_le_mul_of_nonneg_right this hss.le
  calc |eqK s w| * w ^ 2 ≤ 2 / Real.sqrt s * heatKernel (2 * s) w * w ^ 2 := by gcongr
    _ = 2 / Real.sqrt s * (heatKernel (2 * s) w * w ^ 2) := by ring
    _ ≤ 2 / Real.sqrt s * (4 * (2 * Real.sqrt s)) := by
        exact mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) (by positivity)
    _ = 16 := by field_simp; ring

private lemma eq_K_le_inv {s : ℝ} (hs : 0 < s) (w : ℝ) : |eqK s w| ≤ 2 / s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have h1 := abs_heatKernelDeriv_le hs w
  have h2 := eq_hk_le_inv_sqrt (show 0 < 2 * s by positivity) w
  have h3 : Real.sqrt s ≤ Real.sqrt (2 * s) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  calc |eqK s w| ≤ 2 / Real.sqrt s * heatKernel (2 * s) w := h1
    _ ≤ 2 / Real.sqrt s * (1 / Real.sqrt (2 * s)) := by gcongr
    _ ≤ 2 / Real.sqrt s * (1 / Real.sqrt s) := by gcongr
    _ = 2 / s := by rw [div_mul_div_comm, mul_one, hs2]

/-- Integrability and `L¹` bound of `ξ ↦ ∂G(s, w − ξ)`. -/
lemma heatKernelDeriv_L1 {s : ℝ} (hs : 0 < s) (w : ℝ) :
    Integrable (fun ξ => eqK s (w - ξ)) ∧ ∫ ξ, |eqK s (w - ξ)| ≤ 2 / Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hGi : Integrable (fun ξ => 2 / Real.sqrt s * heatKernel (2 * s) (w - ξ - 0)) :=
    (integrable_heatKernel_sub_sub (by positivity) w 0).const_mul _
  have hm : AEStronglyMeasurable (fun ξ => eqK s (w - ξ)) volume :=
    (eq_K_continuous.comp (by fun_prop : Continuous fun ξ : ℝ => w - ξ)).aestronglyMeasurable
  have hb : ∀ ξ, ‖eqK s (w - ξ)‖ ≤ 2 / Real.sqrt s * heatKernel (2 * s) (w - ξ - 0) := by
    intro ξ; rw [Real.norm_eq_abs, sub_zero]; exact abs_heatKernelDeriv_le hs _
  have hi : Integrable (fun ξ => eqK s (w - ξ)) := hGi.mono' hm (Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  calc ∫ ξ, |eqK s (w - ξ)| ≤ ∫ ξ, 2 / Real.sqrt s * heatKernel (2 * s) (w - ξ - 0) :=
        integral_mono hi.abs hGi (fun ξ => by rw [← Real.norm_eq_abs]; exact hb ξ)
    _ = 2 / Real.sqrt s := by
        rw [integral_const_mul, integral_heatKernel_sub_sub (by positivity), mul_one]

private lemma eq_hk_L1 {s Θ : ℝ} (hs : 0 < s) (hsΘ : s ≤ Θ) (w : ℝ) :
    Integrable (fun ξ => heatKernel s (w - ξ)) ∧
      ∫ ξ, |heatKernel s (w - ξ)| ≤ Real.sqrt Θ / Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hi : Integrable (fun ξ => heatKernel s (w - ξ)) := by
    simpa using integrable_heatKernel_sub_sub hs w 0
  refine ⟨hi, ?_⟩
  have : ∫ ξ, |heatKernel s (w - ξ)| = 1 := by
    rw [← integral_heatKernel_sub_sub hs w 0]
    congr 1; funext ξ; rw [abs_of_nonneg (Heat.heatKernel_nonneg _ _), sub_zero]
  rw [this, le_div_iff₀ hss, one_mul]
  exact Real.sqrt_le_sqrt hsΘ

private lemma eq_K_measurable : Measurable (fun p : ℝ × ℝ => eqK p.1 p.2) := by
  unfold eqK
  exact ((measurable_snd.div (measurable_const.mul measurable_fst)).neg).mul
      Heat.measurable_heatKernel

/-- `|∫ G(s, y − x − c) f(x) dx| ≤ M` for `|f| ≤ M`. -/
private lemma eq_conv_abs_le {s c M y : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hM : ∀ x, |f x| ≤ M) :
    |∫ x, heatKernel s (y - x - c) * f x| ≤ M := by
  have := norm_integral_le_of_norm_le ((integrable_heatKernel_sub_sub hs y c).mul_const M)
    (f := fun x => heatKernel s (y - x - c) * f x) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Heat.heatKernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hM x) (Heat.heatKernel_nonneg _ _))
  rwa [Real.norm_eq_abs, integral_mul_const, integral_heatKernel_sub_sub hs, one_mul] at this

/-- `|∫ ∂G(s, y − x − c) f(x) dx| ≤ 2M/√s` for `|f| ≤ M`. -/
lemma abs_conv_heatKernelDeriv_le {s c M y : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hM : ∀ x, |f x| ≤ M) :
    |∫ x, eqK s (y - x - c) * f x| ≤ 2 * M / Real.sqrt s := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have := norm_integral_le_of_norm_le
    (((integrable_heatKernel_sub_sub
        (by positivity : 0 < 2 * s) y c).const_mul (2 / Real.sqrt s)).mul_const M)
    (f := fun x => eqK s (y - x - c) * f x) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_heatKernelDeriv_le hs _) (hM x) (abs_nonneg _) (by
        have := Heat.heatKernel_nonneg (2 * s) (y - x - c); positivity))
  rw [Real.norm_eq_abs, integral_mul_const, integral_const_mul,
      integral_heatKernel_sub_sub (by positivity),
    mul_one] at this
  rw [show 2 * M / Real.sqrt s = 2 / Real.sqrt s * M by ring]
  exact this

/-- **Derivative of a heat potential in a drifting frame**:
`y ↦ ∫₀ᵀ e^{a(τ)} ∫ G(T − τ, y − x − c(τ)) f(τ, x) dx dτ` is differentiable, with the
derivative obtained by differentiating the kernel. The integrands are interval integrable. -/
theorem hasDerivAt_heatPotential_drift {T M MA : ℝ} (hT : 0 < T) {a c : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T))
    (haM : ∀ τ ∈ Icc 0 T, a τ ≤ MA)
    (hfm : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod volume))
    (hfm' : ∀ τ ∈ Ioc 0 T, AEStronglyMeasurable (f τ) volume)
    (hfM : ∀ τ ∈ Ioc 0 T, ∀ x, |f τ x| ≤ M) (y₀ : ℝ) :
    (∀ y, IntervalIntegrable (fun τ => Real.exp (a τ) *
      ∫ x, heatKernel (T - τ) (y - x - c τ) * f τ x) volume 0 T) ∧
    (∀ y, IntervalIntegrable (fun τ => Real.exp (a τ) *
      ∫ x, eqK (T - τ) (y - x - c τ) * f τ x) volume 0 T) ∧
    HasDerivAt (fun y => ∫ τ in (0:ℝ)..T, Real.exp (a τ) *
        ∫ x, heatKernel (T - τ) (y - x - c τ) * f τ x)
      (∫ τ in (0:ℝ)..T, Real.exp (a τ) * ∫ x, eqK (T - τ) (y₀ - x - c τ) * f τ x) y₀ := by
  set μ := volume.restrict (Ioc (0:ℝ) T) with hμ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM T ⟨hT, le_rfl⟩ 0)
  have hcm : AEMeasurable c μ := (hc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have ham : AEStronglyMeasurable (fun τ => Real.exp (a τ)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((ha.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hmap : ∀ y, AEMeasurable (fun p : ℝ × ℝ => (T - p.1, y - p.2 - c p.1))
      (μ.prod volume) := fun y =>
    (measurable_const.sub measurable_fst).aemeasurable.prodMk
      ((measurable_const.sub measurable_snd).aemeasurable.sub hcm.comp_fst)
  have hGm : ∀ y, AEStronglyMeasurable (fun τ => Real.exp (a τ) *
      ∫ x, heatKernel (T - τ) (y - x - c τ) * f τ x) μ := by
    intro y
    refine ham.mul ?_
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => heatKernel (T - p.1) (y - p.2 - c p.1) *
        f p.1 p.2) (μ.prod volume) :=
      (Heat.measurable_heatKernel.comp_aemeasurable (hmap y)).aestronglyMeasurable.mul hfm
    exact h1.integral_prod_right'
  have hKm : ∀ y, AEStronglyMeasurable (fun τ => Real.exp (a τ) *
      ∫ x, eqK (T - τ) (y - x - c τ) * f τ x) μ := by
    intro y
    refine ham.mul ?_
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => eqK (T - p.1) (y - p.2 - c p.1) *
        f p.1 p.2) (μ.prod volume) :=
      (eq_K_measurable.comp_aemeasurable (hmap y)).aestronglyMeasurable.mul hfm
    exact h1.integral_prod_right'
  have hexp : ∀ τ ∈ Ioc 0 T, Real.exp (a τ) ≤ Real.exp MA := fun τ hτ =>
    Real.exp_le_exp.2 (haM τ (Ioc_subset_Icc_self hτ))
  obtain ⟨hii, -⟩ := eq_inv_sqrt_integral hT.le (θ := T) (m := 0)
  set bound : ℝ → ℝ := fun τ => Real.exp MA * (2 * M) * (1 / Real.sqrt (T - τ)) with hbound
  have hbi : IntervalIntegrable bound volume 0 T := hii.const_mul _
  have hKb' : ∀ τ ∈ Ioc 0 T, τ ≠ T → ∀ y,
      ‖Real.exp (a τ) * ∫ x, eqK (T - τ) (y - x - c τ) * f τ x‖ ≤ bound τ := by
    intro τ hτ hne y
    have hs : 0 < T - τ := by
      have := lt_of_le_of_ne hτ.2 hne; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hbound]
    simp only
    rw [mul_assoc, mul_one_div]
    exact mul_le_mul (hexp τ hτ) (abs_conv_heatKernelDeriv_le hs (hfM τ hτ)) (abs_nonneg _)
      (Real.exp_pos _).le
  have hKb : ∀ y, ∀ᵐ τ ∂volume, τ ∈ Ioc 0 T →
      ‖Real.exp (a τ) * ∫ x, eqK (T - τ) (y - x - c τ) * f τ x‖ ≤ bound τ := by
    intro y
    filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) T] with τ hne hτ
    exact hKb' τ hτ hne y
  have hint1 : ∀ y, IntervalIntegrable (fun τ => Real.exp (a τ) *
      ∫ x, heatKernel (T - τ) (y - x - c τ) * f τ x) volume 0 T := by
    intro y
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine Integrable.mono' (integrable_const (Real.exp MA * M)) (hGm y) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) T] with τ hne hτ
    have hs : 0 < T - τ := by
      have := lt_of_le_of_ne hτ.2 hne; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hexp τ hτ) (eq_conv_abs_le hs (hfM τ hτ)) (abs_nonneg _)
      (Real.exp_pos _).le
  have hint2 : ∀ y, IntervalIntegrable (fun τ => Real.exp (a τ) *
      ∫ x, eqK (T - τ) (y - x - c τ) * f τ x) volume 0 T := by
    intro y
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hbi)
      (hKm y) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact hKb y
  refine ⟨hint1, hint2, ?_⟩
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := T) (x₀ := y₀) (s := Metric.ball y₀ 1)
    (F := fun y τ => Real.exp (a τ) * ∫ x, heatKernel (T - τ) (y - x - c τ) * f τ x)
    (F' := fun y τ => Real.exp (a τ) * ∫ x, eqK (T - τ) (y - x - c τ) * f τ x)
    (bound := bound) (Metric.ball_mem_nhds y₀ one_pos) ?_ (hint1 y₀) ?_ ?_ hbi ?_
  · exact h.2
  · refine Eventually.of_forall fun y => ?_
    rw [uIoc_of_le hT.le]; exact hGm y
  · rw [uIoc_of_le hT.le]; exact hKm y₀
  · rw [uIoc_of_le hT.le]
    filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) T] with τ hne hτ y _
    exact hKb' τ hτ hne y
  · rw [uIoc_of_le hT.le]
    filter_upwards [(MeasureTheory.Measure.ae_ne MeasureTheory.volume) T] with τ hne hτ y _
    have hs : 0 < T - τ := by
      have := lt_of_le_of_ne hτ.2 hne; linarith
    exact (hasDerivAt_heatConv_drift hs (hfm' τ hτ) (hfM τ hτ) y).const_mul _

end ReactionDiffusionLib.Cauchy
