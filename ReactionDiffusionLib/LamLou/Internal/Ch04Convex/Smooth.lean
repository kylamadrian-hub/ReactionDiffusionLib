/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# `C²` convex approximations of a convex function (internal, Remark 4.3.2)

For `G : ℝ → ℝ` continuous and `h > 0`, the double interval average
`smoothG h G = M_h (M_h G)`, `M_h F(s) = h⁻¹ ∫_{s − h/2}^{s + h/2} F`, is of class `C²` with
`(smoothG h G)'' (s) = d2 h G s = (G(s + h) − 2 G(s) + G(s − h)) / h²`
(`contDiff_smoothG`, `deriv_deriv_smoothG`); for `G` convex `d2 h G ≥ 0` (`d2_nonneg`);
`smoothG h G → G` pointwise as `h ↓ 0` (`tendsto_smoothG`), with the bound `abs_smoothG_le`; and at
every point `s` where the right derivative `G'_+` is differentiable, `d2 h G s → (G'_+)'(s)`
(`tendsto_d2`; second-order expansion of `G` from the fundamental theorem of calculus for the right
derivative).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Convex

open Set Filter Topology intervalIntegral MeasureTheory

/-- The interval average `M_h F(s) = h⁻¹ ∫_{s − h/2}^{s + h/2} F`. -/
noncomputable def avg (h : ℝ) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  h⁻¹ * ∫ y in (s - h / 2)..(s + h / 2), F y

/-- The double average `M_h (M_h G)`. -/
noncomputable def smoothG (h : ℝ) (G : ℝ → ℝ) : ℝ → ℝ := avg h (avg h G)

/-- The second difference quotient `(G(s + h) − 2 G(s) + G(s − h)) / h²`. -/
noncomputable def d2 (h : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ := (G (s + h) - 2 * G s + G (s - h)) / h ^ 2

variable {F G : ℝ → ℝ} {h : ℝ}

theorem avg_eq (hF : Continuous F) (h s : ℝ) :
    avg h F s = h⁻¹ * ((∫ y in (0 : ℝ)..(s + h / 2), F y) - ∫ y in (0 : ℝ)..(s - h / 2), F y) := by
  rw [avg, integral_interval_sub_left (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

theorem hasDerivAt_avg (hF : Continuous F) (h s : ℝ) :
    HasDerivAt (avg h F) (h⁻¹ * (F (s + h / 2) - F (s - h / 2))) s := by
  have hP : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, F y) (F x) x := fun x =>
    (hF.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h1 := ((hP (s + h / 2)).comp_add_const s (h / 2)).sub
    ((hP (s - h / 2)).comp_sub_const s (h / 2))
  have h2 := h1.const_mul h⁻¹
  have e : avg h F = fun s => h⁻¹ * ((∫ y in (0 : ℝ)..(s + h / 2), F y) -
      ∫ y in (0 : ℝ)..(s - h / 2), F y) := funext fun s => avg_eq hF h s
  rw [e]
  exact h2

theorem continuous_avg (hF : Continuous F) (h : ℝ) : Continuous (avg h F) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_avg hF h s).continuousAt

/-- An average stays within `ε` of `c` if the function does on the averaging interval. -/
theorem abs_avg_sub_le (hF : Continuous F) (hh : 0 < h) {s c ε : ℝ}
    (hb : ∀ y ∈ Icc (s - h / 2) (s + h / 2), |F y - c| ≤ ε) : |avg h F s - c| ≤ ε := by
  have hle : s - h / 2 ≤ s + h / 2 := by linarith
  have e : avg h F s - c = h⁻¹ * ∫ y in (s - h / 2)..(s + h / 2), (F y - c) := by
    rw [avg, intervalIntegral.integral_sub (hF.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,
      smul_eq_mul, show s + h / 2 - (s - h / 2) = h by ring]
    field_simp
  rw [e, abs_mul, abs_inv, abs_of_pos hh]
  have h1 : ‖∫ y in (s - h / 2)..(s + h / 2), (F y - c)‖ ≤ ε * |s + h / 2 - (s - h / 2)| :=
    norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le hle] at hy
      exact hb y ⟨hy.1.le, hy.2⟩
  rw [show s + h / 2 - (s - h / 2) = h by ring, abs_of_pos hh, Real.norm_eq_abs] at h1
  calc h⁻¹ * |∫ y in (s - h / 2)..(s + h / 2), (F y - c)| ≤ h⁻¹ * (ε * h) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hh.le)
    _ = ε := by field_simp

theorem hasDerivAt_D1 (hG : Continuous G) (h s : ℝ) :
    HasDerivAt (fun s => h⁻¹ * (avg h G (s + h / 2) - avg h G (s - h / 2)))
      (h⁻¹ * (h⁻¹ * (G (s + h) - G s) - h⁻¹ * (G s - G (s - h)))) s := by
  have h1 := (hasDerivAt_avg hG h (s + h / 2)).comp_add_const s (h / 2)
  have h2 := (hasDerivAt_avg hG h (s - h / 2)).comp_sub_const s (h / 2)
  have e1 : s + h / 2 + h / 2 = s + h := by ring
  have e2 : s + h / 2 - h / 2 = s := by ring
  have e3 : s - h / 2 + h / 2 = s := by ring
  have e4 : s - h / 2 - h / 2 = s - h := by ring
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  exact (h1.sub h2).const_mul h⁻¹

theorem deriv_smoothG (hG : Continuous G) (h : ℝ) :
    deriv (smoothG h G) = fun s => h⁻¹ * (avg h G (s + h / 2) - avg h G (s - h / 2)) :=
  funext fun s => (hasDerivAt_avg (continuous_avg hG h) h s).deriv

theorem deriv_deriv_smoothG (hG : Continuous G) {h : ℝ} (hh : h ≠ 0) (s : ℝ) :
    deriv (deriv (smoothG h G)) s = d2 h G s := by
  rw [deriv_smoothG hG h, (hasDerivAt_D1 hG h s).deriv, d2]
  field_simp
  ring

theorem contDiff_smoothG (hG : Continuous G) (h : ℝ) : ContDiff ℝ 2 (smoothG h G) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_avg (continuous_avg hG h) h s).differentiableAt, by simp, ?_⟩
  rw [deriv_smoothG hG h]
  refine contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_D1 hG h s).differentiableAt, ?_⟩
  rw [show deriv (fun s => h⁻¹ * (avg h G (s + h / 2) - avg h G (s - h / 2))) =
      fun s => h⁻¹ * (h⁻¹ * (G (s + h) - G s) - h⁻¹ * (G s - G (s - h))) from
    funext fun s => (hasDerivAt_D1 hG h s).deriv]
  fun_prop

theorem continuous_d2 (hG : Continuous G) (h : ℝ) : Continuous (d2 h G) := by
  unfold d2; fun_prop

theorem d2_nonneg (hconv : ConvexOn ℝ univ G) (h s : ℝ) : 0 ≤ d2 h G s := by
  have hm := hconv.2 (mem_univ (s + h)) (mem_univ (s - h)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (s + h) + (1 / 2 : ℝ) • (s - h) = s := by
    simp only [smul_eq_mul]; ring
  rw [e] at hm
  simp only [smul_eq_mul] at hm
  unfold d2
  apply div_nonneg _ (sq_nonneg h)
  linarith

/-- The double average converges pointwise. -/
theorem tendsto_smoothG (hG : Continuous G) (s : ℝ) :
    Tendsto (fun h => smoothG h G s) (𝓝[>] 0) (𝓝 (G s)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuous_iff.1 hG s (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun h hh hdist => ?_⟩
  have hh0 : 0 < h := hh
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
  have hin : ∀ y ∈ Icc (s - h / 2) (s + h / 2), |avg h G y - G s| ≤ ε / 2 := fun y hy =>
    abs_avg_sub_le hG hh0 fun z hz => by
      have hzs : dist z s < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
      exact (hδG z hzs).le
  have := abs_avg_sub_le (continuous_avg hG h) hh0 hin
  rw [Real.dist_eq]
  exact this.trans_lt (by linarith)

/-- A uniform bound for the double average. -/
theorem abs_smoothG_le (hG : Continuous G) (hh : 0 < h) {s B : ℝ}
    (hb : ∀ z ∈ Icc (s - h) (s + h), |G z| ≤ B) : |smoothG h G s| ≤ B := by
  have hin : ∀ y ∈ Icc (s - h / 2) (s + h / 2), |avg h G y - 0| ≤ B := fun y hy =>
    abs_avg_sub_le hG hh fun z hz => by
      rw [sub_zero]
      exact hb z ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
  have := abs_avg_sub_le (continuous_avg hG h) hh hin
  rwa [sub_zero] at this

/-- **Second difference quotients converge to `(G'_+)'`** where `G'_+` is differentiable. -/
theorem tendsto_d2 (hconv : ConvexOn ℝ univ G) (hG : Continuous G) {s d : ℝ}
    (hd : HasDerivAt (fun r => derivWithin G (Ioi r) r) d s) :
    Tendsto (fun h => d2 h G s) (𝓝[>] 0) (𝓝 d) := by
  set f : ℝ → ℝ := fun r => derivWithin G (Ioi r) r with hf
  have hmono : Monotone f := by
    have := hconv.monotoneOn_rightDeriv
    rw [interior_univ] at this
    exact fun x y hxy => this (mem_univ x) (mem_univ y) hxy
  have hftc : ∀ a b, a ≤ b → ∫ r in a..b, f r = G b - G a := fun a b hab =>
    integral_eq_sub_of_hasDeriv_right_of_le hab hG.continuousOn
      (fun x _ => hconv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
      (hmono.intervalIntegrable)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlo := hd.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  have hev := hlo (show 0 < ε / 4 by positivity)
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, by positivity, fun h hh hdist => ?_⟩
  have hh0 : 0 < h := hh
  have hmono' : Monotone fun r => f (r - h) := fun x y hxy => hmono (sub_le_sub_right hxy h)
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0] at hdist
  -- `G(s + h) − 2G(s) + G(s − h) = ∫_s^{s+h} (f r − f (r − h)) dr`
  have hnum : G (s + h) - 2 * G s + G (s - h) = ∫ r in s..(s + h), (f r - f (r - h)) := by
    rw [intervalIntegral.integral_sub hmono.intervalIntegrable hmono'.intervalIntegrable,
      integral_comp_sub_right f h, hftc s (s + h) (by linarith),
      show s + h - h = s by ring, hftc (s - h) s (by linarith)]
    ring
  -- the integrand is `d h + O(ε h)`
  have hpt : ∀ r ∈ uIoc s (s + h), ‖f r - f (r - h) - d * h‖ ≤ ε / 2 * h := by
    intro r hr
    rw [uIoc_of_le (by linarith)] at hr
    have h1 := hδf (show dist r s < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have h2 := hδf (show dist (r - h) s < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    simp only [Real.norm_eq_abs, smul_eq_mul] at h1 h2
    have hr1 : |r - s| ≤ h := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
    have hr2 : |r - h - s| ≤ h := by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
    rw [Real.norm_eq_abs]
    have e : f r - f (r - h) - d * h =
        (f r - f s - (r - s) * d) - (f (r - h) - f s - (r - h - s) * d) := by ring
    rw [e]
    calc |(f r - f s - (r - s) * d) - (f (r - h) - f s - (r - h - s) * d)|
        ≤ |f r - f s - (r - s) * d| + |f (r - h) - f s - (r - h - s) * d| := abs_sub _ _
      _ ≤ ε / 4 * |r - s| + ε / 4 * |r - h - s| := add_le_add h1 h2
      _ ≤ ε / 4 * h + ε / 4 * h := by gcongr
      _ = ε / 2 * h := by ring
  have hint := norm_integral_le_of_norm_le_const hpt
  rw [show s + h - s = h by ring, abs_of_pos hh0] at hint
  have hsplit : (∫ r in s..(s + h), (f r - f (r - h) - d * h)) =
      (∫ r in s..(s + h), (f r - f (r - h))) - d * h * h := by
    rw [intervalIntegral.integral_sub (hmono.intervalIntegrable.sub hmono'.intervalIntegrable)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      show s + h - s = h by ring]
    ring
  rw [hsplit, ← hnum, Real.norm_eq_abs] at hint
  rw [Real.dist_eq, d2]
  have hh2 : 0 < h ^ 2 := by positivity
  have e : (G (s + h) - 2 * G s + G (s - h)) / h ^ 2 - d =
      (G (s + h) - 2 * G s + G (s - h) - d * h * h) / h ^ 2 := by field_simp
  rw [e, abs_div, abs_of_pos hh2, div_lt_iff₀ hh2]
  calc |G (s + h) - 2 * G s + G (s - h) - d * h * h| ≤ ε / 2 * h * h := hint
    _ < ε * h ^ 2 := by nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch04Convex

end
