/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineUpper
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Nonnegative traveling waves of the Lotka–Volterra competition system

A traveling wave `(U, V)` connecting `(u⋆, v⋆)` to `(0, 1)` with `U, V ≥ 0` satisfies
`0 < U ≤ 1` and `V < 1`, and its speed is at least `2√(1 − a)`. It is an upper pair
(`IsLVUpperPair`) for its own speed, and, if `U' ≤ 0 ≤ V'`, for every larger speed.

## Main statements

* `lvWave_pos_and_le_one`, `lvWave_lt_one`
* `lvWave_two_mul_sqrt_le`
* `lvWave_isLVUpperPair`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- At a global maximum of a twice differentiable function the first derivative vanishes and the
second derivative is nonpositive. -/
private theorem deriv_deriv_nonpos_of_forall_le {f : ℝ → ℝ} (hf1 : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (deriv f)) {z : ℝ} (hz : ∀ y, f y ≤ f z) :
    deriv f z = 0 ∧ deriv (deriv f) z ≤ 0 := by
  have hmax : IsLocalMax f z := Eventually.of_forall hz
  refine ⟨hmax.deriv_eq_zero, ?_⟩
  have h := nonneg_of_isLocalMin_of_hasDerivWithinAt_Ici (ψ := fun x => -f x)
    (ψ1 := fun x => -deriv f x) (ψ2 := -deriv (deriv f) z)
    (Eventually.of_forall fun y => neg_le_neg (hz y))
    (Eventually.of_forall fun y => (hf1 y).hasDerivAt.neg)
    (hf2 z).hasDerivAt.neg.hasDerivWithinAt
  linarith

/-- A continuous function which is, near `±∞`, at most its value at some point has a global
maximum. -/
private theorem exists_forall_le_of_eventually {f : ℝ → ℝ} (hf : Continuous f) {x₁ : ℝ}
    (hbot : ∀ᶠ x in atBot, f x ≤ f x₁) (htop : ∀ᶠ x in atTop, f x ≤ f x₁) :
    ∃ z, ∀ y, f y ≤ f z :=
  hf.exists_forall_ge' x₁ (by
    rw [cocompact_eq_atBot_atTop]
    exact eventually_sup.2 ⟨hbot, htop⟩)

variable {d r a b c c₀ : ℝ} {U V : ℝ → ℝ}

/-- A nonnegative wave has `0 < U ≤ 1`. -/
theorem lvWave_pos_and_le_one (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (h : IsLVTravelingWave d r a b c U V) (hnn : ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    ∀ x, 0 < U x ∧ U x ≤ 1 := by
  obtain ⟨hU2, hV2, hUeq, -, tUm, -, tUp, -⟩ := h
  obtain ⟨hu0, hu1, -, -, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hUd : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hUd' : Differentiable ℝ (deriv U) := hU2.differentiable_deriv_two
  have hVc : Continuous V := hV2.continuous
  have hpos : ∀ x, 0 < U x :=
    ODE.pos_of_linear_ode (q := fun x => 1 - U x - a * V x) (c := c) (by fun_prop)
      (fun x => (hUd x).hasDerivAt) (fun x => (hUd' x).hasDerivAt)
      (fun x => by linear_combination hUeq x) (fun x => (hnn x).1)
      ((tUm.eventually (lt_mem_nhds hu0)).exists.imp fun x hx => hx.ne')
  refine fun x => ⟨hpos x, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨z, hz⟩ := exists_forall_le_of_eventually hUd.continuous (x₁ := x)
    ((tUm.eventually (gt_mem_nhds (hu1.trans_lt hcon))).mono fun y hy => hy.le)
    ((tUp.eventually (gt_mem_nhds (zero_lt_one.trans hcon))).mono fun y hy => hy.le)
  obtain ⟨e1, e2⟩ := deriv_deriv_nonpos_of_forall_le hUd hUd' hz
  have hz1 : 1 < U z := hcon.trans_le (hz x)
  have h1 : 0 < U z * (U z - 1 + a * V z) :=
    mul_pos (hpos z) (by nlinarith [mul_nonneg ha₀.le (hnn z).2])
  have h2 := hUeq z
  rw [e1] at h2
  nlinarith

/-- A nonnegative wave has `V < 1`. -/
theorem lvWave_lt_one (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (h : IsLVTravelingWave d r a b c U V) (hnn : ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    ∀ x, V x < 1 := by
  have hUpos := fun x => (lvWave_pos_and_le_one ha₀ ha₁ hb₀ h hnn x).1
  obtain ⟨-, hV2, -, hVeq, -, tVm, -, tVp⟩ := h
  obtain ⟨-, -, -, hv1, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hVd : Differentiable ℝ V := hV2.differentiable (by norm_num)
  have hVd' : Differentiable ℝ (deriv V) := hV2.differentiable_deriv_two
  -- no global maximum with value `≥ 1`
  have hno : ∀ z, (∀ y, V y ≤ V z) → V z < 1 := by
    intro z hz
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨e1, e2⟩ := deriv_deriv_nonpos_of_forall_le hVd hVd' hz
    have h1 : 0 < r * V z * (V z - 1 + b * U z) :=
      mul_pos (mul_pos hr (by linarith)) (by nlinarith [mul_pos hb₀ (hUpos z)])
    have h2 := hVeq z
    rw [e1] at h2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le e2]
  have hle : ∀ x, V x ≤ 1 := by
    intro x
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨z, hz⟩ := exists_forall_le_of_eventually hVd.continuous (x₁ := x)
      ((tVm.eventually (gt_mem_nhds (hv1.trans hcon))).mono fun y hy => hy.le)
      ((tVp.eventually (gt_mem_nhds hcon)).mono fun y hy => hy.le)
    linarith [hno z hz, hz x]
  intro x
  by_contra hcon
  rw [not_lt] at hcon
  exact absurd (hno x fun y => (hle y).trans hcon) (not_lt.2 hcon)

/-- **Lower bound for the speed.** A nonnegative wave has speed `c ≥ 2√(1 − a)`. -/
theorem lvWave_two_mul_sqrt_le (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (h : IsLVTravelingWave d r a b c U V) (hnn : ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    2 * Real.sqrt (1 - a) ≤ c := by
  obtain ⟨hU2, hV2, hUeq, -, tUm, -, tUp, tVp⟩ := h
  obtain ⟨hu0, -, -, -, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hUd : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hUd' : Differentiable ℝ (deriv U) := hU2.differentiable_deriv_two
  have hVc : Continuous V := hV2.continuous
  refine ODE.speed_ge (q := fun x => 1 - U x - a * V x) (by linarith : 0 < 1 - a)
    (by fun_prop) ?_ (fun x => (hUd x).hasDerivAt) (fun x => (hUd' x).hasDerivAt)
    (fun x => by linear_combination hUeq x) (fun x => (hnn x).1)
    ((tUm.eventually (lt_mem_nhds hu0)).exists.imp fun x hx => hx.ne') tUp
  simpa using (tendsto_const_nhds.sub tUp).sub (tVp.const_mul a)

/-- **A wave as an upper pair.** A nonnegative wave of speed `c₀` is an upper pair for the speed
`c₀`; if `U' ≤ 0 ≤ V'`, it is an upper pair for every speed `c ≥ c₀`. -/
theorem lvWave_isLVUpperPair (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (h : IsLVTravelingWave d r a b c₀ U V) (hnn : ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hc : c₀ ≤ c) (hmono : c₀ < c → ∀ ξ, deriv U ξ ≤ 0 ∧ 0 ≤ deriv V ξ) :
    IsLVUpperPair d r a b c U V := by
  have hU := lvWave_pos_and_le_one ha₀ ha₁ hb₀ h hnn
  have hV := lvWave_lt_one hd hr ha₀ ha₁ hb₀ h hnn
  obtain ⟨hU2, hV2, hUeq, hVeq, tUm, tVm, -, tVp⟩ := h
  refine ⟨hU2.differentiable (by norm_num), hU2.differentiable_deriv_two,
    hV2.differentiable (by norm_num), hV2.differentiable_deriv_two, hU,
    fun x => ⟨(hnn x).2, hV x⟩, fun x => ?_, fun x => ?_, tUm, tVm, tVp⟩
  · rcases hc.eq_or_lt with rfl | hlt
    · exact (hUeq x).le
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc) (hmono hlt x).1
      linarith [hUeq x]
  · rcases hc.eq_or_lt with rfl | hlt
    · exact (hVeq x).ge
    · have := mul_nonneg (sub_nonneg.2 hc) (hmono hlt x).2
      linarith [hVeq x]

end ReactionDiffusionLib.Competition.Internal.Wave

end
