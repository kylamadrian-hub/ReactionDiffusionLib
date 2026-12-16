/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Analytic.IteratedFDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Integration along a direction with an exponential weight

Let `w` be differentiable on an open set `U` with `a w + D_b w = W` there. If the segment
`x + s b`, `0 ≤ s ≤ t`, lies in `U`, then differentiating `s ↦ e^{as} w(x + s b)` gives

`w(x) = e^{at} w(x + t b) - ∫₀ᵗ e^{as} W(x + s b) ds`

(`eq_exp_smul_sub_integral`). This file also collects the one-dimensional estimates for the
weighted integrals that occur when this identity is applied to the derivatives of a solution of
an oblique derivative problem with `a ≤ 0`:

* with `L = ∫₀ᵗ e^{as} ds`, one has `L ≤ t` and `|a| L ≤ 1` (`integral_exp_mul_bounds`);
* a bounded integrand gives `‖∫₀ᵗ e^{as} Φ‖ ≤ Q L` (`norm_integral_exp_smul_le`);
* an integrand bounded by `P (κ s)^(α-1)` gives `P κ^(α-1) t^α / α`
  (`norm_integral_exp_smul_le_rpow`);
* the difference of two such integrands whose difference is also bounded by `P (κ s)^(α-2) δ`
  gives `P (2 κ^(α-1) / α + κ^(α-2) / (1 - α)) δ^α`, by splitting the integral at `s = δ`
  (`norm_integral_exp_smul_sub_le_rpow`).

Finally, `iteratedFDeriv_fderiv_apply_of_analyticAt` states that at a point of analyticity the
`j`-th derivative of `y ↦ Df(y) b` is the derivative of `D^j f` in the direction `b`.
-/

public section

open Set MeasureTheory Filter Topology intervalIntegral
open scoped ContDiff

namespace ReactionDiffusionLib.ObliqueProblem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A function continuous on `U`, along a segment in `U`, with an exponential weight, is
interval integrable. -/
theorem intervalIntegrable_exp_smul_comp {Φ : E → F} {U : Set E} (hΦ : ContinuousOn Φ U)
    {a t : ℝ} (ht : 0 ≤ t) {x b : E} (hseg : ∀ s ∈ Icc 0 t, x + s • b ∈ U) :
    IntervalIntegrable (fun s ↦ Real.exp (a * s) • Φ (x + s • b)) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le ht]
  exact ContinuousOn.smul (by fun_prop) (hΦ.comp (by fun_prop) fun s hs ↦ hseg s hs)

/-- **Integration along `b` with the weight `e^{as}`.** If `w` is differentiable on `U`, `W` is
continuous on `U`, `a w + D_b w = W` on `U` and the segment `x + s b`, `0 ≤ s ≤ t`, lies in
`U`, then `w(x) = e^{at} w(x + t b) - ∫₀ᵗ e^{as} W(x + s b) ds`. -/
theorem eq_exp_smul_sub_integral [CompleteSpace F] {w W : E → F} {U : Set E} {a t : ℝ}
    (ht : 0 ≤ t) {x b : E} (hseg : ∀ s ∈ Icc 0 t, x + s • b ∈ U)
    (hw : ∀ y ∈ U, DifferentiableAt ℝ w y) (hW : ContinuousOn W U)
    (heq : ∀ y ∈ U, a • w y + fderiv ℝ w y b = W y) :
    w x = Real.exp (a * t) • w (x + t • b) -
      ∫ s in 0..t, Real.exp (a * s) • W (x + s • b) := by
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s ↦ Real.exp (a * s) • w (x + s • b))
      (Real.exp (a * s) • W (x + s • b)) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • b) b s := by
      simpa using ((hasDerivAt_id s).smul_const b).const_add x
    have h2 : HasDerivAt (fun s ↦ w (x + s • b)) (fderiv ℝ w (x + s • b) b) s :=
      (hw _ (hseg s hs)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * s) * a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).exp
    convert h3.smul h2 using 1
    rw [← heq _ (hseg s hs), smul_add, smul_smul, add_comm]
  rw [integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_exp_smul_comp hW ht hseg)]
  simp

/-- **The weight.** For `a ≤ 0` and `t ≥ 0`, `L = ∫₀ᵗ e^{as} ds` satisfies `0 ≤ L ≤ t` and
`-a L ≤ 1`. -/
theorem integral_exp_mul_bounds {a t : ℝ} (ha : a ≤ 0) (ht : 0 ≤ t) :
    0 ≤ ∫ s in 0..t, Real.exp (a * s) ∧ (∫ s in 0..t, Real.exp (a * s)) ≤ t ∧
      -a * ∫ s in 0..t, Real.exp (a * s) ≤ 1 := by
  have hc : Continuous fun s ↦ Real.exp (a * s) := by fun_prop
  refine ⟨integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le, ?_, ?_⟩
  · calc (∫ s in 0..t, Real.exp (a * s)) ≤ ∫ _ in 0..t, (1 : ℝ) :=
          integral_mono_on ht (hc.intervalIntegrable _ _) intervalIntegrable_const
            fun s hs ↦ Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ha hs.1)
      _ = t := by simp
  · have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s ↦ -Real.exp (a * s))
        (-a * Real.exp (a * s)) s := fun s _ ↦ by
      have := ((hasDerivAt_id s).const_mul a).exp.neg
      simp only [id_eq, mul_one] at this
      convert this using 1
      ring
    have hi := integral_eq_sub_of_hasDerivAt hd ((hc.const_mul (-a)).intervalIntegrable _ _)
    rw [← intervalIntegral.integral_const_mul, hi]
    simp only [mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (a * t)]

/-- **A bounded integrand.** If `‖Φ(s)‖ ≤ Q` on `[0, t]` and `a ≤ 0`, then
`‖∫₀ᵗ e^{as} Φ(s) ds‖ ≤ Q ∫₀ᵗ e^{as} ds`. -/
theorem norm_integral_exp_smul_le {Φ : ℝ → F} {a t Q : ℝ} (ht : 0 ≤ t)
    (hΦ : ∀ s ∈ Icc 0 t, ‖Φ s‖ ≤ Q) :
    ‖∫ s in 0..t, Real.exp (a * s) • Φ s‖ ≤ Q * ∫ s in 0..t, Real.exp (a * s) := by
  rw [← intervalIntegral.integral_const_mul]
  refine norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs ↦ ?_)
    ((Continuous.intervalIntegrable (by fun_prop) _ _))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hΦ s (Ioc_subset_Icc_self hs)) (Real.exp_pos _).le

/-- For `a ≤ 0` and `s ≥ 0`, `‖e^{as} v‖ ≤ ‖v‖`. -/
theorem norm_exp_smul_le {a s : ℝ} (ha : a ≤ 0) (hs : 0 ≤ s) (v : F) :
    ‖Real.exp (a * s) • v‖ ≤ ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ha hs))

/-- `∫₀^δ c s^(α-1) ds = c δ^α / α` for `α > 0`. -/
private theorem integral_const_mul_rpow_sub_one {α : ℝ} (hα : 0 < α) (δ c : ℝ) :
    ∫ s in 0..δ, c * s ^ (α - 1) = c * δ ^ α / α := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow hα.ne']
  ring

/-- **An integrand with an integrable singularity.** If `‖Φ(s)‖ ≤ P (κ s)^(α-1)` on `(0, t]`,
with `κ > 0`, `0 < α` and `a ≤ 0`, then `‖∫₀ᵗ e^{as} Φ(s) ds‖ ≤ P κ^(α-1) t^α / α`. -/
theorem norm_integral_exp_smul_le_rpow {Φ : ℝ → F} {a t P κ α : ℝ} (ha : a ≤ 0) (ht : 0 ≤ t)
    (hκ : 0 < κ) (hα : 0 < α) (hΦ : ∀ s ∈ Ioc 0 t, ‖Φ s‖ ≤ P * (κ * s) ^ (α - 1)) :
    ‖∫ s in 0..t, Real.exp (a * s) • Φ s‖ ≤ P * κ ^ (α - 1) * t ^ α / α := by
  have hint : IntervalIntegrable (fun s ↦ P * κ ^ (α - 1) * s ^ (α - 1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  refine (norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs ↦ ?_) hint).trans
    (integral_const_mul_rpow_sub_one hα t _).le
  refine (norm_exp_smul_le ha hs.1.le _).trans ((hΦ s hs).trans_eq ?_)
  rw [Real.mul_rpow hκ.le hs.1.le, mul_assoc]

/-- **The Hölder estimate for a weighted integral, split at `s = δ`.** Let `0 < δ ≤ t`,
`κ > 0`, `0 < α < 1`, `a ≤ 0`, and let `Φ₁, Φ₂` satisfy `‖Φᵢ(s)‖ ≤ P (κ s)^(α-1)` and
`‖Φ₁(s) - Φ₂(s)‖ ≤ P (κ s)^(α-2) δ` on `(0, t]`. Then
`‖∫₀ᵗ e^{as} (Φ₁(s) - Φ₂(s)) ds‖ ≤ P (2 κ^(α-1) / α + κ^(α-2) / (1 - α)) δ^α`. -/
theorem norm_integral_exp_smul_sub_le_rpow {Φ₁ Φ₂ : ℝ → F} {a t P κ α δ : ℝ} (ha : a ≤ 0)
    (hδ : 0 < δ) (hδt : δ ≤ t) (hκ : 0 < κ) (hα0 : 0 < α) (hα1 : α < 1)
    (hint : IntervalIntegrable (fun s ↦ Real.exp (a * s) • (Φ₁ s - Φ₂ s)) volume 0 t)
    (h₁ : ∀ s ∈ Ioc 0 t, ‖Φ₁ s‖ ≤ P * (κ * s) ^ (α - 1))
    (h₂ : ∀ s ∈ Ioc 0 t, ‖Φ₂ s‖ ≤ P * (κ * s) ^ (α - 1))
    (h₁₂ : ∀ s ∈ Ioc 0 t, ‖Φ₁ s - Φ₂ s‖ ≤ P * (κ * s) ^ (α - 2) * δ) :
    ‖∫ s in 0..t, Real.exp (a * s) • (Φ₁ s - Φ₂ s)‖ ≤
      P * (2 * κ ^ (α - 1) / α + κ ^ (α - 2) / (1 - α)) * δ ^ α := by
  have hP : 0 ≤ P := by
    have h := (norm_nonneg _).trans (h₁ t ⟨hδ.trans_le hδt, le_rfl⟩)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (mul_pos hκ (hδ.trans_le hδt)) _)
  have hi1 : IntervalIntegrable (fun s ↦ Real.exp (a * s) • (Φ₁ s - Φ₂ s)) volume 0 δ :=
    hint.mono_set (by rw [uIcc_of_le hδ.le, uIcc_of_le (hδ.le.trans hδt)]
                      exact Icc_subset_Icc le_rfl hδt)
  have hi2 : IntervalIntegrable (fun s ↦ Real.exp (a * s) • (Φ₁ s - Φ₂ s)) volume δ t :=
    hint.mono_set (by rw [uIcc_of_le hδt, uIcc_of_le (hδ.le.trans hδt)]
                      exact Icc_subset_Icc hδ.le le_rfl)
  rw [← integral_add_adjacent_intervals hi1 hi2]
  -- Near `s = 0`: the two terms separately.
  have e1 : ‖∫ s in 0..δ, Real.exp (a * s) • (Φ₁ s - Φ₂ s)‖ ≤
      P * (2 * κ ^ (α - 1)) * δ ^ α / α := by
    have hg : IntervalIntegrable (fun s ↦ P * (2 * κ ^ (α - 1)) * s ^ (α - 1)) volume 0 δ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine (norm_integral_le_of_norm_le hδ.le (Eventually.of_forall fun s hs ↦ ?_) hg).trans
      (integral_const_mul_rpow_sub_one hα0 δ _).le
    have hs' : s ∈ Ioc 0 t := ⟨hs.1, hs.2.trans hδt⟩
    refine (norm_exp_smul_le ha hs.1.le _).trans ((norm_sub_le _ _).trans ?_)
    have := add_le_add (h₁ s hs') (h₂ s hs')
    rw [Real.mul_rpow hκ.le hs.1.le] at this
    linarith
  -- Away from `s = 0`: the difference.
  have e2 : ‖∫ s in δ..t, Real.exp (a * s) • (Φ₁ s - Φ₂ s)‖ ≤
      P * κ ^ (α - 2) / (1 - α) * δ ^ α := by
    have h0 : (0 : ℝ) ∉ uIcc δ t := by
      rw [uIcc_of_le hδt]; exact fun h ↦ (lt_irrefl 0) (hδ.trans_le h.1)
    have hg : IntervalIntegrable (fun s ↦ P * κ ^ (α - 2) * δ * s ^ (α - 2)) volume δ t :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _
    refine (norm_integral_le_of_norm_le hδt (Eventually.of_forall fun s hs ↦ ?_) hg).trans ?_
    · have hs0 : 0 < s := hδ.trans hs.1
      refine (norm_exp_smul_le ha hs0.le _).trans ((h₁₂ s ⟨hs0, hs.2⟩).trans_eq ?_)
      rw [Real.mul_rpow hκ.le hs0.le]
      ring
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨fun h ↦ by linarith, h0⟩)]
      have hne : α - 2 + 1 = α - 1 := by ring
      rw [hne]
      have htα : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg (hδ.le.trans hδt) _
      have hδα : δ * δ ^ (α - 1) = δ ^ α := by
        rw [← Real.rpow_one_add' hδ.le (by linarith)]; ring_nf
      have hc : 0 ≤ P * κ ^ (α - 2) := mul_nonneg hP (Real.rpow_nonneg hκ.le _)
      have h1α : 0 < 1 - α := by linarith
      have key : (t ^ (α - 1) - δ ^ (α - 1)) / (α - 1) ≤ δ ^ (α - 1) / (1 - α) := by
        have e : (t ^ (α - 1) - δ ^ (α - 1)) / (α - 1) =
            (δ ^ (α - 1) - t ^ (α - 1)) / (1 - α) := by
          rw [div_eq_div_iff (by linarith) (by linarith)]
          ring
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) h1α.le
      calc P * κ ^ (α - 2) * δ * ((t ^ (α - 1) - δ ^ (α - 1)) / (α - 1))
          ≤ P * κ ^ (α - 2) * δ * (δ ^ (α - 1) / (1 - α)) :=
            mul_le_mul_of_nonneg_left key (mul_nonneg hc hδ.le)
        _ = P * κ ^ (α - 2) / (1 - α) * (δ * δ ^ (α - 1)) := by ring
        _ = P * κ ^ (α - 2) / (1 - α) * δ ^ α := by rw [hδα]
  calc _ ≤ ‖∫ s in 0..δ, Real.exp (a * s) • (Φ₁ s - Φ₂ s)‖ +
        ‖∫ s in δ..t, Real.exp (a * s) • (Φ₁ s - Φ₂ s)‖ := norm_add_le _ _
    _ ≤ P * (2 * κ ^ (α - 1)) * δ ^ α / α + P * κ ^ (α - 2) / (1 - α) * δ ^ α :=
        add_le_add e1 e2
    _ = P * (2 * κ ^ (α - 1) / α + κ ^ (α - 2) / (1 - α)) * δ ^ α := by ring

/-- At a point where `f` is analytic, the `j`-th derivative of `y ↦ Df(y) b` is the derivative
of `D^j f` in the direction `b`. -/
theorem iteratedFDeriv_fderiv_apply_of_analyticAt [CompleteSpace F] {f : E → F} {y : E}
    (hf : AnalyticAt ℝ f y) (j : ℕ) (b : E) :
    iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ f y b) y = fderiv ℝ (iteratedFDeriv ℝ j f) y b := by
  ext v
  rw [ContDiffAt.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc hf.contDiffAt b v,
    Fin.snoc_eq_cons_rotate]
  change iteratedFDeriv ℝ (j + 1) f y ((Fin.cons b v : Fin (j + 1) → E) ∘ finRotate _) = _
  rw [(hf.contDiffAt (n := ω)).iteratedFDeriv_comp_perm, iteratedFDeriv_succ_apply_left]
  simp

end ReactionDiffusionLib.ObliqueProblem
