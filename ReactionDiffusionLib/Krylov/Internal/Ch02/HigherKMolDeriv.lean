/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKKernel

/-!
# Differentiation under the integral for the convolution in `x`

For `y ↦ ∫ a(x) k(y − x) dx` with `a` bounded measurable and `k` continuous with compact support:
derivatives along the coordinate lines fall on the kernel (`hasDerivAt_conv_kernel`); for
`y ↦ ∫ a(y − x) k(x) dx` with `a` differentiable along the lines with bounded derivative and `k`
integrable, they fall on `a` (`hasDerivAt_conv_fun`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem update_sub_eq (y x : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    Function.update y j s - x = Function.update (y - x) j (s - x j) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem norm_update_le (y : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    ‖Function.update y j s‖ ≤ ‖y‖ + |s| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp only [Function.update_self, Real.norm_eq_abs]; linarith [norm_nonneg y]
  · rw [Function.update_of_ne h]; linarith [norm_le_pi_norm y i, abs_nonneg s]

/-- The line derivative of `k` at shifted points. -/
theorem hasDerivAt_kernel_shift {k k' : (Fin d → ℝ) → ℝ} {j : Fin d}
    (hd : ∀ w, HasDerivAt (fun s => k (Function.update w j s)) (k' w) (w j))
    (y x : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun s => k (Function.update y j s - x)) (k' (Function.update y j s - x)) s := by
  have h0 := hd (Function.update (y - x) j (s - x j))
  simp only [Function.update_idem, Function.update_self] at h0
  have h := h0.comp s ((hasDerivAt_id s).sub_const (x j))
  simp only [Function.comp_def, id, mul_one] at h
  simp_rw [update_sub_eq]
  exact h

/-- A bound for `k` and its support radius. -/
theorem exists_bound_support {k : (Fin d → ℝ) → ℝ} (hk : Continuous k) (hs : HasCompactSupport k) :
    ∃ M R : ℝ, 0 ≤ R ∧ (∀ x, |k x| ≤ M) ∧ ∀ x, R < ‖x‖ → k x = 0 := by
  obtain ⟨M, R, hM, hR⟩ := exists_bound_radius hk hs
  exact ⟨M, max R 0, le_max_right _ _, hM, fun x hx => hR x (lt_of_le_of_lt (le_max_left _ _) hx)⟩

/-- **Derivative on the kernel**: `D_j ∫ a(x) k(y − x) dx = ∫ a(x) (D_j k)(y − x) dx`. -/
theorem hasDerivAt_conv_kernel {a : (Fin d → ℝ) → ℂ} (ha : AEStronglyMeasurable a volume)
    {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C) {k k' : (Fin d → ℝ) → ℝ} (hk : Continuous k)
    (hks : HasCompactSupport k) (hk' : Continuous k') (hks' : HasCompactSupport k') {j : Fin d}
    (hd : ∀ w, HasDerivAt (fun s => k (Function.update w j s)) (k' w) (w j))
    (y : Fin d → ℝ) :
    HasDerivAt (fun s => ∫ x, a x * (k (Function.update y j s - x) : ℂ))
      (∫ x, a x * (k' (y - x) : ℂ)) (y j) := by
  obtain ⟨M, R, hR0, hM, hR⟩ := exists_bound_support hk' hks'
  obtain ⟨M0, R0, hR00, hM0, hR0'⟩ := exists_bound_support hk hks
  set R' := R + R0 + ‖y‖ + |y j| + 1
  have hdom : ∀ {K : (Fin d → ℝ) → ℝ} {B ρ : ℝ}, (∀ x, |K x| ≤ B) →
      (∀ x, ρ < ‖x‖ → K x = 0) → 0 ≤ ρ → ρ ≤ R + R0 → ∀ s ∈ ball (y j) 1, ∀ x,
      ‖a x * (K (Function.update y j s - x) : ℂ)‖ ≤
        C * B * (closedBall (0 : Fin d → ℝ) R').indicator 1 x := by
    intro K B ρ hB hρ hρ0 hρR s hs x
    by_cases hx : x ∈ closedBall (0 : Fin d → ℝ) R'
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul (hC x) (hB _) (abs_nonneg _) ((norm_nonneg _).trans (hC x))
    · rw [indicator_of_notMem hx, mul_zero]
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      have hs' : |s| ≤ |y j| + 1 := by
        have := (mem_ball.1 hs).le
        rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub s (y j)
        linarith
      have h1 : ρ < ‖Function.update y j s - x‖ := by
        have := norm_sub_norm_le x (Function.update y j s)
        have := norm_update_le y j s
        rw [norm_sub_rev] at *
        linarith [norm_sub_rev (Function.update y j s) x]
      simp [hρ _ h1]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := y j)
    (F := fun s x => a x * (k (Function.update y j s - x) : ℂ))
    (F' := fun s x => a x * (k' (Function.update y j s - x) : ℂ)) (ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun s => ha.mul (Complex.continuous_ofReal.comp
      (hk.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Integrable.mono' (integrable_ball_indicator (C * M0) R')
      (ha.mul (Complex.continuous_ofReal.comp
        (hk.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall (hdom hM0 hR0' hR00 (by linarith) _ (mem_ball_self one_pos))))
    (ha.mul (Complex.continuous_ofReal.comp
      (hk'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (bound := fun x => C * M * (closedBall (0 : Fin d → ℝ) R').indicator 1 x)
    (Eventually.of_forall fun x s hs => hdom hM hR hR0 (by linarith) s hs x)
    (integrable_ball_indicator _ _)
    (Eventually.of_forall fun x s _ =>
      ((hasDerivAt_kernel_shift hd y x s).ofReal_comp).const_mul (a x))
  simpa only [Function.update_eq_self] using key.2

/-- **Derivative on the function**: `D_j ∫ a(y − x) k(x) dx = ∫ (D_j a)(y − x) k(x) dx`. -/
theorem hasDerivAt_conv_fun {a a' : (Fin d → ℝ) → ℂ} (ha : Continuous a) (ha' : Continuous a')
    {C : ℝ} (hC : ∀ x, ‖a' x‖ ≤ C) {j : Fin d}
    (hd : ∀ w, HasDerivAt (fun s => a (Function.update w j s)) (a' w) (w j))
    {k : (Fin d → ℝ) → ℝ} (hk : Continuous k) (hks : HasCompactSupport k)
    (y : Fin d → ℝ) :
    HasDerivAt (fun s => ∫ x, a (Function.update y j s - x) * (k x : ℂ))
      (∫ x, a' (y - x) * (k x : ℂ)) (y j) := by
  have hki : Integrable fun x => (k x : ℂ) :=
    (Complex.continuous_ofReal.comp hk).integrable_of_hasCompactSupport
      (hks.comp_left Complex.ofReal_zero)
  have hda : ∀ x s, HasDerivAt (fun s => a (Function.update y j s - x))
      (a' (Function.update y j s - x)) s := fun x s => by
    have h0 := hd (Function.update (y - x) j (s - x j))
    simp only [Function.update_idem, Function.update_self] at h0
    have h := h0.scomp s ((hasDerivAt_id' s).sub_const (x j))
    simp only [Function.comp_def, one_smul] at h
    simp_rw [update_sub_eq]
    exact h
  obtain ⟨M0, R0, -, hM0, hR0⟩ := exists_bound_support hk hks
  have hint : ∀ s, Integrable fun x => a (Function.update y j s - x) * (k x : ℂ) := fun s => by
    refine Continuous.integrable_of_hasCompactSupport
      ((ha.comp (continuous_const.sub continuous_id)).mul
        (Complex.continuous_ofReal.comp hk)) ?_
    exact (hks.comp_left Complex.ofReal_zero).mul_left
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := y j)
    (F := fun s x => a (Function.update y j s - x) * (k x : ℂ))
    (F' := fun s x => a' (Function.update y j s - x) * (k x : ℂ)) (ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun s => (hint s).aestronglyMeasurable) (hint _)
    (((ha'.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_ofReal.comp hk)).aestronglyMeasurable)
    (bound := fun x => C * ‖(k x : ℂ)‖)
    (Eventually.of_forall fun x s _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    (hki.norm.const_mul C)
    (Eventually.of_forall fun x s _ => (hda x s).mul_const _)
  simpa only [Function.update_eq_self] using key.2

end ReactionDiffusionLib.Krylov.HigherK

end
