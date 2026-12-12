/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.AntitoneGlueChoices
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Small calculus lemmas: exponentials, `C²` functions, the second-derivative test

* `hasDerivAt_expNeg`: `e^{−sξ}` has derivative `−s e^{−sξ}`;
* `hasDerivAt_of_contDiff_two`, `contDiff_two_of_hasDerivAt`: a function on `ℝ` is `C²` iff it
  has a first and a second derivative everywhere, the second continuous (in the form used with
  `HasDerivAt`);
* `deriv2_nonneg_of_isLocalMin`: the second-derivative test at a local minimum;
* `eventually_small`: `K e^{−εx} ≤ k` for all large `x`, if `ε, k > 0`.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- `e^{−sξ}` has derivative `−s e^{−sξ}`. -/
theorem hasDerivAt_expNeg (s ξ : ℝ) :
    HasDerivAt (fun x => Real.exp (-(s * x))) (-s * Real.exp (-(s * ξ))) ξ := by
  have := (((hasDerivAt_id ξ).const_mul s).neg).exp
  exact this.congr_deriv (by simp; ring)

/-- A `C²` function has first and second derivatives everywhere. -/
theorem hasDerivAt_of_contDiff_two {f : ℝ → ℝ} (h : ContDiff ℝ 2 f) :
    (∀ x, HasDerivAt f (deriv f x) x) ∧ (∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x) := by
  have h1 : ContDiff ℝ 1 (deriv f) := h.deriv'
  exact ⟨fun x => (h.differentiable (by norm_num) x).hasDerivAt,
    fun x => (h1.differentiable (by norm_num) x).hasDerivAt⟩

/-- Functions with first and second derivatives, the second continuous, are `C²`. -/
theorem contDiff_two_of_hasDerivAt {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'') : ContDiff ℝ 2 f := by
  have hd : deriv f = f' := funext fun x => (h1 x).deriv
  have hd' : deriv f' = f'' := funext fun x => (h2 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
  rw [hd, contDiff_one_iff_deriv, hd']
  exact ⟨fun x => (h2 x).differentiableAt, hc⟩

/-- **Second-derivative test.** At a local minimum of a differentiable `y` whose derivative `y'`
has derivative `y2` at that point, `y2 ≥ 0`. -/
theorem deriv2_nonneg_of_isLocalMin {y y' : ℝ → ℝ} {x₀ y2 : ℝ}
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : HasDerivAt y' y2 x₀) (hmin : IsLocalMin y x₀) :
    0 ≤ y2 := by
  by_contra hneg
  rw [not_le] at hneg
  have hd0 : y' x₀ = 0 := hmin.hasDerivAt_eq_zero (hy x₀)
  have hderiv : deriv y' x₀ < 0 := by rw [hy'.deriv]; exact hneg
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hderiv hd0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hsign.and hmin)
  set b := x₀ + ε / 2 with hb
  have hxb : x₀ < b := by rw [hb]; linarith
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope y y' hxb
    (fun x _ => (hy x).continuousAt.continuousWithinAt) (fun x _ => hy x)
  have hdist : ∀ x ∈ Icc x₀ b, dist x x₀ < ε := fun x hx => by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  have h1 := (hball (hdist c ⟨hc.1.le, hc.2.le⟩)).1
  rw [sign_neg (by linarith [hc.1] : x₀ - c < 0), sign_eq_neg_one_iff] at h1
  have h2 := (hball (hdist b ⟨hxb.le, le_rfl⟩)).2
  have : 0 ≤ (y b - y x₀) / (b - x₀) := div_nonneg (by linarith) (by linarith)
  linarith

/-- Eventually `K e^{−εx} ≤ k` for `k > 0`. -/
theorem eventually_small {K k ε ξ₀ : ℝ} (hε : 0 < ε) (hk : 0 < k) :
    ∃ x₃, ξ₀ ≤ x₃ ∧ ∀ x, x₃ ≤ x → K * Real.exp (-(ε * x)) ≤ k := by
  have t := (tendsto_expNeg_atTop hε).const_mul K
  rw [mul_zero] at t
  obtain ⟨x₃, hx₃⟩ := eventually_atTop.1 ((t.eventually (ge_mem_nhds hk)).and
    (eventually_ge_atTop ξ₀))
  exact ⟨x₃, (hx₃ x₃ le_rfl).2, fun x hx => (hx₃ x hx).1⟩

end ReactionDiffusionLib.ODE
