/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two ODE facts on half-lines and intervals

* `reaction_limit_eq_zero_Ici`: if `D U'' + c U' + G = 0` on `[x₀, ∞)` with `U` bounded there,
  `D > 0` and `G → f` at `+∞`, then `f = 0` (half-line form of the library
  `ReactionDiffusionLib.ODE.reaction_limit_eq_zero`, same proof).
* `reaction_limit_eq_zero_Iio`: the same at `−∞` with the equation on `(−∞, 0)`.
* `eq_zero_of_linear_ode_Icc`: forward uniqueness for `y' = z`, `z' = −pz − qy` (`q` bounded) on
  `[x₀, x₁]` from `y(x₀) = z(x₀) = 0`.
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib.ODE

/-- **Limits are equilibria, half-line form at `+∞`.** -/
theorem reaction_limit_eq_zero_Ici {U U' U'' G : ℝ → ℝ} {D c f M x₀ : ℝ} (hD : 0 < D)
    (hU : ∀ x, x₀ ≤ x → HasDerivAt U (U' x) x) (hU' : ∀ x, x₀ ≤ x → HasDerivAt U' (U'' x) x)
    (heq : ∀ x, x₀ ≤ x → D * U'' x + c * U' x + G x = 0) (hbdd : ∀ x, x₀ ≤ x → |U x| ≤ M)
    (hG : Tendsto G atTop (𝓝 f)) : f = 0 := by
  have hΓ : ∀ x, x₀ ≤ x → HasDerivAt (fun x => D * U' x + c * U x) (-G x) x := fun x hx => by
    have := ((hU' x hx).const_mul D).add ((hU x hx).const_mul c)
    exact this.congr_deriv (by linarith [heq x hx])
  have hM : ∀ x, x₀ ≤ x → -M ≤ U x ∧ U x ≤ M := fun x hx => abs_le.1 (hbdd x hx)
  have hM0 : 0 ≤ M := (abs_nonneg (U x₀)).trans (hbdd x₀ le_rfl)
  rcases lt_trichotomy f 0 with hf | hf | hf
  · exfalso
    obtain ⟨x₁', hx₁'⟩ := eventually_atTop.1 (hG.eventually (gt_mem_nhds (by linarith :
      f < f / 2)))
    set x₁ := max x₁' x₀
    have hx₁ : ∀ x, x₁ ≤ x → G x < f / 2 := fun x hx => hx₁' x ((le_max_left _ _).trans hx)
    have hx₁0 : ∀ x, x₁ ≤ x → x₀ ≤ x := fun x hx => (le_max_right _ _).trans hx
    have hlin := le_of_deriv_ge (m := -f / 2) (fun x hx => hΓ x (hx₁0 x hx))
      (fun x hx => by have := hx₁ x hx; linarith)
    set K := D * U' x₁ + c * U x₁ - |c| * M with hK
    obtain ⟨x₂, hx₂d⟩ : ∃ x₂, x₂ = max x₁ (x₁ + (D - K) / (-f / 2)) := ⟨_, rfl⟩
    have hU'1 : ∀ x, x₂ ≤ x → 1 ≤ U' x := by
      intro x hx
      have hx1 : x₁ ≤ x := (le_max_left _ _).trans (hx₂d ▸ hx)
      have h := hlin x hx1
      have hcU : c * U x ≤ |c| * M := by
        calc c * U x ≤ |c * U x| := le_abs_self _
          _ = |c| * |U x| := abs_mul _ _
          _ ≤ |c| * M := mul_le_mul_of_nonneg_left (hbdd x (hx₁0 x hx1)) (abs_nonneg c)
      have hx2 : x₁ + (D - K) / (-f / 2) ≤ x := (le_max_right _ _).trans (hx₂d ▸ hx)
      have hgain : D - K ≤ -f / 2 * (x - x₁) := by
        have hpos : 0 < -f / 2 := by linarith
        have h3 : (D - K) / (-f / 2) ≤ x - x₁ := by linarith
        have := (div_le_iff₀ hpos).1 h3
        linarith
      have : D * 1 ≤ D * U' x := by rw [hK] at hgain; nlinarith
      exact le_of_mul_le_mul_left this hD
    have hx₂1 : x₁ ≤ x₂ := hx₂d ▸ le_max_left _ _
    have hgrow := le_of_deriv_ge (m := 1) (fun x hx => hU x (hx₁0 x (hx₂1.trans hx))) hU'1
    have := hgrow (x₂ + 2 * M + 1) (by linarith)
    have h1 := (hM x₂ (hx₁0 x₂ hx₂1)).1
    have h2 := (hM (x₂ + 2 * M + 1) (hx₁0 _ (by linarith))).2
    linarith
  · exact hf
  · exfalso
    obtain ⟨x₁', hx₁'⟩ := eventually_atTop.1 (hG.eventually (lt_mem_nhds (by linarith :
      f / 2 < f)))
    set x₁ := max x₁' x₀
    have hx₁ : ∀ x, x₁ ≤ x → f / 2 < G x := fun x hx => hx₁' x ((le_max_left _ _).trans hx)
    have hx₁0 : ∀ x, x₁ ≤ x → x₀ ≤ x := fun x hx => (le_max_right _ _).trans hx
    have hlin := le_of_deriv_ge (m := f / 2) (fun x hx => (hΓ x (hx₁0 x hx)).neg)
      (fun x hx => by have := hx₁ x hx; linarith)
    set K := D * U' x₁ + c * U x₁ + |c| * M with hK
    obtain ⟨x₂, hx₂d⟩ : ∃ x₂, x₂ = max x₁ (x₁ + (K + D) / (f / 2)) := ⟨_, rfl⟩
    have hU'1 : ∀ x, x₂ ≤ x → -1 ≥ U' x := by
      intro x hx
      have hx1 : x₁ ≤ x := (le_max_left _ _).trans (hx₂d ▸ hx)
      have h := hlin x hx1
      simp only [Pi.neg_apply] at h
      have hcU : -(|c| * M) ≤ c * U x := by
        have : |c * U x| ≤ |c| * M := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdd x (hx₁0 x hx1)) (abs_nonneg c)
        linarith [neg_abs_le (c * U x)]
      have hx2 : x₁ + (K + D) / (f / 2) ≤ x := (le_max_right _ _).trans (hx₂d ▸ hx)
      have hgain : K + D ≤ f / 2 * (x - x₁) := by
        have hpos : 0 < f / 2 := by linarith
        have h3 : (K + D) / (f / 2) ≤ x - x₁ := by linarith
        have := (div_le_iff₀ hpos).1 h3
        linarith
      have : D * U' x ≤ D * (-1) := by rw [hK] at hgain; nlinarith
      exact le_of_mul_le_mul_left this hD
    have hx₂1 : x₁ ≤ x₂ := hx₂d ▸ le_max_left _ _
    have hgrow := le_of_deriv_ge (m := 1) (fun x hx => (hU x (hx₁0 x (hx₂1.trans hx))).neg)
      (fun x hx => by have := hU'1 x hx; linarith)
    have := hgrow (x₂ + 2 * M + 1) (by linarith)
    simp only [Pi.neg_apply] at this
    have h1 := (hM x₂ (hx₁0 x₂ hx₂1)).2
    have h2 := (hM (x₂ + 2 * M + 1) (hx₁0 _ (by linarith))).1
    linarith

/-- **Limits are equilibria, half-line form at `−∞`** (equation on `(−∞, 0)`). -/
theorem reaction_limit_eq_zero_Iio {U U' U'' G : ℝ → ℝ} {D c f M : ℝ} (hD : 0 < D)
    (hU : ∀ x < 0, HasDerivAt U (U' x) x) (hU' : ∀ x < 0, HasDerivAt U' (U'' x) x)
    (heq : ∀ x < 0, D * U'' x + c * U' x + G x = 0) (hbdd : ∀ x < 0, |U x| ≤ M)
    (hG : Tendsto G atBot (𝓝 f)) : f = 0 := by
  refine reaction_limit_eq_zero_Ici (U := fun x => U (-x)) (U' := fun x => -U' (-x))
    (U'' := fun x => U'' (-x)) (G := fun x => G (-x)) (c := -c) (M := M) (x₀ := 1) hD
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => hbdd (-x) (by linarith))
    (hG.comp tendsto_neg_atTop_atBot)
  · exact ((hU (-x) (by linarith)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  · have := ((hU' (-x) (by linarith)).comp x (hasDerivAt_neg x)).neg
    exact this.congr_deriv (by ring)
  · have := heq (-x) (by linarith)
    linarith

/-- **Forward uniqueness on an interval** for `y' = z`, `z' = −pz − qy`, `q` bounded. -/
theorem eq_zero_of_linear_ode_Icc {p Kq x₀ x₁ : ℝ} {y z q : ℝ → ℝ}
    (hy : ∀ x ∈ Ioo x₀ x₁, HasDerivAt y (z x) x)
    (hz : ∀ x ∈ Ioo x₀ x₁, HasDerivAt z (-(p * z x) - q x * y x) x)
    (hyc : ContinuousOn y (Icc x₀ x₁)) (hzc : ContinuousOn z (Icc x₀ x₁))
    (hq : ∀ x ∈ Ioo x₀ x₁, |q x| ≤ Kq) (hy0 : y x₀ = 0) (hz0 : z x₀ = 0) :
    ∀ x ∈ Icc x₀ x₁, y x = 0 ∧ z x = 0 := by
  set K := 1 + Kq + 2 * |p| with hK
  set f : ℝ → ℝ := fun x => (y x * y x + z x * z x) * Real.exp (-(K * x)) with hf
  have hfd : ∀ t ∈ Ioo x₀ x₁, HasDerivAt f ((z t * y t + y t * z t +
      ((-(p * z t) - q t * y t) * z t + z t * (-(p * z t) - q t * y t))) *
        Real.exp (-(K * t)) + (y t * y t + z t * z t) * (Real.exp (-(K * t)) * (-K))) t := by
    intro t ht
    have h2 : HasDerivAt (fun x => Real.exp (-(K * x))) (Real.exp (-(K * t)) * (-K)) t := by
      simpa using ((hasDerivAt_id t).const_mul K).neg.exp
    exact (((hy t ht).fun_mul (hy t ht)).fun_add ((hz t ht).fun_mul (hz t ht))).fun_mul h2
  have hanti : AntitoneOn f (Icc x₀ x₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · have hexp : Continuous fun x : ℝ => Real.exp (-(K * x)) := by fun_prop
      exact ((hyc.mul hyc).add (hzc.mul hzc)).mul hexp.continuousOn
    · rw [interior_Icc]
      intro t ht
      exact (hfd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hfd t ht).deriv]
      have he := Real.exp_pos (-(K * t))
      obtain ⟨hq1, hq2⟩ := abs_le.1 (hq t ht)
      have a1 : 2 * y t * z t ≤ y t * y t + z t * z t := by
        nlinarith [mul_self_nonneg (y t - z t)]
      have a2 : -(2 * q t * y t * z t) ≤ Kq * (y t * y t + z t * z t) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hq2) (mul_self_nonneg (y t - z t)),
          mul_nonneg (by linarith : 0 ≤ Kq + q t) (mul_self_nonneg (y t + z t))]
      have a3 : -(2 * p * (z t * z t)) ≤ 2 * |p| * (y t * y t + z t * z t) := by
        nlinarith [neg_abs_le p, abs_nonneg p, mul_self_nonneg (y t), mul_self_nonneg (z t),
          mul_nonneg (abs_nonneg p) (mul_self_nonneg (y t)),
          mul_nonneg (by linarith [neg_abs_le p] : 0 ≤ |p| + p) (mul_self_nonneg (z t))]
      have hsum : 2 * y t * z t + 2 * z t * (-(p * z t) - q t * y t) -
          K * (y t * y t + z t * z t) ≤ 0 := by
        rw [hK]; nlinarith [mul_self_nonneg (y t), mul_self_nonneg (z t)]
      nlinarith
  intro x hx
  have h := hanti (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
  simp only [hf, hy0, hz0, mul_zero, add_zero, zero_mul] at h
  have he := Real.exp_pos (-(K * x))
  have h1 : y x * y x + z x * z x ≤ 0 := by
    by_contra hc
    exact absurd h (not_le.2 (mul_pos (not_le.1 hc) he))
  constructor <;> nlinarith [mul_self_nonneg (y x), mul_self_nonneg (z x)]

end GirardinLam.Internal

end
