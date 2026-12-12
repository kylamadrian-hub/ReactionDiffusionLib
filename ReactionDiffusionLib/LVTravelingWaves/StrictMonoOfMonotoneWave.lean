/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.WaveC3TranslationMode

/-!
# Strong minimum principle and strict monotonicity of monotone waves

* `eq_zero_of_nonneg_supersol`: a nonnegative supersolution `z'' + c z' + q z ≤ 0` (continuous `q`)
  that vanishes at one point vanishes everywhere.
* `lvWave_deriv_strict_of_monotone`: a wave of the Lotka–Volterra system with `U` antitone and `V`
  monotone is strictly monotone, `U' < 0 < V'`. In particular the waves of
  `FasterWaveExistence` are strictly monotone.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology Real

/-- A function with nonpositive derivative on `[a, b]` is at most its value at `a` there. -/
private theorem le_left_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Icc a b, f' x ≤ 0) {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ f a := by
  have hanti : AntitoneOn f (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hf y).deriv]
    exact h y (interior_subset hy)
  exact hanti ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1

/-- **One step to the right.** -/
private theorem supersol_zero_right {z z' z'' q : ℝ → ℝ} {c x₀ : ℝ} (hq : Continuous q)
    (hz : ∀ x, HasDerivAt z (z' x) x) (hz' : ∀ x, HasDerivAt z' (z'' x) x)
    (hineq : ∀ x, z'' x + c * z' x + q x * z x ≤ 0) (hnn : ∀ x, 0 ≤ z x) (h0 : z x₀ = 0) :
    ∀ x ∈ Icc x₀ (x₀ + 1), z x = 0 := by
  have hmin : IsLocalMin z x₀ := Eventually.of_forall fun y => by rw [h0]; exact hnn y
  have hd0 : z' x₀ = 0 := hmin.hasDerivAt_eq_zero (hz x₀)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x₀ (x₀ + 1))
    hq.continuousOn
  set M' := |M|
  set κ := |c| + M' + 1
  have hκ : M' - κ * (c + κ) ≤ 0 := by
    have h1 : 1 ≤ c + κ := by have := neg_abs_le c; simp only [κ]; linarith [abs_nonneg M]
    have h2 : M' + 1 ≤ κ := by simp only [κ]; linarith [abs_nonneg c]
    nlinarith [abs_nonneg M]
  have hqb : ∀ x ∈ Icc x₀ (x₀ + 1), -(q x * z x) ≤ M' * z x := by
    intro x hx
    have h1 : |q x| ≤ M' := by
      have := hM x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have h2 := hnn x
    have h3 : -(q x) ≤ M' := by linarith [neg_abs_le (q x)]
    nlinarith
  -- `p = z' − κ z ≤ 0`
  set p : ℝ → ℝ := fun x => z' x - κ * z x
  have hp : ∀ x, HasDerivAt p (z'' x - κ * z' x) x := fun x =>
    (hz' x).sub ((hz x).const_mul κ)
  set f₁ : ℝ → ℝ := fun x => exp ((c + κ) * x) * p x
  have hf₁ : ∀ x, HasDerivAt f₁ (exp ((c + κ) * x) * ((c + κ) * p x + (z'' x - κ * z' x))) x :=
    fun x => by
      have := (((hasDerivAt_id' x).const_mul (c + κ)).exp).mul (hp x)
      convert this using 1; simp only [mul_one]; ring
  have hp0 : ∀ x ∈ Icc x₀ (x₀ + 1), p x ≤ 0 := by
    intro x hx
    have h := le_left_of_deriv_nonpos hf₁ (fun y hy => by
      have e := hineq y
      have e2 := hqb y hy
      have e3 := hnn y
      have hE := exp_pos ((c + κ) * y)
      have : (c + κ) * p y + (z'' y - κ * z' y) ≤ 0 := by
        simp only [p]; nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hE.le this) hx
    have hfx0 : f₁ x₀ = 0 := by simp only [f₁, p, hd0, h0]; ring
    rw [hfx0] at h
    have hE := exp_pos ((c + κ) * x)
    by_contra hc
    push Not at hc
    have : 0 < f₁ x := mul_pos hE hc
    linarith
  -- `e^{−κx} z` is nonincreasing, so `z ≤ 0`
  set f₂ : ℝ → ℝ := fun x => exp (-(κ * x)) * z x
  have hf₂ : ∀ x, HasDerivAt f₂ (exp (-(κ * x)) * p x) x := fun x => by
    have he : HasDerivAt (fun x => exp (-(κ * x))) (exp (-(κ * x)) * (-κ)) x := by
      have := ((hasDerivAt_id' x).const_mul κ).neg.exp
      simpa using this
    have := he.mul (hz x)
    convert this using 1; simp only [p]; ring
  intro x hx
  have h := le_left_of_deriv_nonpos hf₂ (fun y hy =>
    mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (hp0 y hy)) hx
  have hfx0 : f₂ x₀ = 0 := by simp only [f₂, h0, mul_zero]
  rw [hfx0] at h
  have hE := exp_pos (-(κ * x))
  have hzx := hnn x
  have : z x ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < f₂ x := mul_pos hE hc
    linarith
  linarith

/-- **One step to the left**, by reflection. -/
private theorem supersol_zero_left {z z' z'' q : ℝ → ℝ} {c x₀ : ℝ} (hq : Continuous q)
    (hz : ∀ x, HasDerivAt z (z' x) x) (hz' : ∀ x, HasDerivAt z' (z'' x) x)
    (hineq : ∀ x, z'' x + c * z' x + q x * z x ≤ 0) (hnn : ∀ x, 0 ≤ z x) (h0 : z x₀ = 0) :
    ∀ x ∈ Icc (x₀ - 1) x₀, z x = 0 := by
  have hr := supersol_zero_right (z := fun x => z (-x)) (z' := fun x => -z' (-x))
    (z'' := fun x => z'' (-x)) (q := fun x => q (-x)) (c := -c) (x₀ := -x₀)
    (hq.comp continuous_neg)
    (fun x => by
      have := (hz (-x)).comp x (hasDerivAt_neg x)
      convert this using 1 <;> first | rfl | ring)
    (fun x => by
      have := ((hz' (-x)).comp x (hasDerivAt_neg x)).neg
      convert this using 1 <;> first | rfl | ring)
    (fun x => by have := hineq (-x); linarith) (fun x => hnn (-x)) (by simpa using h0)
  intro x hx
  have := hr (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa using this

/-- **Strong minimum principle** for nonnegative supersolutions. -/
theorem eq_zero_of_nonneg_supersol {z z' z'' q : ℝ → ℝ} {c x₀ : ℝ} (hq : Continuous q)
    (hz : ∀ x, HasDerivAt z (z' x) x) (hz' : ∀ x, HasDerivAt z' (z'' x) x)
    (hineq : ∀ x, z'' x + c * z' x + q x * z x ≤ 0) (hnn : ∀ x, 0 ≤ z x) (h0 : z x₀ = 0) :
    ∀ x, z x = 0 := by
  have hind : ∀ n : ℕ, ∀ x ∈ Icc (x₀ - n) (x₀ + n), z x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [Nat.cast_zero, sub_zero, add_zero] at hx
      rw [le_antisymm hx.2 hx.1]; exact h0
    | succ n ih =>
      intro x hx
      push_cast at hx
      have hR := supersol_zero_right hq hz hz' hineq hnn
        (ih (x₀ + n) ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], le_rfl⟩)
      have hL := supersol_zero_left hq hz hz' hineq hnn
        (ih (x₀ - n) ⟨le_rfl, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩)
      rcases le_or_gt x (x₀ - n) with h1 | h1
      · exact hL x ⟨by linarith [hx.1], h1⟩
      rcases le_or_gt (x₀ + n) x with h2 | h2
      · exact hR x ⟨h2, by linarith [hx.2]⟩
      exact ih x ⟨h1.le, h2.le⟩
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge |x - x₀|
  exact hind n x ⟨by linarith [neg_abs_le (x - x₀)], by linarith [le_abs_self (x - x₀)]⟩

/-- **Strict monotonicity of a monotone wave.** -/
theorem lvWave_deriv_strict_of_monotone {d r a β c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 < β) (h : IsLVTravelingWave d r a β c U V)
    (hUa : Antitone U) (hVm : Monotone V) : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨hU2, hV2, heU, heV, hUbot, hVbot, hUtop, hVtop⟩ := h
  obtain ⟨hU1, hU1'⟩ := hasDerivAt_of_contDiff_two hU2
  obtain ⟨hV1, hV1'⟩ := hasDerivAt_of_contDiff_two hV2
  obtain ⟨h3U, h3V⟩ := lvWave_contDiff_three hd ⟨hU2, hV2, heU, heV, hUbot, hVbot, hUtop, hVtop⟩
  have hU0 : ∀ x, 0 ≤ U x := fun x => hUa.le_of_tendsto hUtop x
  have hV0 : ∀ x, 0 ≤ V x := fun x =>
    le_trans (lvVStar_nonneg ha0 ha1) (hVm.le_of_tendsto hVbot x)
  have hUd : ∀ x, deriv U x ≤ 0 := fun x => hUa.deriv_nonpos
  have hVd : ∀ x, 0 ≤ deriv V x := fun x => hVm.deriv_nonneg
  have hcU : Continuous U := hU2.continuous
  have hcV : Continuous V := hV2.continuous
  have huS : 0 < lvUStar a β := by
    unfold lvUStar; split_ifs
    · norm_num
    · have : a * β < 1 := by nlinarith
      exact div_pos (by linarith) (by linarith)
  have hvS : lvVStar a β < 1 := by
    unfold lvVStar; split_ifs with hb
    · norm_num
    · push Not at hb
      have h1 : 0 < 1 - a * β := by nlinarith
      rw [div_lt_one h1]; nlinarith
  refine fun ξ => ⟨lt_of_le_of_ne (hUd ξ) fun hξ => ?_, lt_of_le_of_ne (hVd ξ) fun hξ => ?_⟩
  · -- `z = −U'` is a nonnegative supersolution
    have hz := eq_zero_of_nonneg_supersol (z := fun x => -deriv U x) (z' := fun x =>
        -deriv (deriv U) x)
      (z'' := fun x => -(-c * deriv (deriv U) x -
        (deriv U x * (1 - U x - a * V x) + U x * (-deriv U x - a * deriv V x))))
      (q := fun x => 1 - 2 * U x - a * V x) (c := c) (x₀ := ξ) (by fun_prop)
      (fun x => (hU1' x).neg) (fun x => (h3U x).neg)
      (fun x => by
        have := (lvWave_translationMode (r := r) (β := β) (d := d) (c := c) (a := a)
            (U := U) (V := V)
          hd x).1
        have h1 : 0 ≤ a * U x * deriv V x := mul_nonneg (mul_nonneg ha0 (hU0 x)) (hVd x)
        linarith)
      (fun x => by linarith [hUd x]) (by rw [hξ]; ring)
    -- then `U` is constant, contradicting its limits
    have hconst : ∀ x, U x = U 0 := fun x =>
      is_const_of_deriv_eq_zero (hU2.differentiable (by norm_num))
        (fun y => by have := hz y; beta_reduce at this; linarith) x 0
    have h1 : Tendsto U atTop (𝓝 (U 0)) := by
      rw [show U = fun _ => U 0 from funext hconst]; exact tendsto_const_nhds
    have h2 : Tendsto U atBot (𝓝 (U 0)) := by
      rw [show U = fun _ => U 0 from funext hconst]; exact tendsto_const_nhds
    have e1 := tendsto_nhds_unique hUtop h1
    have e2 := tendsto_nhds_unique hUbot h2
    linarith
  · have hz := eq_zero_of_nonneg_supersol (z := fun x => deriv V x) (z' := fun x =>
      deriv (deriv V) x)
      (z'' := fun x => (-c * deriv (deriv V) x -
        r * (deriv V x * (1 - V x - β * U x) + V x * (-deriv V x - β * deriv U x))) / d)
      (q := fun x => r * (1 - 2 * V x - β * U x) / d) (c := c / d) (x₀ := ξ) (by fun_prop)
      (fun x => hV1' x) (fun x => h3V x)
      (fun x => by
        have h1 : r * β * V x * deriv U x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by have := hV0 x; positivity) (hUd x)
        have key : (-c * deriv (deriv V) x -
            r * (deriv V x * (1 - V x - β * U x) + V x * (-deriv V x - β * deriv U x))) / d +
            c / d * deriv (deriv V) x + r * (1 - 2 * V x - β * U x) / d * deriv V x =
            r * β * V x * deriv U x / d := by
          field_simp; ring
        rw [key]
        exact div_nonpos_of_nonpos_of_nonneg h1 hd.le)
      hVd hξ.symm
    have hconst : ∀ x, V x = V 0 := fun x =>
      is_const_of_deriv_eq_zero (hV2.differentiable (by norm_num)) (fun y => hz y) x 0
    have h1 : Tendsto V atTop (𝓝 (V 0)) := by
      rw [show V = fun _ => V 0 from funext hconst]; exact tendsto_const_nhds
    have h2 : Tendsto V atBot (𝓝 (V 0)) := by
      rw [show V = fun _ => V 0 from funext hconst]; exact tendsto_const_nhds
    have e1 := tendsto_nhds_unique hVtop h1
    have e2 := tendsto_nhds_unique hVbot h2
    linarith

end ReactionDiffusionLib.LV
