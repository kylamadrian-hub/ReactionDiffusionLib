/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.WaveCompactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# No solution of the wave system on a half-line vanishes at the end point when `c ≥ 2`

Let `(U, V)` solve the Lotka–Volterra wave system `U'' + c U' + U(1 − U − aV) = 0`,
`d V'' + c V' + r V(1 − V − bU) = 0` on `(−∞, 0]` with `0 ≤ U, V ≤ 1` and `(U, V)(0) = (0, 1)`.
If `c ≥ 2`, then `(U, V) ≡ (0, 1)`.

Indeed `ρ = U eˣ` satisfies `ρ'' + (c − 2) ρ' = ρ (U + aV + c − 2) ≥ 0`, so that
`e^{(c − 2)x} ρ'(x) ≤ ρ'(0) = U'(0)` for `x ≤ 0`; if `U'(0) < 0`, then `ρ' ≤ U'(0)` and
`U(x) ≥ ρ(x) ≥ |U'(0)| |x|`, which is not bounded. Hence `U(0) = U'(0) = 0` and `U ≡ 0`. Then
`W = 1 − V ≥ 0` satisfies `W'' + (c/d) W' = (rV/d) W ≥ 0`, `W(0) = 0`, and the same two steps
give `W ≡ 0`.

## Main statements

* `eq_zero_of_linear_ode_Iic`: uniqueness for `y'' + p y' + q y = 0` backwards from `0`.
* `deriv_eq_zero_of_nonneg_of_bounded_Iic`: a bounded nonnegative solution of
  `y'' + p y' = m y`, `p, m ≥ 0`, on `(−∞, 0]` with `y(0) = 0` has `y'(0) = 0`.
* `eq_zero_and_eq_one_of_boundary`: the statement above.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- A function which is continuous on `(−∞, 0]` and has a nonnegative derivative on `(−∞, 0)`
is at most its value at `0`. -/
private theorem le_of_hasDerivAt_nonneg_Iic {f f' : ℝ → ℝ}
    (hf : ∀ x < 0, HasDerivAt f (f' x) x) (hfc : ContinuousOn f (Iic 0))
    (hf' : ∀ x < 0, 0 ≤ f' x) {x : ℝ} (hx : x ≤ 0) : f x ≤ f 0 := by
  have hmono : MonotoneOn f (Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hfc ?_ ?_
    · rw [interior_Iic]
      exact fun y hy => (hf y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Iic]
      intro y hy
      rw [(hf y hy).deriv]
      exact hf' y hy
  exact hmono hx (mem_Iic.2 le_rfl) hx

/-- **Uniqueness backwards from `0`** for `y' = z`, `z' = −pz − qy`, `q` bounded. -/
theorem eq_zero_of_linear_ode_Iic {p Kq : ℝ} {y z q : ℝ → ℝ}
    (hy : ∀ x < 0, HasDerivAt y (z x) x)
    (hz : ∀ x < 0, HasDerivAt z (-(p * z x) - q x * y x) x)
    (hyc : ContinuousOn y (Iic 0)) (hzc : ContinuousOn z (Iic 0))
    (hq : ∀ x < 0, |q x| ≤ Kq) (hy0 : y 0 = 0) (hz0 : z 0 = 0) :
    ∀ x ≤ 0, y x = 0 ∧ z x = 0 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + Kq + 2 * |p| := ⟨_, rfl⟩
  intro x hx
  have hmain := le_of_hasDerivAt_nonneg_Iic
    (f := fun x => (y x * y x + z x * z x) * Real.exp (K * x))
    (f' := fun x => (2 * y x * z x + 2 * z x * (-(p * z x) - q x * y x) +
      K * (y x * y x + z x * z x)) * Real.exp (K * x)) ?_ ?_ ?_ hx
  · simp only [hy0, hz0, mul_zero, add_zero, zero_mul] at hmain
    have he := Real.exp_pos (K * x)
    have h1 : y x * y x + z x * z x ≤ 0 := by
      by_contra h
      exact absurd hmain (not_le.2 (mul_pos (not_le.1 h) he))
    constructor <;> nlinarith [mul_self_nonneg (y x), mul_self_nonneg (z x)]
  · intro t ht
    have h1 := ((hy t ht).mul (hy t ht)).add ((hz t ht).mul (hz t ht))
    have h2 : HasDerivAt (fun x => Real.exp (K * x)) (Real.exp (K * t) * K) t := by
      simpa using ((hasDerivAt_id t).const_mul K).exp
    convert h1.mul h2 using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · have hexp : Continuous fun x : ℝ => Real.exp (K * x) := by fun_prop
    exact ((hyc.mul hyc).add (hzc.mul hzc)).mul hexp.continuousOn
  · intro t ht
    refine mul_nonneg ?_ (Real.exp_pos _).le
    obtain ⟨hq1, hq2⟩ := abs_le.1 (hq t ht)
    have a1 : -(y t * y t + z t * z t) ≤ 2 * y t * z t := by
      nlinarith [mul_self_nonneg (y t + z t)]
    have a2 : 2 * q t * y t * z t ≤ Kq * (y t * y t + z t * z t) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hq2) (mul_self_nonneg (y t + z t)),
        mul_nonneg (by linarith : 0 ≤ Kq + q t) (mul_self_nonneg (y t - z t))]
    have a3 : 2 * p * (z t * z t) ≤ 2 * |p| * (y t * y t + z t * z t) := by
      nlinarith [le_abs_self p, abs_nonneg p, mul_self_nonneg (y t), mul_self_nonneg (z t),
        mul_nonneg (abs_nonneg p) (mul_self_nonneg (y t)),
        mul_nonneg (sub_nonneg.2 (le_abs_self p)) (mul_self_nonneg (z t))]
    rw [hK]
    nlinarith

/-- **The slope at the end point.** `y ≥ 0` bounded, `y' = z`, `z' = −pz + my`, `p, m ≥ 0`,
`y(0) = 0` imply `z(0) = 0`. -/
theorem deriv_eq_zero_of_nonneg_of_bounded_Iic {p B : ℝ} (hp : 0 ≤ p) {y z m : ℝ → ℝ}
    (hy : ∀ x < 0, HasDerivAt y (z x) x)
    (hz : ∀ x < 0, HasDerivAt z (-(p * z x) + m x * y x) x)
    (hyc : ContinuousOn y (Iic 0)) (hzc : ContinuousOn z (Iic 0))
    (hm : ∀ x < 0, 0 ≤ m x) (hy0 : ∀ x ≤ 0, 0 ≤ y x) (hyB : ∀ x ≤ 0, y x ≤ B)
    (hy00 : y 0 = 0) : z 0 = 0 := by
  have hE : ∀ x ≤ 0, Real.exp (p * x) * z x ≤ z 0 := by
    intro x hx
    have h := le_of_hasDerivAt_nonneg_Iic (f := fun x => Real.exp (p * x) * z x)
      (f' := fun x => Real.exp (p * x) * (m x * y x)) ?_ ?_ ?_ hx
    · simpa using h
    · intro t ht
      have h2 : HasDerivAt (fun x => Real.exp (p * x)) (Real.exp (p * t) * p) t := by
        simpa using ((hasDerivAt_id t).const_mul p).exp
      convert h2.mul (hz t ht) using 1
      ring
    · have hexp : Continuous fun x : ℝ => Real.exp (p * x) := by fun_prop
      exact hexp.continuousOn.mul hzc
    · exact fun t ht => mul_nonneg (Real.exp_pos _).le (mul_nonneg (hm t ht) (hy0 t ht.le))
  rcases lt_trichotomy (z 0) 0 with hneg | h0 | hpos
  · exfalso
    have hz' : ∀ x ≤ 0, z x ≤ z 0 := by
      intro x hx
      have he := Real.exp_pos (p * x)
      have he1 : Real.exp (p * x) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hp hx)
      have h1 : z 0 ≤ Real.exp (p * x) * z 0 := by nlinarith
      exact le_of_mul_le_mul_left ((hE x hx).trans h1) he
    have hlin : ∀ x ≤ 0, z 0 * x ≤ y x := by
      intro x hx
      have h := le_of_hasDerivAt_nonneg_Iic (f := fun x => z 0 * x - y x)
        (f' := fun x => z 0 - z x) ?_ ?_ ?_ hx
      · simp only [mul_zero, hy00, sub_zero] at h
        linarith
      · intro t ht
        convert ((hasDerivAt_id t).const_mul (z 0)).sub (hy t ht) using 1
        · rfl
        · ring
      · have hlin : Continuous fun x : ℝ => z 0 * x := by fun_prop
        exact hlin.continuousOn.sub hyc
      · exact fun t ht => sub_nonneg.2 (hz' t ht.le)
    have hB : 0 ≤ B := (hy0 0 le_rfl).trans (hyB 0 le_rfl)
    have hx : (B + 1) / z 0 ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
    have h1 := hlin _ hx
    have h2 := hyB _ hx
    rw [mul_div_cancel₀ _ hneg.ne] at h1
    linarith
  · exact h0
  · exfalso
    obtain ⟨δ, hδ, hδz⟩ := Metric.continuousWithinAt_iff.1 (hzc 0 (mem_Iic.2 le_rfl)) (z 0) hpos
    have hzpos : ∀ x ∈ Ioo (-(δ / 2)) 0, 0 < z x := by
      intro x hx
      have h := hδz (show x ∈ Iic 0 from hx.2.le) (by
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hx.1, hx.2])
      rw [Real.dist_eq, abs_lt] at h
      linarith [h.1]
    have hmono : StrictMonoOn y (Icc (-(δ / 2)) 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hyc.mono fun x hx => hx.2) ?_
      rw [interior_Icc]
      intro x hx
      rw [(hy x hx.2).deriv]
      exact hzpos x hx
    have h1 := hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (show -(δ / 2) < 0 by linarith)
    have h2 := hy0 (-(δ / 2)) (by linarith)
    linarith

/-- **No solution on a half-line vanishes at the end point when `c ≥ 2`.** -/
theorem eq_zero_and_eq_one_of_boundary {d r a b c : ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 ≤ a) (hc : 2 ≤ c) {U P V Q : ℝ → ℝ} (hsol : IsLVSolOn d r a b c (Iio 0) U P V Q)
    (hUc : Continuous U) (hPc : Continuous P) (hVc : Continuous V) (hQc : Continuous Q)
    (hU : ∀ x ≤ 0, 0 ≤ U x ∧ U x ≤ 1) (hV : ∀ x ≤ 0, 0 ≤ V x ∧ V x ≤ 1)
    (hU0 : U 0 = 0) (hV0 : V 0 = 1) : ∀ x ≤ 0, U x = 0 ∧ V x = 1 := by
  -- Step 1: `P(0) = 0`, with `ρ = U eˣ`
  have hP0 : P 0 = 0 := by
    have h := deriv_eq_zero_of_nonneg_of_bounded_Iic (p := c - 2) (B := 1) (by linarith)
      (y := fun x => U x * Real.exp x) (z := fun x => (P x + U x) * Real.exp x)
      (m := fun x => U x + a * V x + (c - 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [hU0] using h
    · intro x hx
      convert (hsol x hx).1.mul (Real.hasDerivAt_exp x) using 1
      ring
    · intro x hx
      convert ((hsol x hx).2.1.add (hsol x hx).1).mul (Real.hasDerivAt_exp x) using 1
      simp only [Pi.add_apply]
      ring
    · exact (hUc.mul Real.continuous_exp).continuousOn
    · exact ((hPc.add hUc).mul Real.continuous_exp).continuousOn
    · intro x hx
      have h1 := (hU x hx.le).1
      have h2 := mul_nonneg ha₀ (hV x hx.le).1
      linarith
    · exact fun x hx => mul_nonneg (hU x hx).1 (Real.exp_pos x).le
    · exact fun x hx => (mul_le_mul (hU x hx).2 (Real.exp_le_one_iff.2 hx)
        (Real.exp_pos x).le zero_le_one).trans (by norm_num)
    · simp [hU0]
  -- Step 2: `U = 0` on `(−∞, 0]`
  have hUP := eq_zero_of_linear_ode_Iic (p := c) (Kq := 1 + a) (y := U) (z := P)
    (q := fun x => 1 - U x - a * V x) (fun x hx => (hsol x hx).1)
    (fun x hx => by
      convert (hsol x hx).2.1 using 1
      ring) hUc.continuousOn hPc.continuousOn (fun x hx => by
      obtain ⟨h1, h2⟩ := hU x hx.le
      have h3 := mul_nonneg ha₀ (hV x hx.le).1
      have h4 := mul_le_mul_of_nonneg_left (hV x hx.le).2 ha₀
      rw [abs_le]
      constructor <;> linarith) hU0 hP0
  -- Step 3: `Q(0) = 0`, with `W = 1 − V`
  have hW : ∀ x < 0, HasDerivAt (fun x => -Q x)
      (-(c / d * -Q x) + r * V x / d * (1 - V x)) x := by
    intro x hx
    convert (hsol x hx).2.2.2.neg using 1
    rw [(hUP x hx.le).1]
    field_simp
    ring
  have hWd : ∀ x < 0, HasDerivAt (fun x => 1 - V x) (-Q x) x := fun x hx =>
    (hsol x hx).2.2.1.const_sub 1
  have hWc : ContinuousOn (fun x => 1 - V x) (Iic 0) := (continuous_const.sub hVc).continuousOn
  have hQ0 : -Q 0 = 0 :=
    deriv_eq_zero_of_nonneg_of_bounded_Iic (p := c / d) (B := 1)
      (div_nonneg (by linarith) hd.le) (y := fun x => 1 - V x) (z := fun x => -Q x)
      (m := fun x => r * V x / d) hWd hW hWc hQc.neg.continuousOn
      (fun x hx => div_nonneg (mul_nonneg hr.le (hV x hx.le).1) hd.le)
      (fun x hx => by linarith [(hV x hx).2]) (fun x hx => by linarith [(hV x hx).1])
      (by simp [hV0])
  -- Step 4: `V = 1` on `(−∞, 0]`
  have hWQ := eq_zero_of_linear_ode_Iic (p := c / d) (Kq := r / d) (y := fun x => 1 - V x)
    (z := fun x => -Q x) (q := fun x => -(r * V x / d)) hWd
    (fun x hx => by
      convert hW x hx using 1
      ring) hWc hQc.neg.continuousOn (fun x hx => by
      obtain ⟨h1, h2⟩ := hV x hx.le
      rw [abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hr.le h1) hd.le)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hr.le h2) hd.le)
    (by simp [hV0]) hQ0
  intro x hx
  exact ⟨(hUP x hx).1, by linarith [(hWQ x hx).1]⟩

end ReactionDiffusionLib.Competition.Internal.Wave

end
