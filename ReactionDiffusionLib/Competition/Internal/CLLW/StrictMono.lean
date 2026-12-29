/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
import ReactionDiffusionLib.Competition.Internal.Wave.MonotoneProfileWave
import ReactionDiffusionLib.Competition.Internal.Wave.WholeLineLimit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strict monotonicity of monotone Lotka–Volterra waves

K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Lemma 3.6: a monotone solution of the wave
system with `0 ≤ U ≤ u⋆` and `v⋆ ≤ V ≤ 1` has `U' < 0 < V'` on `ℝ`.

Proof. `y = −U'` and `z = V'` are nonnegative and, by differentiating the equations,
`y'' + cy' − Ky ≤ 0`, `z'' + (c/d)z' − K'z ≤ 0` for constants `K, K' ≥ 0`. By the strong
maximum principle `Wave.eq_zero_of_nonneg_of_supersolution`, `y ≡ 0` or `y > 0`. If `y ≡ 0`, `U`
is constant, against `U(−∞) = u⋆ > 0 = U(+∞)`; likewise for `z`, since `v⋆ < 1`.
The hypothesis `c > 0` of the note is not used.

## Main statements

* `ReactionDiffusionLib.Competition.Internal.lvWave_deriv_strict_of_monotone`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Filter Topology

/-- Dichotomy from the strong maximum principle: a nonnegative `y` with `y'' + cy' ≤ Ky`
(`K ≥ 0`) is identically zero or positive everywhere. -/
private theorem eq_zero_or_pos_of_ode_supersolution {y y₁ y₂ : ℝ → ℝ} {c K : ℝ} (hK : 0 ≤ K)
    (hy : ∀ x, HasDerivAt y (y₁ x) x) (hy₁ : ∀ x, HasDerivAt y₁ (y₂ x) x)
    (hineq : ∀ x, y₂ x + c * y₁ x ≤ K * y x) (hnn : ∀ x, 0 ≤ y x) :
    (∀ x, y x = 0) ∨ ∀ x, 0 < y x := by
  by_cases h : ∃ x₀, y x₀ = 0
  · obtain ⟨x₀, h0⟩ := h
    exact Or.inl (Wave.eq_zero_of_nonneg_of_supersolution (p := c) (q := fun _ ↦ -K) (Kq := K)
      hy hy₁ (fun x ↦ by linarith [hineq x]) (fun _ ↦ by rw [abs_neg, abs_of_nonneg hK]) hnn h0)
  · exact Or.inr fun x ↦ lt_of_le_of_ne (hnn x) fun hx ↦ h ⟨x, hx.symm⟩

/-- A function with a derivative everywhere, with different limits at `−∞` and `+∞`, does not
have identically zero derivative. -/
private theorem not_forall_deriv_eq_zero_of_tendsto {f : ℝ → ℝ} {p q : ℝ} (hpq : p ≠ q)
    (hf : Differentiable ℝ f) (hbot : Tendsto f atBot (𝓝 p)) (htop : Tendsto f atTop (𝓝 q)) :
    ¬ ∀ x, deriv f x = 0 := by
  intro h0
  have hfe : f = fun _ ↦ f 0 := funext fun x ↦ is_const_of_deriv_eq_zero hf h0 x 0
  rw [hfe] at hbot htop
  exact hpq ((tendsto_const_nhds_iff.1 hbot).symm.trans (tendsto_const_nhds_iff.1 htop))

/-- **Note, Lemma 3.6 (strict monotonicity).** A monotone solution `(U, V)` of the wave system
(`U` nonincreasing, `V` nondecreasing) with `0 ≤ U ≤ u⋆` and `v⋆ ≤ V ≤ 1` has `U' < 0 < V'`
on `ℝ`. (The note assumes `c > 0`; the proof does not use it.) -/
theorem lvWave_deriv_strict_of_monotone {d r a b c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d)
    (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hw : IsLVTravelingWave d r a b c U V) (hU : Antitone U) (hV : Monotone V)
    (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) (hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1) :
    ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨hU2, hV2, hodeU, hodeV, hUbot, hVbot, hUtop, hVtop⟩ := hw
  obtain ⟨hustar, -, hvstar, hvstar1, -⟩ := Wave.lvStar_bounds ha₀ ha₁ hb₀
  set us := lvUStar a b with hus
  have hU1 : ContDiff ℝ 1 (deriv U) := (show ContDiff ℝ (1 + 1) U from hU2).deriv'
  have hV1 : ContDiff ℝ 1 (deriv V) := (show ContDiff ℝ (1 + 1) V from hV2).deriv'
  have hUd : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hVd : Differentiable ℝ V := hV2.differentiable (by norm_num)
  have hdU : ∀ x, HasDerivAt U (deriv U x) x := fun x ↦ (hUd x).hasDerivAt
  have hdV : ∀ x, HasDerivAt V (deriv V x) x := fun x ↦ (hVd x).hasDerivAt
  have hddU : ∀ x, HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x ↦
    ((hU1.differentiable one_ne_zero) x).hasDerivAt
  have hddV : ∀ x, HasDerivAt (deriv V) (deriv (deriv V) x) x := fun x ↦
    ((hV1.differentiable one_ne_zero) x).hasDerivAt
  have hU' : ∀ x, deriv U x ≤ 0 := fun _ ↦ hU.deriv_nonpos
  have hV' : ∀ x, 0 ≤ deriv V x := fun _ ↦ hV.deriv_nonneg
  -- `y = −U'`
  have hUeq : (fun x ↦ -deriv (deriv U) x) =
      fun x ↦ c * deriv U x + U x * (1 - U x - a * V x) := by
    funext x; linarith [hodeU x]
  have hy₁ : ∀ x, HasDerivAt (fun x ↦ -deriv (deriv U) x)
      (c * deriv (deriv U) x +
        (deriv U x * (1 - U x - a * V x) + U x * (0 - deriv U x - a * deriv V x))) x := by
    intro x
    rw [hUeq]
    exact ((hddU x).const_mul c).add
      ((hdU x).mul (((hasDerivAt_const x (1 : ℝ)).sub (hdU x)).sub ((hdV x).const_mul a)))
  have hyU := eq_zero_or_pos_of_ode_supersolution (y := fun x ↦ -deriv U x) (c := c)
    (K := 2 * us + a) (by positivity) (fun x ↦ (hddU x).neg) hy₁ (fun x ↦ by
      have h1 : 0 ≤ 1 + 2 * us + a - 2 * U x - a * V x := by
        nlinarith [mul_le_mul_of_nonneg_left (hVb x).2 ha₀.le, (hUb x).2]
      have h2 := mul_nonpos_of_nonpos_of_nonneg (hU' x) h1
      have h3 : 0 ≤ a * U x * deriv V x := mul_nonneg (mul_nonneg ha₀.le (hUb x).1) (hV' x)
      nlinarith) (fun x ↦ neg_nonneg.2 (hU' x))
  -- `z = V'`
  have hVeq : deriv (deriv V) =
      fun x ↦ -(c * deriv V x + r * V x * (1 - V x - b * U x)) / d := by
    funext x
    rw [eq_div_iff hd.ne']
    linear_combination hodeV x
  set K' := r * (2 + b * us) / d with hK'
  have hz₁ : ∀ x, HasDerivAt (deriv (deriv V))
      (-(c * deriv (deriv V) x + (r * deriv V x * (1 - V x - b * U x) +
        r * V x * (0 - deriv V x - b * deriv U x))) / d) x := by
    intro x
    have h := ((((hddV x).const_mul c).add (((hdV x).const_mul r).mul
      (((hasDerivAt_const x (1 : ℝ)).sub (hdV x)).sub ((hdU x).const_mul b)))).neg).div_const d
    have h' : HasDerivAt (fun x ↦ -(c * deriv V x + r * V x * (1 - V x - b * U x)) / d)
        (-(c * deriv (deriv V) x + (r * deriv V x * (1 - V x - b * U x) +
          r * V x * (0 - deriv V x - b * deriv U x))) / d) x := h
    exact h'.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ congrFun hVeq y)
  have hzV := eq_zero_or_pos_of_ode_supersolution (y := deriv V) (c := c / d) (K := K')
    (by positivity) hddV hz₁ (fun x ↦ by
      have key : -(c * deriv (deriv V) x + (r * deriv V x * (1 - V x - b * U x) +
          r * V x * (0 - deriv V x - b * deriv U x))) / d + c / d * deriv (deriv V) x -
          K' * deriv V x =
          r * (deriv V x * (2 * V x + b * U x - 3 - b * us) + b * V x * deriv U x) / d := by
        rw [hK']
        field_simp
        ring
      have h1 : 2 * V x + b * U x - 3 - b * us ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left (hUb x).2 hb₀.le, (hVb x).2]
      have h2 := mul_nonpos_of_nonneg_of_nonpos (hV' x) h1
      have h3 : b * V x * deriv U x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb₀.le (hvstar.trans (hVb x).1)) (hU' x)
      have h4 : r * (deriv V x * (2 * V x + b * U x - 3 - b * us) + b * V x * deriv U x) / d
          ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith)) hd.le
      linarith) hV'
  intro ξ
  constructor
  · rcases hyU with h | h
    · exact absurd (fun x ↦ neg_eq_zero.1 (h x))
        (not_forall_deriv_eq_zero_of_tendsto hustar.ne' hUd hUbot hUtop)
    · linarith [h ξ]
  · rcases hzV with h | h
    · exact absurd h (not_forall_deriv_eq_zero_of_tendsto hvstar1.ne hVd hVbot hVtop)
    · exact h ξ

end ReactionDiffusionLib.Competition.Internal

end
