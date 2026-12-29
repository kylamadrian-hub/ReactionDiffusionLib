/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReactionDiffusionLib.Competition.Internal.CLLW.RiccatiDichotomy
import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Tail dichotomy for Lotka–Volterra traveling waves

For a traveling wave `(U, V)` of the Lotka–Volterra competition system with `0 ≤ U ≤ u⋆` and
`v⋆ ≤ V ≤ 1`, the first component is positive, and, if `c > c_L = 2√(1 − a)`, the quotient
`U'/U` converges to `−λ₋(c)` or to `−λ₊(c)` as `ξ → ∞`, with
`λ±(c) = (c ± √(c² − 4(1 − a)))/2`.

Positivity (Step 1 of the proof of Lemma 3.3 of the note): `U ≥ 0` solves the linear equation
`U'' + cU' + qU = 0` with `q = 1 − U − aV` continuous, so a zero of `U` is a zero of `U'`, and
uniqueness for the linear ODE (`ReactionDiffusionLib.ODE.pos_of_linear_ode`) gives `U ≡ 0`,
which contradicts `U(−∞) = u⋆ > 0`.

Tail (Lemma 3.7): `ℓ = U'/U` solves `ℓ' = −(ℓ + λ₋)(ℓ + λ₊) + U − a(1 − V)`, and the last term
tends to `0`; apply `riccati_dichotomy`.

## Main statements

* `ReactionDiffusionLib.Competition.Internal.lvWave_U_pos`
* `ReactionDiffusionLib.Competition.Internal.lvWave_tail_dichotomy`

## References

* K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Lemma 3.3 (Step 1) and Lemma 3.7.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open ReactionDiffusionLib Filter Topology Set

/-- **Positivity of the first component.** A traveling wave with `0 ≤ U ≤ u⋆` has `U > 0`
on `ℝ`. -/
theorem lvWave_U_pos {d r a b c : ℝ} {U V : ℝ → ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hw : IsLVTravelingWave d r a b c U V)
    (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) : ∀ ξ, 0 < U ξ := by
  obtain ⟨hU2, hV2, hode, -, hUbot, -, -, -⟩ := hw
  have hustar : 0 < lvUStar a b := by
    unfold lvUStar
    split_ifs with h
    · exact one_pos
    · replace h := not_le.mp h
      have : a * b < 1 := by nlinarith
      exact div_pos (by linarith) (by linarith)
  have hU1 : ContDiff ℝ 1 (deriv U) := (show ContDiff ℝ (1 + 1) U from hU2).deriv'
  have hdU : ∀ x, HasDerivAt U (deriv U x) x := fun x ↦
    ((hU2.differentiable (by norm_num)) x).hasDerivAt
  have hddU : ∀ x, HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x ↦
    ((hU1.differentiable one_ne_zero) x).hasDerivAt
  have hq : Continuous (fun x ↦ 1 - U x - a * V x) :=
    (continuous_const.sub hU2.continuous).sub (continuous_const.mul hV2.continuous)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, 0 < U x₀ := (hUbot.eventually (lt_mem_nhds hustar)).exists
  exact ReactionDiffusionLib.ODE.pos_of_linear_ode (c := c) hq hdU hddU
    (fun x ↦ by linear_combination hode x) (fun x ↦ (hUb x).1) ⟨x₀, hx₀.ne'⟩

/-- **Note, Lemma 3.7 (tail dichotomy).** Let `c > c_L = 2√(1 − a)` and let `(U, V)` be a
traveling wave of speed `c` with `0 ≤ U ≤ u⋆` and `v⋆ ≤ V ≤ 1`. Then `U'(ξ)/U(ξ)` converges as
`ξ → ∞`, to `−λ₋(c)` or to `−λ₊(c)`, where `λ±(c) = (c ± √(c² − 4(1 − a)))/2`. -/
theorem lvWave_tail_dichotomy {d r a b c : ℝ} {U V : ℝ → ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (_hb₀ : 0 < b) (hc : 2 * Real.sqrt (1 - a) < c)
    (hw : IsLVTravelingWave d r a b c U V)
    (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) (_hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1) :
    Tendsto (fun ξ ↦ deriv U ξ / U ξ) atTop
        (𝓝 (-((c - Real.sqrt (c ^ 2 - 4 * (1 - a))) / 2))) ∨
      Tendsto (fun ξ ↦ deriv U ξ / U ξ) atTop
        (𝓝 (-((c + Real.sqrt (c ^ 2 - 4 * (1 - a))) / 2))) := by
  have hpos := lvWave_U_pos ha₀ ha₁ hw hUb
  obtain ⟨hU2, -, hode, -, -, -, hUtop, hVtop⟩ := hw
  set s := Real.sqrt (c ^ 2 - 4 * (1 - a)) with hs_def
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hdisc : 0 < c ^ 2 - 4 * (1 - a) := by
    have h := (Real.sqrt_lt' (x := 1 - a) (by linarith : (0 : ℝ) < c / 2)).1 (by linarith)
    nlinarith
  have hs0 : 0 < s := Real.sqrt_pos.2 hdisc
  have hss : s ^ 2 = c ^ 2 - 4 * (1 - a) := Real.sq_sqrt hdisc.le
  have hU1 : ContDiff ℝ 1 (deriv U) := (show ContDiff ℝ (1 + 1) U from hU2).deriv'
  have hdU : ∀ x, HasDerivAt U (deriv U x) x := fun x ↦
    ((hU2.differentiable (by norm_num)) x).hasDerivAt
  have hddU : ∀ x, HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x ↦
    ((hU1.differentiable one_ne_zero) x).hasDerivAt
  set α := -((c - s) / 2)
  set β := -((c + s) / 2)
  have hαβ : β < α := by
    change -((c + s) / 2) < -((c - s) / 2); linarith
  have hd : ∀ x, (0 : ℝ) ≤ x → HasDerivAt (fun ξ ↦ deriv U ξ / U ξ)
      (-(deriv U x / U x - α) * (deriv U x / U x - β) + (U x - a * (1 - V x))) x := by
    intro x _
    have hne : U x ≠ 0 := (hpos x).ne'
    refine (HasDerivAt.div (hddU x) (hdU x) hne).congr_deriv ?_
    have hq : deriv (deriv U) x = -c * deriv U x - U x * (1 - U x - a * V x) := by
      linear_combination hode x
    have h1 : (deriv (deriv U) x * U x - deriv U x * deriv U x) / U x ^ 2 =
        deriv (deriv U) x / U x - (deriv U x / U x) ^ 2 := by
      field_simp
    have h2 : deriv (deriv U) x / U x = -c * (deriv U x / U x) - (1 - U x - a * V x) := by
      rw [hq]; field_simp
    rw [h1, h2]
    linear_combination (-1 / 4 : ℝ) * hss
  have hg : Tendsto (fun x ↦ U x - a * (1 - V x)) atTop (𝓝 0) := by
    have := hUtop.sub ((tendsto_const_nhds (x := (1 : ℝ))).sub hVtop |>.const_mul a)
    simpa using this
  exact riccati_dichotomy hαβ hd hg

end ReactionDiffusionLib.Competition.Internal

end
