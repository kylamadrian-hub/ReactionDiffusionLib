/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Provider of the note's Lemma 3.3 (waves of speed `c ≥ 2` are not thin)

Registered in `frozen-manifest.json` as the provider of the frozen theorem
`ReactionDiffusionLib.Competition.lvWave_not_thin_of_two_le`; it exports
`ReactionDiffusionLib.Proof.lvWave_not_thin_of_two_le` with exactly the type of that statement.

Proof (Remark 3.5 of the note). Let `ν = (c − √(c² − 4))/2`, so `ν(c − ν) = 1`. The function
`w(ξ) = e^{(c−ν)ξ}(U' + νU)` has `w' = e^{(c−ν)ξ}(U'' + cU' + U) = e^{(c−ν)ξ}U(U + aV) ≥ 0`, so
`w` is nondecreasing. If `w(ξ₁) < 0`, then `U' ≤ w(ξ₁)e^{−(c−ν)ξ₁} < 0` on `(−∞, ξ₁]`, which
contradicts the boundedness of `U`. Hence `U' + νU ≥ 0`, so `U(ξ)e^{νξ}` is nondecreasing; it is
positive somewhere since `U(−∞) = u⋆ > 0`, so it does not tend to `0`.

## References

* K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Lemma 3.3 and Remark 3.5.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter Topology Set

/-- **Note, Lemma 3.3** (provider): a monotone LV wave of speed `c ≥ 2` is not thin. -/
theorem lvWave_not_thin_of_two_le {d r a b c : ℝ} {U V : ℝ → ℝ} (_hd : 0 < d) (_hr : 0 < r)
    (ha₀ : 0 < a) (ha₁ : a < 1) (_hb₀ : 0 < b) (hc : 2 ≤ c)
    (hw : IsLVTravelingWave d r a b c U V) (_hU : Antitone U) (_hV : Monotone V)
    (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) (hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1) :
    ¬ Tendsto (fun ξ ↦ U ξ * Real.exp ((c - Real.sqrt (c ^ 2 - 4)) / 2 * ξ)) atTop (𝓝 0) := by
  obtain ⟨hU2, -, hode, -, hUbot, -, -, -⟩ := hw
  set s := Real.sqrt (c ^ 2 - 4) with hs_def
  set ν := (c - s) / 2 with hν_def
  have hc4 : 0 ≤ c ^ 2 - 4 := by nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = c ^ 2 - 4 := Real.sq_sqrt hc4
  have hsc : s ≤ c := by nlinarith
  have hν0 : 0 ≤ ν := by rw [hν_def]; linarith
  have hk : 0 < c - ν := by rw [hν_def]; linarith
  have hνk : ν * (c - ν) = 1 := by rw [hν_def]; nlinarith
  -- signs of the equilibria
  have hvstar : 0 ≤ lvVStar a b := by
    unfold lvVStar
    split_ifs with h
    · exact le_rfl
    · replace h := not_le.mp h
      have : a * b < 1 := by nlinarith
      exact div_nonneg (by linarith) (by linarith)
  have hustar : 0 < lvUStar a b := by
    unfold lvUStar
    split_ifs with h
    · exact one_pos
    · replace h := not_le.mp h
      have : a * b < 1 := by nlinarith
      exact div_pos (by linarith) (by linarith)
  -- differentiability of `U` and `U'`
  have hU1 : ContDiff ℝ 1 (deriv U) :=  (show ContDiff ℝ (1 + 1) U from hU2).deriv'
  have hdU : ∀ x, HasDerivAt U (deriv U x) x := fun x ↦
    ((hU2.differentiable (by norm_num)) x).hasDerivAt
  have hddU : ∀ x, HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x ↦
    ((hU1.differentiable one_ne_zero) x).hasDerivAt
  -- the function `w`
  set w : ℝ → ℝ := fun x ↦ Real.exp ((c - ν) * x) * (deriv U x + ν * U x) with hw_def
  have hwd : ∀ x, HasDerivAt w
      (Real.exp ((c - ν) * x) * (U x * (U x + a * V x))) x := by
    intro x
    have he : HasDerivAt (fun x ↦ Real.exp ((c - ν) * x))
        (Real.exp ((c - ν) * x) * (c - ν)) x := by
      simpa using ((hasDerivAt_id x).const_mul (c - ν)).exp
    have h := he.mul ((hddU x).add ((hdU x).const_mul ν))
    convert h using 1
    have h1 := hode x
    have h2 : U x * (U x + a * V x) =
        (deriv U x + ν * U x) * (c - ν) + (deriv (deriv U) x + ν * deriv U x) := by
      linear_combination (-1 : ℝ) * h1 + U x * hνk + U x / 2 * hss
    rw [h2, Pi.add_apply]; ring
  have hwmono : Monotone w := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hwd x).differentiableAt) (fun x ↦ ?_)
    rw [(hwd x).deriv]
    have h0 := (hUb x).1
    have h1 : 0 ≤ U x + a * V x := by nlinarith [(hVb x).1]
    positivity
  -- `w ≥ 0`
  have hwnn : ∀ x, 0 ≤ w x := by
    intro x
    by_contra hneg
    replace hneg := not_le.mp hneg
    set δ := -(w x * Real.exp (-((c - ν) * x))) with hδ
    have hδpos : 0 < δ := by
      rw [hδ]; have := Real.exp_pos (-((c - ν) * x)); nlinarith
    -- `U' ≤ -δ` on `(-∞, x]`
    have hU'le : ∀ y ≤ x, deriv U y ≤ -δ := by
      intro y hy
      have hwy : w y ≤ w x := hwmono hy
      have hey : Real.exp (-((c - ν) * x)) ≤ Real.exp (-((c - ν) * y)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hinv : Real.exp ((c - ν) * y) * Real.exp (-((c - ν) * y)) = 1 := by
        rw [← Real.exp_add]; simp
      have hb : deriv U y + ν * U y ≤ w x * Real.exp (-((c - ν) * y)) := by
        have : deriv U y + ν * U y = w y * Real.exp (-((c - ν) * y)) := by
          rw [hw_def]; simp only
          linear_combination (-(deriv U y + ν * U y)) * hinv
        rw [this]
        exact mul_le_mul_of_nonneg_right hwy (Real.exp_pos _).le
      have hνU : 0 ≤ ν * U y := mul_nonneg hν0 (hUb y).1
      have : w x * Real.exp (-((c - ν) * y)) ≤ w x * Real.exp (-((c - ν) * x)) :=
        mul_le_mul_of_nonpos_left hey hneg.le
      rw [hδ]; linarith
    -- `U + δ ·` is antitone on `(-∞, x]`
    have hd' : ∀ y, HasDerivAt (fun y ↦ U y + δ * y) (deriv U y + δ) y := fun y ↦ by
      have := (hdU y).add ((hasDerivAt_id' y).const_mul δ)
      rwa [mul_one] at this
    have hanti : AntitoneOn (fun y ↦ U y + δ * y) (Iic x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic x)
        (fun y _ ↦ (hd' y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd' y).differentiableAt.differentiableWithinAt) (fun y hy ↦ ?_)
      rw [(hd' y).deriv]
      rw [interior_Iic] at hy
      linarith [hU'le y (le_of_lt hy)]
    set y := x - (lvUStar a b + 1) / δ with hy_def
    have hyx : y ≤ x := by
      have : 0 < (lvUStar a b + 1) / δ := by positivity
      rw [hy_def]; linarith
    have hmono := hanti (mem_Iic.mpr hyx) (mem_Iic.mpr le_rfl) hyx
    simp only at hmono
    have hδy : δ * y = δ * x - (lvUStar a b + 1) := by
      rw [hy_def, mul_sub, mul_div_cancel₀ _ hδpos.ne']
    have := (hUb y).2
    have := (hUb x).1
    linarith
  -- `z = U e^{ν ·}` is nondecreasing
  have hzd : ∀ x, HasDerivAt (fun x ↦ U x * Real.exp (ν * x))
      (deriv U x * Real.exp (ν * x) + U x * (Real.exp (ν * x) * ν)) x := by
    intro x
    have he : HasDerivAt (fun x ↦ Real.exp (ν * x)) (Real.exp (ν * x) * ν) x := by
      simpa using ((hasDerivAt_id x).const_mul ν).exp
    exact (hdU x).mul he
  have hzmono : Monotone (fun x ↦ U x * Real.exp (ν * x)) := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hzd x).differentiableAt) (fun x ↦ ?_)
    rw [(hzd x).deriv]
    have h := hwnn x
    rw [hw_def] at h
    simp only at h
    have h' : 0 ≤ deriv U x + ν * U x := (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp h
    nlinarith [Real.exp_pos (ν * x)]
  -- a point where `U > 0`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, 0 < U x₀ := (hUbot.eventually (lt_mem_nhds hustar)).exists
  intro hlim
  have hpos : 0 < U x₀ * Real.exp (ν * x₀) := mul_pos hx₀ (Real.exp_pos _)
  have hev : ∀ᶠ x in atTop, U x * Real.exp (ν * x) < U x₀ * Real.exp (ν * x₀) :=
    hlim.eventually (gt_mem_nhds hpos)
  obtain ⟨x, hxlt, hx⟩ := (hev.and (eventually_ge_atTop x₀)).exists
  exact absurd (hzmono hx) (not_le.mpr hxlt)

end ReactionDiffusionLib.Proof

end
