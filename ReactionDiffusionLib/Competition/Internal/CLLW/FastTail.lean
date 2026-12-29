/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReactionDiffusionLib.Competition.Internal.CLLW.TailDichotomy
import ReactionDiffusionLib.Competition.Internal.CLLW.SlowShiftNotMinimal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fast tail of a pushed minimal Lotka–Volterra wave

Note "`c_LLW < 2`", Proposition 3.2: if `c > c_L = 2√(1 − a)` is a lower bound of the speeds of
monotone waves and carries a monotone wave `(U, V)`, then `U'/U → −λ₊(c)` at `+∞`. By the tail
dichotomy (Lemma 3.7) the limit is `−λ₋(c)` or `−λ₊(c)`; in the first case Proposition 3.9 gives a
monotone wave at a speed in `(c − ε₀, c)`, below `c`.

Also: a positive `U` with `U'/U → L < −ν` satisfies `U(ξ)e^{νξ} → 0` (used in Theorem 3.4).

## Main statements

* `ReactionDiffusionLib.Competition.Internal.minimal_lvWave_fast_tail_aux`
* `ReactionDiffusionLib.Competition.Internal.tendsto_mul_exp_zero_of_logDeriv`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Filter Topology Set

/-- **Note, Proposition 3.2 (fast tail of a pushed minimal wave).** Internal version, with the
type of the frozen statement, shared by the providers of Proposition 3.2 and Theorem 3.4. -/
theorem minimal_lvWave_fast_tail_aux {d r a b c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d)
    (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hpushed : 2 * Real.sqrt (1 - a) < c)
    (hmin : ∀ (c' : ℝ) (U' V' : ℝ → ℝ), 0 < c' → IsLVTravelingWave d r a b c' U' V' →
      Antitone U' → Monotone V' → (∀ ξ, 0 ≤ U' ξ ∧ U' ξ ≤ lvUStar a b) →
      (∀ ξ, lvVStar a b ≤ V' ξ ∧ V' ξ ≤ 1) → c ≤ c')
    (hw : IsLVTravelingWave d r a b c U V) (hU : Antitone U) (hV : Monotone V)
    (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) (hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1) :
    Tendsto (fun ξ ↦ deriv U ξ / U ξ) atTop
      (𝓝 (-((c + Real.sqrt (c ^ 2 - 4 * (1 - a))) / 2))) := by
  rcases lvWave_tail_dichotomy ha₀ ha₁ hb₀ hpushed hw hUb hVb with hslow | hfast
  · exfalso
    obtain ⟨ε₀, hε₀, hε₀c, hall⟩ :=
      slowShift_not_minimal hd hr ha₀ ha₁ hb₀ hpushed hw hU hV hUb hVb hslow
    obtain ⟨U', V', hw', hU', hV', hUb', hVb'⟩ := hall (c - ε₀ / 2) (by linarith) (by linarith)
    have := hmin (c - ε₀ / 2) U' V' (by linarith) hw' hU' hV' hUb' hVb'
    linarith
  · exact hfast

/-- A positive differentiable `U` with `U'/U → L` and `L < −ν` satisfies `U(ξ)e^{νξ} → 0`. -/
theorem tendsto_mul_exp_zero_of_logDeriv {U : ℝ → ℝ} {L ν : ℝ} (hUd : Differentiable ℝ U)
    (hpos : ∀ ξ, 0 < U ξ) (hL : Tendsto (fun ξ ↦ deriv U ξ / U ξ) atTop (𝓝 L))
    (hLν : L < -ν) :
    Tendsto (fun ξ ↦ U ξ * Real.exp (ν * ξ)) atTop (𝓝 0) := by
  set δ := (-ν - L) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (by linarith : L < -ν - δ)))
  set f : ℝ → ℝ := fun ξ ↦ U ξ * Real.exp ((ν + δ) * ξ) with hf
  have hfd : ∀ ξ, HasDerivAt f
      ((deriv U ξ + (ν + δ) * U ξ) * Real.exp ((ν + δ) * ξ)) ξ := by
    intro ξ
    have h1 := (hUd ξ).hasDerivAt
    have h2 := ((hasDerivAt_id ξ).const_mul (ν + δ)).exp
    exact (h1.mul h2).congr_deriv (by simp only [id]; ring)
  have hanti : AntitoneOn f (Ici ξ₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici ξ₀)
      (fun x _ ↦ (hfd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hfd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hfd x).deriv]
    have hq := hξ₀ x (le_of_lt hx)
    have hUx := hpos x
    rw [div_lt_iff₀ hUx] at hq
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le
  have hlim : Tendsto (fun ξ ↦ f ξ₀ * Real.exp (-δ * ξ)) atTop (𝓝 (f ξ₀ * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -δ < 0))).const_mul _
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun ξ ↦ (mul_pos (hpos ξ) (Real.exp_pos _)).le) ?_
  filter_upwards [eventually_ge_atTop ξ₀] with ξ hξ
  have hle := hanti self_mem_Ici hξ hξ
  have heq : U ξ * Real.exp (ν * ξ) = f ξ * Real.exp (-δ * ξ) := by
    rw [hf]; simp only
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [heq]
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

end ReactionDiffusionLib.Competition.Internal

end
