/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A `C²` convex cut-off of quadratic growth (internal, Theorem 4.2.2(3))

`cutoffG r = ∫_0^r ∫_0^τ min(max(σ, 0), 1) dσ dτ`: of class `C²` with `cutoffG'' ≥ 0`,
`cutoffG = 0` on `(−∞, 0]`, `cutoffG > 0` on `(0, ∞)`, and `cutoffG r ≤ r² / 2` for `r ≥ 0`. With
`G(s) = cutoffG(s − m)` in the relative entropy of Lemma 4.3.1 this gives the comparison
`u ≤ m φ` (the quadratic growth is what an `L²` initial trace can control).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

open Set intervalIntegral

/-- The ramp `min(max(σ, 0), 1)`. -/
noncomputable def ramp (σ : ℝ) : ℝ := min (max σ 0) 1

/-- `∫_0^τ ramp`. -/
noncomputable def ramp1 (τ : ℝ) : ℝ := ∫ σ in (0 : ℝ)..τ, ramp σ

/-- **The cut-off** `∫_0^r ramp1`. -/
noncomputable def cutoffG (r : ℝ) : ℝ := ∫ τ in (0 : ℝ)..r, ramp1 τ

theorem continuous_ramp : Continuous ramp := by
  unfold ramp; fun_prop

theorem ramp_nonneg (σ : ℝ) : 0 ≤ ramp σ := le_min (le_max_right _ _) zero_le_one

theorem ramp_le_one (σ : ℝ) : ramp σ ≤ 1 := min_le_right _ _

theorem ramp_of_nonpos {σ : ℝ} (h : σ ≤ 0) : ramp σ = 0 := by
  simp [ramp, max_eq_right h]

theorem ramp_pos {σ : ℝ} (h : 0 < σ) : 0 < ramp σ := by
  simp only [ramp, max_eq_left h.le]
  exact lt_min h one_pos

theorem hasDerivAt_ramp1 (τ : ℝ) : HasDerivAt ramp1 (ramp τ) τ :=
  (continuous_ramp.integral_hasStrictDerivAt 0 τ).hasDerivAt

theorem continuous_ramp1 : Continuous ramp1 :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_ramp1 τ).continuousAt

theorem deriv_ramp1 : deriv ramp1 = ramp := funext fun τ => (hasDerivAt_ramp1 τ).deriv

theorem hasDerivAt_cutoffG (r : ℝ) : HasDerivAt cutoffG (ramp1 r) r :=
  (continuous_ramp1.integral_hasStrictDerivAt 0 r).hasDerivAt

theorem deriv_cutoffG : deriv cutoffG = ramp1 := funext fun r => (hasDerivAt_cutoffG r).deriv

theorem contDiff_ramp1 : ContDiff ℝ 1 ramp1 :=
  contDiff_one_iff_deriv.2 ⟨fun τ => (hasDerivAt_ramp1 τ).differentiableAt,
    deriv_ramp1 ▸ continuous_ramp⟩

theorem contDiff_cutoffG : ContDiff ℝ 2 cutoffG := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun r => (hasDerivAt_cutoffG r).differentiableAt, by simp, deriv_cutoffG ▸ contDiff_ramp1⟩

theorem ramp1_of_nonpos {τ : ℝ} (h : τ ≤ 0) : ramp1 τ = 0 := by
  unfold ramp1
  rw [integral_congr (g := fun _ => (0 : ℝ)) fun σ hσ => ramp_of_nonpos ?_]
  · simp
  · rw [uIcc_of_ge h] at hσ
    exact hσ.2

theorem ramp1_nonneg (τ : ℝ) : 0 ≤ ramp1 τ := by
  rcases le_total τ 0 with h | h
  · rw [ramp1_of_nonpos h]
  · exact integral_nonneg h fun σ _ => ramp_nonneg σ

theorem ramp1_le_self {τ : ℝ} (h : 0 ≤ τ) : ramp1 τ ≤ τ := by
  have h1 : ramp1 τ ≤ ∫ _σ in (0 : ℝ)..τ, (1 : ℝ) :=
    integral_mono_on h (continuous_ramp.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun σ _ => ramp_le_one σ
  simpa using h1

theorem ramp1_pos {τ : ℝ} (h : 0 < τ) : 0 < ramp1 τ :=
  intervalIntegral_pos_of_pos_on (continuous_ramp.intervalIntegrable _ _)
    (fun _ hσ => ramp_pos hσ.1) h

theorem cutoffG_of_nonpos {r : ℝ} (h : r ≤ 0) : cutoffG r = 0 := by
  unfold cutoffG
  rw [integral_congr (g := fun _ => (0 : ℝ)) fun τ hτ => ramp1_of_nonpos ?_]
  · simp
  · rw [uIcc_of_ge h] at hτ
    exact hτ.2

theorem cutoffG_nonneg (r : ℝ) : 0 ≤ cutoffG r := by
  rcases le_total r 0 with h | h
  · rw [cutoffG_of_nonpos h]
  · exact integral_nonneg h fun τ _ => ramp1_nonneg τ

theorem cutoffG_pos {r : ℝ} (h : 0 < r) : 0 < cutoffG r :=
  intervalIntegral_pos_of_pos_on (continuous_ramp1.intervalIntegrable _ _)
    (fun _ hτ => ramp1_pos hτ.1) h

theorem cutoffG_le {r : ℝ} (h : 0 ≤ r) : cutoffG r ≤ r ^ 2 / 2 := by
  have h1 : cutoffG r ≤ ∫ τ in (0 : ℝ)..r, τ :=
    integral_mono_on h (continuous_ramp1.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _) fun τ hτ => ramp1_le_self hτ.1
  rw [integral_id] at h1
  linarith

theorem cutoffG_eq_zero_iff {r : ℝ} : cutoffG r = 0 ↔ r ≤ 0 :=
  ⟨fun h => not_lt.1 fun hr => (cutoffG_pos hr).ne' h, cutoffG_of_nonpos⟩

/-- The shifted cut-off `s ↦ cutoffG (s − m)` is `C²`. -/
theorem contDiff_cutoffG_sub (m : ℝ) : ContDiff ℝ 2 fun s => cutoffG (s - m) :=
  contDiff_cutoffG.comp (contDiff_id.sub contDiff_const)

/-- Convexity of the shifted cut-off: its second derivative is `ramp (s − m) ≥ 0`. -/
theorem deriv_deriv_cutoffG_sub (m s : ℝ) :
    deriv (deriv fun s => cutoffG (s - m)) s = ramp (s - m) := by
  have h1 : deriv (fun s => cutoffG (s - m)) = fun s => ramp1 (s - m) := funext fun s => by
    rw [deriv_comp_sub_const, deriv_cutoffG]
  rw [h1, deriv_comp_sub_const, deriv_ramp1]

/-- The shifted cut-off is bounded by the squared distance to any point `w ≤ m`. -/
theorem cutoffG_sub_le_sq {m w s : ℝ} (hw : w ≤ m) : cutoffG (s - m) ≤ (s - w) ^ 2 := by
  rcases le_total (s - m) 0 with h | h
  · rw [cutoffG_of_nonpos h]; positivity
  · have h1 := cutoffG_le h
    have h2 : (s - m) ^ 2 ≤ (s - w) ^ 2 := by nlinarith
    nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

end
