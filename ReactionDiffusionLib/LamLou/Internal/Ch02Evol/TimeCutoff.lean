/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.Compact

/-!
# Smooth time cut-offs (internal)

`cutUp a b`: a smooth function of time, `0` on `(−∞, a]`, `1` on `[b, ∞)`, with values in
`[0, 1]` and bounded derivative (`a < b`).
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open Set Filter Topology

/-- The smooth cut-off `t ↦ ψ((t − a)/(b − a))`, `ψ = Real.smoothTransition`. -/
def cutUp (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

variable {a b : ℝ}

theorem contDiff_cutUp (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutUp a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem cutUp_of_le (hab : a < b) {t : ℝ} (ht : t ≤ a) : cutUp a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))

theorem cutUp_of_ge (hab : a < b) {t : ℝ} (ht : b ≤ t) : cutUp a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem abs_cutUp_le (t : ℝ) : |cutUp a b t| ≤ 1 := by
  unfold cutUp
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem deriv_cutUp_of_not_mem (hab : a < b) {t : ℝ} (ht : t ∉ Icc a b) :
    deriv (cutUp a b) t = 0 := by
  rcases not_and_or.1 ht with h | h
  · push Not at h
    have : cutUp a b =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds h] with s hs using cutUp_of_le hab hs.le
    rw [this.deriv_eq, deriv_const]
  · push Not at h
    have : cutUp a b =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds h] with s hs using cutUp_of_ge hab hs.le
    rw [this.deriv_eq, deriv_const]

/-- `|cutUp| ≤ C` and `|cutUp'| ≤ C` for some `C`. -/
theorem exists_cutUp_bound (hab : a < b) :
    ∃ C : ℝ, ∀ t, |cutUp a b t| ≤ C ∧ |deriv (cutUp a b) t| ≤ C := by
  have hdc : Continuous (deriv (cutUp a b)) := (contDiff_cutUp a b).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hdc.continuousOn (s := Icc a b))
  refine ⟨max C 1, fun t => ⟨(abs_cutUp_le t).trans (le_max_right _ _), ?_⟩⟩
  by_cases ht : t ∈ Icc a b
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [deriv_cutUp_of_not_mem hab ht, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- The decreasing cut-off `1 − cutUp (T/16) (T/8)`: `1` near `t = 0`, `0` for `t ≥ T/8`. -/
def cutDown (T t : ℝ) : ℝ := 1 - cutUp (T / 16) (T / 8) t

theorem contDiff_cutDown (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutDown T) :=
  contDiff_const.sub (contDiff_cutUp _ _)

theorem cutDown_of_le {T t : ℝ} (hT : 0 < T) (ht : t ≤ T / 16) : cutDown T t = 1 := by
  rw [cutDown, cutUp_of_le (by linarith) ht, sub_zero]

theorem cutDown_of_ge {T t : ℝ} (hT : 0 < T) (ht : T / 8 ≤ t) : cutDown T t = 0 := by
  rw [cutDown, cutUp_of_ge (by linarith) ht, sub_self]

theorem exists_cutDown_bound {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, ∀ t, |cutDown T t| ≤ C ∧ |deriv (cutDown T) t| ≤ C := by
  obtain ⟨C, hC⟩ := exists_cutUp_bound (a := T / 16) (b := T / 8) (by linarith)
  refine ⟨1 + C, fun t => ⟨?_, ?_⟩⟩
  · unfold cutDown
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith [(hC t).1])
  · have : deriv (cutDown T) t = -deriv (cutUp (T / 16) (T / 8)) t := by
      unfold cutDown
      rw [deriv_const_sub]
    rw [this, abs_neg]
    linarith [(hC t).2, abs_nonneg (cutUp (T / 16) (T / 8) t), (hC t).1]

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol
