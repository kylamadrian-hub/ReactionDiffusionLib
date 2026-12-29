/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReactionDiffusionLib.Competition.Internal.Wave.MinimalSpeed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Attainment of the minimal speed of monotone Lotka–Volterra waves

Let `S` be the set of speeds `c > 0` that carry a monotone traveling wave `(U, V)`
(`U` nonincreasing, `V` nondecreasing) with `0 ≤ U ≤ u⋆` and `v⋆ ≤ V ≤ 1`, and `c⋆ = inf S`.
Note "`c_LLW < 2`", Lemma 3.1: there is a monotone wave of speed `c⋆`.

The proof is a corollary of `Wave.exists_minimal_lvWave_speed` (the half-line construction of
A. I. Volpert, V. A. Volpert, V. A. Volpert, Chapter 3, §4.2, with the compactness of
`Wave.WholeLineLimit`): it gives `c⋆' ∈ [2√(1 − a), 2]` carrying a wave with `U, V ≥ 0` and
`U' < 0 < V'`, below the speed of every nonnegative wave. A wave with `U' < 0 < V'` is monotone,
and its limits give `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1`; a wave in the class of `S` is nonnegative since
`v⋆ ≥ 0`. Hence `c⋆'` is the least element of `S`, and `c⋆ = c⋆'`.

## Main statements

* `ReactionDiffusionLib.Competition.Internal.exists_least_monotone_lvWave_speed`
* `ReactionDiffusionLib.Competition.Internal.monotone_lvWave_at_sInf`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Filter Topology

/-- A wave with `U' < 0 < V'` is monotone and satisfies `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1`. -/
private theorem lvWave_monotone_bounds {d r a b c : ℝ} {U V : ℝ → ℝ}
    (hw : IsLVTravelingWave d r a b c U V) (hst : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    Antitone U ∧ Monotone V ∧ (∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) ∧
      ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1 := by
  obtain ⟨-, -, -, -, hUbot, hVbot, hUtop, hVtop⟩ := hw
  have hU : Antitone U := (strictAnti_of_deriv_neg fun ξ ↦ (hst ξ).1).antitone
  have hV : Monotone V := (strictMono_of_deriv_pos fun ξ ↦ (hst ξ).2).monotone
  exact ⟨hU, hV, fun ξ ↦ ⟨hU.le_of_tendsto hUtop ξ, hU.ge_of_tendsto hUbot ξ⟩,
    fun ξ ↦ ⟨hV.le_of_tendsto hVbot ξ, hV.ge_of_tendsto hVtop ξ⟩⟩

/-- **Note, Lemma 3.1 (attainment of `c⋆`), least-element form.** For `d, r > 0`, `0 < a < 1`,
`b > 0` there is a speed `c⋆ ∈ [2√(1 − a), 2]` that carries a monotone wave (`U` nonincreasing,
`V` nondecreasing, `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1`) and is a lower bound of the speeds `c' > 0` of all
such waves. The last conjunct is the hypothesis `hmin` of
`ReactionDiffusionLib.Competition.minimal_lvWave_fast_tail`. -/
theorem exists_least_monotone_lvWave_speed {d r a b : ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) :
    ∃ cStar : ℝ, 2 * Real.sqrt (1 - a) ≤ cStar ∧ cStar ≤ 2 ∧
      (∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b cStar U V ∧ Antitone U ∧ Monotone V ∧
        (∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) ∧ (∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1)) ∧
      ∀ (c' : ℝ) (U' V' : ℝ → ℝ), 0 < c' → IsLVTravelingWave d r a b c' U' V' →
        Antitone U' → Monotone V' → (∀ ξ, 0 ≤ U' ξ ∧ U' ξ ≤ lvUStar a b) →
        (∀ ξ, lvVStar a b ≤ V' ξ ∧ V' ξ ≤ 1) → cStar ≤ c' := by
  obtain ⟨cStar, hlo, hhi, hex, hmin⟩ := Wave.exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
  obtain ⟨U, V, hw, -, hst⟩ := hex cStar le_rfl
  obtain ⟨-, -, hv0, -, -⟩ := Wave.lvStar_bounds ha₀ ha₁ hb₀
  refine ⟨cStar, hlo, hhi, ⟨U, V, hw, lvWave_monotone_bounds hw hst⟩, ?_⟩
  intro c' U' V' _ hw' _ _ hUb hVb
  exact hmin c' U' V' hw' fun ξ ↦ ⟨(hUb ξ).1, hv0.trans (hVb ξ).1⟩

/-- **Note, Lemma 3.1 (attainment of `c⋆`).** Let `S` be the set of speeds `c > 0` carrying a
monotone wave with `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1` ((1.4) of the note). Then `S` is nonempty,
`inf S ∈ [2√(1 − a), 2]` (in particular `inf S > 0`), and `inf S ∈ S`: there is a monotone
wave of speed `c⋆ = inf S`. -/
theorem monotone_lvWave_at_sInf {d r a b : ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) :
    let S : Set ℝ := {c | 0 < c ∧ ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
      Antitone U ∧ Monotone V ∧ (∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) ∧
      ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1}
    S.Nonempty ∧ 2 * Real.sqrt (1 - a) ≤ sInf S ∧ sInf S ≤ 2 ∧ sInf S ∈ S := by
  intro S
  obtain ⟨cStar, hlo, hhi, ⟨U, V, hw, hmono⟩, hmin⟩ :=
    exists_least_monotone_lvWave_speed hd hr ha₀ ha₁ hb₀
  have hpos : 0 < cStar :=
    (mul_pos two_pos (Real.sqrt_pos.2 (by linarith))).trans_le hlo
  have hmem : cStar ∈ S := ⟨hpos, U, V, hw, hmono⟩
  have hleast : IsLeast S cStar := ⟨hmem, fun c ⟨hc, U', V', hw', hU', hV', hUb, hVb⟩ ↦
    hmin c U' V' hc hw' hU' hV' hUb hVb⟩
  rw [hleast.csInf_eq]
  exact ⟨⟨cStar, hmem⟩, hlo, hhi, hmem⟩

end ReactionDiffusionLib.Competition.Internal

end
