/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ReactionDiffusionLib.LVTravelingWaves.LvUStar
public import ReactionDiffusionLib.LVTravelingWaves.LvVStar

/-!
# The left equilibrium of a Lotka–Volterra wave

The reaction terms of the Lotka–Volterra competition system in the cooperative variables
`(U, W) = (U, 1 − V)`, and the identification of a zero of both reaction terms with the state
`(u⋆, 1 − v⋆)`. Copied from the public ReactionDiffusionLib (ab522c5): `lvF₁`, `lvF₂` from
LVTravelingWaves/FasterWaveSubsolution.lean
(blob 7cde5e2c667869c3b184b00f92c34ff1789afa6a) and `eq_lvStar_of_reaction_eq_zero` from
LVTravelingWaves/FasterWaveAssemblyLemmas.lean
(blob 21b70e6d8c5f4388f26975ab6de7a56f12723ecf); declaration text unchanged, placed in
an internal namespace and importing the frozen `lvUStar`, `lvVStar`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Competition.Internal

open ReactionDiffusionLib

/-- First reaction term in the cooperative variables: `U(1 − a − U + aW)`. -/
def lvF₁ (a U W : ℝ) : ℝ := U * (1 - a - U + a * W)

/-- Second reaction term in the cooperative variables: `r(1 − W)(βU − W)`. -/
def lvF₂ (r β U W : ℝ) : ℝ := r * (1 - W) * (β * U - W)

/-- **The left equilibrium.** If `L₁ > 0`, `L₂ ≤ 1`, `F₁(L) = F₂^β(L) = 0`, and `L₂ < 1` when
`β < 1`, then `L = (u⋆_β, 1 − v⋆_β)`. -/
theorem eq_lvStar_of_reaction_eq_zero {a r β L₁ L₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    (hL1 : 0 < L₁) (hL2 : L₂ ≤ 1) (h1 : lvF₁ a L₁ L₂ = 0) (h2 : lvF₂ r β L₁ L₂ = 0)
    (hleft : β < 1 → L₂ < 1) : L₁ = lvUStar a β ∧ 1 - L₂ = lvVStar a β := by
  unfold lvF₁ at h1
  unfold lvF₂ at h2
  have e1 : 1 - a - L₁ + a * L₂ = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hL1.ne'
    · exact h
  have e2 : (1 - L₂) * (β * L₁ - L₂) = 0 := by
    have : r * ((1 - L₂) * (β * L₁ - L₂)) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  unfold lvUStar lvVStar
  split_ifs with hβ1
  · -- `β ≥ 1`: `L = (1, 1)`
    have hL21 : L₂ = 1 := by
      by_contra hne
      have hlt : L₂ < 1 := lt_of_le_of_ne hL2 hne
      have hβL : β * L₁ = L₂ := by
        have := (mul_eq_zero.1 e2).resolve_left (by linarith); linarith
      have hL1lt : L₁ < 1 := by nlinarith
      have hge : L₁ ≤ L₂ := by nlinarith
      nlinarith
    rw [hL21] at e1 ⊢
    constructor <;> linarith
  · rw [not_le] at hβ1
    have hlt := hleft hβ1
    have hβL : β * L₁ = L₂ := by
      have := (mul_eq_zero.1 e2).resolve_left (by linarith); linarith
    have hab : 0 < 1 - a * β := by nlinarith
    have hL : L₁ = (1 - a) / (1 - a * β) := by
      rw [eq_div_iff hab.ne']; linarith [show a * L₂ = a * β * L₁ by rw [← hβL]; ring]
    refine ⟨hL, ?_⟩
    rw [← hβL, hL, eq_div_iff hab.ne']
    have e3 : β * ((1 - a) / (1 - a * β)) * (1 - a * β) = β * (1 - a) := by
      rw [mul_assoc, div_mul_cancel₀ _ hab.ne']
    rw [sub_mul, e3]
    ring

end ReactionDiffusionLib.Competition.Internal

end
