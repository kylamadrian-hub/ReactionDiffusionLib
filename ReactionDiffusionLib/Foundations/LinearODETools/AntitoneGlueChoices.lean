/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.GlueKinkSuperSub
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Antitone gluing, gluing points, and choices of small constants

Elementary tools for building upper solutions of travelling-wave systems:

* `eventually_mul_le`: `ηA ≤ B` for all small `η > 0` (if `B > 0`); used to choose small
  parameters after the other constants.
* `antitone_glue`: gluing two nonincreasing functions that agree at the gluing point.
* `exists_glue_point`: the gluing point of `min(f, g)` by the intermediate value theorem.
* `exists_neg_bound`: a continuous negative function is `≤ −m < 0` on a compact interval.
* `tendsto_expNeg_atTop`, `tendsto_expPos_atBot`: `e^{−sξ} → 0` at `+∞` and `e^{sξ} → 0` at
  `−∞` for `s > 0`.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- For `B > 0`, `ηA ≤ B` for all small `η > 0`. -/
theorem eventually_mul_le (A : ℝ) {B : ℝ} (hB : 0 < B) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * A ≤ B := by
  have h : Tendsto (fun η : ℝ => η * A) (𝓝 0) (𝓝 0) := by
    have := ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const A)
    simpa using this
  exact nhdsWithin_le_nhds ((h.eventually (gt_mem_nhds hB)).mono fun _ h => h.le)

/-- Small positive numbers: `0 < η` and `η ≤ B` (for `B > 0`) for all small `η > 0`. -/
theorem eventually_pos_le {B : ℝ} (hB : 0 < B) : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η ≤ B := by
  filter_upwards [self_mem_nhdsWithin, eventually_mul_le 1 hB] with η h1 h2
  exact ⟨h1, by simpa using h2⟩

/-- Gluing two nonincreasing functions that agree at the gluing point. -/
theorem antitone_glue {x₀ : ℝ} {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hm : f x₀ = g x₀) : Antitone (glue x₀ f g) := by
  intro x y hxy
  rcases lt_or_ge y x₀ with hy | hy
  · rw [glue_of_lt f g hy, glue_of_lt f g (lt_of_le_of_lt hxy hy)]; exact hf hxy
  · rw [glue_of_ge f g hy]
    rcases lt_or_ge x x₀ with hx | hx
    · rw [glue_of_lt f g hx]
      exact (hf hx.le).trans' (hm ▸ hg hy) |>.trans' le_rfl
    · rw [glue_of_ge f g hx]; exact hg hxy

/-- **Gluing point.** If `g` is continuous with `g x₁ ≤ v ≤ g x₂`, then `g x₀ = v` for some `x₀`. -/
theorem exists_glue_point {g : ℝ → ℝ} {v x₁ x₂ : ℝ} (hg : Continuous g) (h₁ : g x₁ ≤ v)
    (h₂ : v ≤ g x₂) : ∃ x₀, g x₀ = v := by
  obtain ⟨x₀, hx₀⟩ := intermediate_value_univ x₁ x₂ hg ⟨h₁, h₂⟩
  exact ⟨x₀, hx₀⟩

/-- A continuous negative function is bounded by `−m < 0` on `[a, b]`. -/
theorem exists_neg_bound {h : ℝ → ℝ} (hc : Continuous h) (hneg : ∀ x, h x < 0) (a b : ℝ) :
    ∃ m, 0 < m ∧ ∀ x, a ≤ x → x ≤ b → h x ≤ -m := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hc.continuousOn
    exact ⟨-h x₀, by linarith [hneg x₀], fun x h1 h2 => by
      have := hx₀ (mem_Icc.2 ⟨h1, h2⟩); simp only [mem_ofPred_eq] at this; linarith⟩
  · exact ⟨1, one_pos, fun x h1 h2 => absurd (h1.trans h2) (not_le.2 hab)⟩

/-- `e^{−sξ} → 0` at `+∞` for `s > 0`. -/
theorem tendsto_expNeg_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ξ : ℝ => Real.exp (-(s * ξ))) atTop (𝓝 0) := by
  have : Tendsto (fun ξ : ℝ => -(s * ξ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hs)
  exact Real.tendsto_exp_atBot.comp this

/-- `e^{sξ} → 0` at `−∞` for `s > 0`. -/
theorem tendsto_expPos_atBot {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ξ : ℝ => Real.exp (s * ξ)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hs)

end ReactionDiffusionLib.ODE

end
