/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineLimit
import ReactionDiffusionLib.Competition.Internal.Wave.MonotoneProfileWave
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Traveling waves of the Lotka–Volterra competition system for every speed `c ≥ 2`

For `d, r > 0`, `0 < a < 1`, `b > 0` and every `c ≥ 2` the system
`u_t = u_xx + u(1 − u − av)`, `v_t = dv_xx + rv(1 − v − bu)` has a traveling wave of speed `c`
connecting `(u⋆, v⋆)` to `(0, 1)` with `U' < 0 < V'`.

The wave is a limit of solutions of half-line problems on `(−∞, 0]` with boundary values
`(s, 1 − sb)`, `s → 0`, translated so that `V = (1 + v⋆)/2` at `0`; the construction follows
A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling wave solutions of parabolic systems*,
Chapter 3, §4.2, with the constant `(u⋆, v⋆)` as upper function.

## Main statements

* `exists_lvWave_of_two_le`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- **Waves for every speed `c ≥ 2`.** For `d, r > 0`, `0 < a < 1`, `b > 0` and `c ≥ 2` there is
a traveling wave of speed `c` of the Lotka–Volterra competition system connecting `(u⋆, v⋆)` to
`(0, 1)`, with `U, V ≥ 0` and `U' < 0 < V'`. -/
theorem exists_lvWave_of_two_le {d r a b c : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) (hc : 2 ≤ c) :
    ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧ (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
      ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨-, -, hv0, hv1, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  obtain ⟨C, hC⟩ := exists_isLVHalfLineSol (d := d) (r := r) c hd hr ha₀ ha₁ hb₀
  -- boundary values `s n → 0`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = min (1 - a) ((1 - lvVStar a b) / (4 * b)) := ⟨_, rfl⟩
  have hs₀pos : 0 < s₀ := by
    rw [hs₀]
    exact lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hs₀a : s₀ ≤ 1 - a := hs₀ ▸ min_le_left _ _
  have hs₀b : s₀ * b ≤ (1 - lvVStar a b) / 4 := by
    have h1 : s₀ ≤ (1 - lvVStar a b) / (4 * b) := hs₀ ▸ min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hb₀.le
    rwa [show (1 - lvVStar a b) / (4 * b) * b = (1 - lvVStar a b) / 4 by field_simp] at h2
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun n : ℕ => s₀ * (1 / ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hspos : ∀ n, 0 < s n := fun n => by
    rw [hs]
    positivity
  have hsle : ∀ n, s n ≤ s₀ := fun n => by
    rw [hs]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact mul_le_of_le_one_right hs₀pos.le h1
  have hstend : Tendsto s atTop (𝓝 0) := by
    rw [hs]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s₀
  have hsb : ∀ n, s n * b ≤ (1 - lvVStar a b) / 4 := fun n =>
    (mul_le_mul_of_nonneg_right (hsle n) hb₀.le).trans hs₀b
  choose U V hUV using fun n : ℕ => hC 0 (s n) (hspos n) ((hsle n).trans hs₀a)
    ((hsb n).trans (by linarith))
  -- the points where `V n = (1 + v⋆)/2`
  have hpt : ∀ n, ∃ x ≤ (0 : ℝ), V n x = (1 + lvVStar a b) / 2 := by
    intro n
    have hlim := ((hUV n).tendsto_atBot hd hr ha₀ ha₁ hb₀ (hspos n)).2
    obtain ⟨y, hy, hy0⟩ := ((hlim.eventually (gt_mem_nhds
      (by linarith : lvVStar a b < (1 + lvVStar a b) / 2))).and (eventually_le_atBot 0)).exists
    have hV0 : V n 0 = 1 - s n * b := (hUV n).2.2.2.2.2.1
    have hcont : ContinuousOn (V n) (Icc y 0) := (hUV n).2.2.1.continuous.continuousOn
    obtain ⟨x, hx, hxV⟩ := intermediate_value_Icc hy0 hcont
      (show (1 + lvVStar a b) / 2 ∈ Icc (V n y) (V n 0) from
        ⟨hy.le, by rw [hV0]; linarith [hsb n]⟩)
    exact ⟨x, hx.2, hxV⟩
  choose x hx hVx using hpt
  obtain ⟨UL, VL, hprof, hV0⟩ := exists_isLVMonotoneProfile_of_seq hd hr ha₀ ha₁ hb₀ hc
    (by linarith : (1 + lvVStar a b) / 2 < 1) hspos hstend hUV hx hVx
  obtain ⟨hwave, hstrict⟩ := hprof.isLVTravelingWave hd hr ha₀ ha₁ hb₀ (by linarith) hV0
  exact ⟨UL, VL, hwave, fun ξ => ⟨(hprof.2.2.2.2.2.2.1 ξ).1,
    hv0.trans (hprof.2.2.2.2.2.2.2 ξ).1⟩, hstrict⟩

end ReactionDiffusionLib.Competition.Internal.Wave

end
