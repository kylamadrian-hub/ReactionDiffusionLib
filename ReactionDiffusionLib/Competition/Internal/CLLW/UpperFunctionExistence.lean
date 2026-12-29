/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineMaxPrinciple
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.LVTravelingWaves.LvUStar
public import ReactionDiffusionLib.LVTravelingWaves.LvVStar
import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineLV
import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineLimit
import ReactionDiffusionLib.Competition.Internal.Wave.MonotoneProfileWave
import ReactionDiffusionLib.Competition.Internal.Wave.SpeedLimit
import Mathlib.Topology.Order.IntermediateValue

/-!
# A monotone wave below an upper function with concave kinks

Note "`c_LLW < 2`", Proposition 3.9, Step 4: an upper function for the speed `c > 0` in the
cooperative variables `(U, W)`, `W = 1 − V`, with values in the box `[0, u⋆] × [0, 1 − v⋆]`,
nonincreasing components and `W̄(+∞) = 0`, gives a monotone traveling wave of speed `c` with
`0 ≤ U ≤ u⋆` and `v⋆ ≤ V ≤ 1`. The differential inequalities are understood in the sense of
`Wave.IsKinkSuperAt`, which allows concave kinks and, through its first alternative (a right
second derivative), points where the first derivative is continuous and the second jumps.

The proof is that of the note, Proposition 5.3 and Section 6, Steps 1–3 (A. I. Volpert,
V. A. Volpert, V. A. Volpert, *Traveling wave solutions of parabolic systems*, Chapter 3, §4.2):
half-line problems below the upper function (`Wave.exists_lvHalfLine`), a front position bounded
independently of the end point, and passage to the whole line
(`Wave.exists_isLVMonotoneProfile_of_tendsto`, `Wave.IsLVMonotoneProfile.isLVTravelingWave`).

## Main definitions

* `ReactionDiffusionLib.Competition.Internal.IsLVKinkUpperFunction`

## Main statements

* `ReactionDiffusionLib.Competition.Internal.exists_monotone_lvWave_of_kinkUpper`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Set Filter Topology Wave

/-- An upper function for the speed `c` in the cooperative variables `(U, W)`, `W = 1 − V`:
`Ū`, `W̄` continuous and nonincreasing, `0 < Ū ≤ u⋆`, `0 < W̄ ≤ 1 − v⋆`,
`Ū'' + cŪ' + Ū(1 − a − Ū + aW̄) ≤ 0` and `dW̄'' + cW̄' + r(1 − W̄)(bŪ − W̄) ≤ 0` in the sense of
`IsKinkSuperAt`, and `W̄ → 0` at `+∞`. -/
@[expose] def IsLVKinkUpperFunction (d r a b c : ℝ) (Ub Wb : ℝ → ℝ) : Prop :=
  Continuous Ub ∧ Continuous Wb ∧ Antitone Ub ∧ Antitone Wb ∧
    (∀ x, 0 < Ub x ∧ Ub x ≤ lvUStar a b) ∧ (∀ x, 0 < Wb x ∧ Wb x ≤ 1 - lvVStar a b) ∧
    (∀ x, IsKinkSuperAt 1 c Ub (Ub x * (1 - a - Ub x + a * Wb x)) x) ∧
    (∀ x, IsKinkSuperAt d c Wb (r * (1 - Wb x) * (b * Ub x - Wb x)) x) ∧
    Tendsto Wb atTop (𝓝 0)

variable {d r a b : ℝ}

/-- The half-line problem on `(−∞, β]` below an upper function with concave kinks, with a bound
`C` for the derivatives which depends neither on `β` nor on the upper function. -/
private theorem exists_isLVHalfLineSol_le_kinkUpper (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) (c : ℝ) :
    ∃ C : ℝ, ∀ (Ub Wb : ℝ → ℝ), IsLVKinkUpperFunction d r a b c Ub Wb → ∀ β : ℝ,
      ∃ (s : ℝ) (U V : ℝ → ℝ), 0 < s ∧ IsLVHalfLineSol d r a b c C β s U V ∧
        ∀ x ≤ β, 1 - Wb x ≤ V x := by
  obtain ⟨-, hu1, hv0, -, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  obtain ⟨C, hC⟩ := exists_lvHalfLine (d := d) (r := r) c hd hr ha₀ ha₁ hb₀
  refine ⟨C, fun Ub Wb hB β => ?_⟩
  obtain ⟨hUc, hWc, hUa, hWa, hUb, hWb, hUs, hWs, -⟩ := hB
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (1 - a) (min (Ub β) (Wb β / b)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact lt_min (by linarith) (lt_min (hUb β).1 (div_pos (hWb β).1 hb₀))
  have hsa : s ≤ 1 - a := hs ▸ min_le_left _ _
  have hsU : s ≤ Ub β := hs ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hsW : s * b ≤ Wb β := by
    have h1 : s ≤ Wb β / b := hs ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hb₀.le
    rwa [div_mul_cancel₀ _ hb₀.ne'] at h2
  have hW1 : ∀ x, Wb x ≤ 1 := fun x => by linarith [(hWb x).2]
  obtain ⟨U, V, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hbd⟩ :=
    hC β s Ub Wb hs0 hsa (hsW.trans (hW1 β)) hUc.continuousOn hWc.continuousOn
      (fun x hx => ⟨hsU.trans (hUa hx), (hUb x).2.trans hu1⟩)
      (fun x hx => ⟨hsW.trans (hWa hx), hW1 x⟩) (fun x _ => hUs x) (fun x _ => hWs x)
  refine ⟨s, U, V, hs0, ⟨h1, h2, h3, h4, h5, h6, fun x hx => ⟨(h7 x hx).1,
    (h7 x hx).2.trans (hUb x).2⟩, fun x hx => ⟨?_, (h8 x hx).2⟩, h9, h10, h11, h12, hbd⟩,
    fun x hx => (h8 x hx).1⟩
  linarith [(h8 x hx).1, (hWb x).2]

/-- **A monotone wave below an upper function with concave kinks** (note "`c_LLW < 2`",
Proposition 3.9, Step 4). Let `d, r > 0`, `0 < a < 1`, `b > 0`, `c > 0`, and let `(Ū, W̄)` be an
upper function for the speed `c` in the sense of `IsLVKinkUpperFunction`. Then there is a
traveling wave `(U, V)` of speed `c` with `U` nonincreasing, `V` nondecreasing, `0 ≤ U ≤ u⋆`,
`v⋆ ≤ V ≤ 1`, and moreover `U' < 0 < V'`. -/
theorem exists_monotone_lvWave_of_kinkUpper (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a)
    (ha₁ : a < 1) (hb₀ : 0 < b) {c : ℝ} (hc : 0 < c) {Ub Wb : ℝ → ℝ}
    (hB : IsLVKinkUpperFunction d r a b c Ub Wb) :
    ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧ Antitone U ∧ Monotone V ∧
      (∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) ∧ (∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1) ∧
      ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨-, -, -, hv1, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  obtain ⟨C, hC⟩ := exists_isLVHalfLineSol_le_kinkUpper hd hr ha₀ ha₁ hb₀ c
  -- a point `X` beyond which `W̄ < (1 − v⋆)/2`, so that `V > (1 + v⋆)/2` there
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hB.2.2.2.2.2.2.2.2.eventually
    (gt_mem_nhds (by linarith : (0 : ℝ) < (1 - lvVStar a b) / 2)))
  have hex : ∀ n : ℕ, ∃ (β s x : ℝ) (U V : ℝ → ℝ), 0 < s ∧
      IsLVHalfLineSol d r a b c C β s U V ∧ V x = (1 + lvVStar a b) / 2 ∧
      (n : ℝ) ≤ β - x := fun n => by
    obtain ⟨s, U, V, hs, hsol, hV⟩ := hC Ub Wb hB (X + n)
    have hlim := (hsol.tendsto_atBot hd hr ha₀ ha₁ hb₀ hs).2
    obtain ⟨y, hy, hyβ⟩ := ((hlim.eventually (gt_mem_nhds
      (by linarith : lvVStar a b < (1 + lvVStar a b) / 2))).and
        (eventually_le_atBot (X + n))).exists
    have hVβ : (1 + lvVStar a b) / 2 < V (X + n) := by
      linarith [hV (X + n) le_rfl, hX (X + n) (by simp)]
    obtain ⟨x, hx, hxV⟩ := intermediate_value_Icc hyβ hsol.2.2.1.continuous.continuousOn
      (show (1 + lvVStar a b) / 2 ∈ Icc (V y) (V (X + n)) from ⟨hy.le, hVβ.le⟩)
    refine ⟨X + n, s, x, U, V, hs, hsol, hxV, ?_⟩
    have hxX : x < X := by
      by_contra hcon
      linarith [hV x hx.2, hX x (not_lt.1 hcon)]
    linarith
  choose β s x U V hs hsol hVx hfar using hex
  obtain ⟨UL, VL, hprof, hV0⟩ := exists_isLVMonotoneProfile_of_tendsto (c := fun _ => c) hd ha₀
    ha₁ hb₀ tendsto_const_nhds hs hsol hVx (tendsto_atTop_mono hfar tendsto_natCast_atTop_atTop)
  obtain ⟨hwave, hstrict⟩ := hprof.isLVTravelingWave hd hr ha₀ ha₁ hb₀ hc hV0
  obtain ⟨-, -, -, -, hanti, hmono, hUb, hVb⟩ := hprof
  exact ⟨UL, VL, hwave, hanti, hmono, hUb, hVb, hstrict⟩

end ReactionDiffusionLib.Competition.Internal

end
