/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVConeLimit
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LS3RightLower
import ReactionDiffusionLib.Papers.GirardinLam.Internal.HairTrigger
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVReflect

/-!
# Spreading at least at the minimal wave speed (`b > 1`)

If every nonnegative traveling wave has speed `≥ c₁ > c₀ > 0`, then `(u, v) → (1, 0)` uniformly on
`|x| ≤ c₀t`, for every `u₀ ≢ 0` and every `v₀`, both in `[0, 1]` (no support condition). Steps:
hair-trigger cone (`exists_cone_lower_bound`) and `tendsto_one_zero_of_cone_lower` give
`(u, v)(t, 0) → (1, 0)`; `exists_right_lower_bound` gives `u ≥ κ` on `0 ≤ x ≤ ct − K`
(`c ∈ (c₀, c₁)`), and, applied to the reflected solution (`lvClassical_reflect`), on
`−ct + K ≤ x ≤ 0`; `tendsto_one_zero_of_cone_lower` on the cone `|x| ≤ c̃t`, `c₀ < c̃ < c`,
concludes.

## Main statements

* `tendsto_at_zero`, `spreading_ge_minimal_speed`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real Function ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `(u, v)(t, 0) → (1, 0)` for `u₀ ≢ 0` (`b > 1`), from the hair-trigger cone and
`tendsto_one_zero_of_cone_lower`. -/
theorem tendsto_at_zero (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hu₀ne : u₀ ≠ 0) :
    Tendsto (fun t => u t 0) atTop (𝓝 1) ∧ Tendsto (fun t => v t 0) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  set ch := Real.sqrt (1 - a) with hch
  have hch0 : 0 < ch := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κ, hκ, T, xs, hcone⟩ := exists_cone_lower_bound hd hr ha₀ ha₁ hb0.le hu₀I hv₀I hsol
    hu₀ne (c := ch) (by linarith)
  have hconv := tendsto_one_zero_of_cone_lower hd hr ha₀ ha₁ hb hu₀I hv₀I hsol (κ := κ)
    (α := -ch) (β := ch) (T := T) (x₁ := -xs) hκ (fun t ht x h1 h2 => hcone t ht x (by
      rw [abs_le]; constructor <;> linarith)) (ch / 2) (by positivity)
  have key : ∀ η > (0 : ℝ), ∀ᶠ t in atTop, |u t 0 - 1| + |v t 0| ≤ η := by
    intro η hη
    filter_upwards [hconv η hη, eventually_ge_atTop 0] with t h ht
    exact h 0 (by nlinarith) (by nlinarith)
  constructor
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (key (η / 2) (by positivity))
    refine ⟨T₁, fun t ht => ?_⟩
    rw [Real.dist_eq]
    have := hT₁ t ht
    have := abs_nonneg (v t 0)
    linarith
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (key (η / 2) (by positivity))
    refine ⟨T₁, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have := hT₁ t ht
    have := abs_nonneg (u t 0 - 1)
    linarith

/-- **Spreading at the minimal wave speed, lower bound** (`b > 1`): if every nonnegative wave has
speed `≥ c₁ > c₀ > 0`, then `(u, v) → (1, 0)` uniformly on `|x| ≤ c₀t`. -/
theorem spreading_ge_minimal_speed (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb : 1 < b) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hu₀ne : u₀ ≠ 0) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmin : ∃ c₁ > c₀, ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c₁ ≤ c') :
    ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, |x| ≤ c₀ * t → |u t x - 1| + |v t x| ≤ η := by
  obtain ⟨c₁, hc₁, hmin⟩ := hmin
  set c := (c₀ + c₁) / 2 with hc
  have hcc₀ : c₀ < c := by rw [hc]; linarith
  have hc0 : 0 < c := hc₀.trans hcc₀
  have hlt : ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c < c' := fun c' U V hw hn => by
    have := hmin c' U V hw hn
    rw [hc]; linarith
  -- the right side
  have h0 := tendsto_at_zero hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hu₀ne
  obtain ⟨κ₁, hκ₁, T₁, K₁, hT₁, hR⟩ :=
    exists_right_lower_bound hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hc0 hlt (X₀ := 0) h0
  -- the left side, by reflection
  have hsol' := lvClassical_reflect hsol
  have hu₀ne' : (fun x => u₀ (-x)) ≠ 0 := by
    intro h
    apply hu₀ne
    funext x
    have := congrFun h (-x)
    simpa using this
  have h0' : Tendsto (fun t => (fun t x => u t (-x)) t 0) atTop (𝓝 1) ∧
      Tendsto (fun t => (fun t x => v t (-x)) t 0) atTop (𝓝 0) := by
    simp only [neg_zero]; exact h0
  obtain ⟨κ₂, hκ₂, T₂, K₂, hT₂, hL⟩ := exists_right_lower_bound hd hr ha₀ ha₁ hb
    (fun x => hu₀I (-x)) (fun x => hv₀I (-x)) hsol' hc0 hlt (X₀ := 0) h0'
  -- the cone `|x| ≤ c̃t`
  set c' := (c₀ + c) / 2 with hc'
  have hc'0 : c₀ < c' := by rw [hc']; linarith
  have hc'c : c' < c := by rw [hc']; linarith
  set K := max K₁ K₂ with hK
  set T := max (max T₁ T₂) (K / (c - c'))
  have hcone : ∀ t, T ≤ t → ∀ x, -c' * t - 0 ≤ x → x ≤ c' * t - 0 → min κ₁ κ₂ ≤ u t x := by
    intro t ht x h1 h2
    have ht1 : T₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have ht2 : T₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have htK : K / (c - c') ≤ t := (le_max_right _ _).trans ht
    have hK' : K ≤ (c - c') * t := by rwa [div_le_iff₀ (by linarith), mul_comm] at htK
    have hK1 : K₁ ≤ K := le_max_left _ _
    have hK2 : K₂ ≤ K := le_max_right _ _
    rcases le_total 0 x with hx | hx
    · exact (min_le_left _ _).trans (hR t ht1 x hx (by nlinarith))
    · have := hL t ht2 (-x) (by linarith) (by nlinarith)
      simp only [neg_neg] at this
      exact (min_le_right _ _).trans this
  have hconv := tendsto_one_zero_of_cone_lower hd hr ha₀ ha₁ hb hu₀I hv₀I hsol
    (lt_min hκ₁ hκ₂) hcone ((c' - c₀) / 2) (by linarith)
  intro η hη
  filter_upwards [hconv η hη, eventually_ge_atTop 0] with t h ht x hx
  rw [abs_le] at hx
  refine h x ?_ ?_
  · nlinarith
  · nlinarith

end GirardinLam.Internal

end
