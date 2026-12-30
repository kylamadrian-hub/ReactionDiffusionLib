/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.LVWaveSpeedTailBounds
import ReactionDiffusionLib.Competition.Internal.CLLW.TailDichotomy
import ReactionDiffusionLib.Competition.Internal.CLLW.RiccatiDichotomy
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Ratio bounds for a strictly monotone Lotka–Volterra wave

For a strictly monotone
wave `(U, V)` of speed `c > 2√(1 − a)` with `b > 1` there is `K` with
`UV ≤ K(−U')`, `V(1 − V) ≤ KV'` and `UV ≤ KV'` on `ℝ`. This replaces Kan-on (1997), Lemma 4.2, in
the route to the continuity of the minimal speed in the parameters.

Tails. At `+∞`: `U'/U` converges to a negative limit (`lvWave_tail_dichotomy`), so
`−s₁U ≥ U' ≥ −C₁U`; with `W = 1 − V`, `P = V'` and `M[φ] = dφ'' + cφ' − r(2V + bU − 1)φ`:
`M[P] = rbVU'`, `M[W] = r(W² − bU)`, hence `M[P − κW] ≤ 0` and `M[P − κU] ≤ 0` for small `κ`, and
the minimum principle on `[ξ₀, ∞)` (`nonneg_of_minPrinciple_Ici`) gives `1 − V ≤ KV'`, `U ≤ KV'`.
At `−∞`: `μV ≤ V' ≤ C₃V` (library `lvWave_left_riccati`, and `riccati_dichotomy` for the upper
bound), and with `L[φ] = φ'' + cφ' − (2U + aV − 1)φ`: `L[−U'] = −aUV'`, `|L[V]| ≤ C₄V`, hence
`L[−U' − κV] ≤ 0` and `V ≤ K(−U')` (`nonneg_of_minPrinciple_Iic`). The constants are chosen in the
order: first `ξ₀`, then `κ`. On a compact interval the ratios are continuous.

## Main statements

* `nonneg_of_minPrinciple_Ici`, `nonneg_of_minPrinciple_Iic`
* `lvWave_right_ratio`, `lvWave_logDeriv_le`, `lvWave_left_ratio`
* `lvWave_ratio_bounds`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib

/-- **Minimum principle on `[ξ₀, ∞)`.** If `Dφ'' + pφ' − mφ ≤ 0` with `m > 0` on `(ξ₀, ∞)`,
`D ≥ 0`, `φ(ξ₀) ≥ 0` and `liminf φ ≥ 0` at `+∞`, then `φ ≥ 0` on `[ξ₀, ∞)`. -/
theorem nonneg_of_minPrinciple_Ici {φ φ' φ'' m : ℝ → ℝ} {D p ξ₀ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x) (hD : 0 ≤ D)
    (hm : ∀ x, ξ₀ < x → 0 < m x)
    (hineq : ∀ x, ξ₀ < x → D * φ'' x + p * φ' x - m x * φ x ≤ 0)
    (h0 : 0 ≤ φ ξ₀) (hlim : ∀ ε > (0 : ℝ), ∀ᶠ x in atTop, -ε < φ x) :
    ∀ x, ξ₀ ≤ x → 0 ≤ φ x := by
  intro x₁ hx₁
  by_contra hneg
  push Not at hneg
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hlim (-φ x₁ / 2) (by linarith))
  obtain ⟨q, hq, hqmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (hx₁.trans (le_max_right X x₁)))
    (fun y _ => (hφ y).continuousAt.continuousWithinAt)
  have hqle : φ q ≤ φ x₁ := hqmin ⟨hx₁, le_max_right _ _⟩
  have hq0 : q ≠ ξ₀ := by rintro rfl; linarith
  have hqX : q ≠ max X x₁ := by
    intro h
    have := hX (max X x₁) (le_max_left _ _)
    rw [← h] at this
    linarith
  have hqI : q ∈ Ioo ξ₀ (max X x₁) :=
    ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), lt_of_le_of_ne hq.2 hqX⟩
  have hloc : IsLocalMin φ q := hqmin.isLocalMin (Icc_mem_nhds hqI.1 hqI.2)
  have h1 : φ' q = 0 := hloc.hasDerivAt_eq_zero (hφ q)
  have h2 : 0 ≤ φ'' q := ODE.deriv2_nonneg_of_isLocalMin hφ (hφ' q) hloc
  have h3 := hineq q hqI.1
  rw [h1, mul_zero, add_zero] at h3
  have h5 : 0 < m q * (-φ q) := mul_pos (hm q hqI.1) (by linarith)
  nlinarith [mul_nonneg hD h2]

/-- **Minimum principle on `(−∞, ξ₀]`.** -/
theorem nonneg_of_minPrinciple_Iic {φ φ' φ'' m : ℝ → ℝ} {D p ξ₀ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφ' : ∀ x, HasDerivAt φ' (φ'' x) x) (hD : 0 ≤ D)
    (hm : ∀ x, x < ξ₀ → 0 < m x)
    (hineq : ∀ x, x < ξ₀ → D * φ'' x + p * φ' x - m x * φ x ≤ 0)
    (h0 : 0 ≤ φ ξ₀) (hlim : ∀ ε > (0 : ℝ), ∀ᶠ x in atBot, -ε < φ x) :
    ∀ x, x ≤ ξ₀ → 0 ≤ φ x := by
  intro x₁ hx₁
  by_contra hneg
  push Not at hneg
  obtain ⟨X, hX⟩ := eventually_atBot.1 (hlim (-φ x₁ / 2) (by linarith))
  obtain ⟨q, hq, hqmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 ((min_le_right X x₁).trans hx₁))
    (fun y _ => (hφ y).continuousAt.continuousWithinAt)
  have hqle : φ q ≤ φ x₁ := hqmin ⟨min_le_right _ _, hx₁⟩
  have hq0 : q ≠ ξ₀ := by rintro rfl; linarith
  have hqX : q ≠ min X x₁ := by
    intro h
    have := hX (min X x₁) (min_le_left _ _)
    rw [← h] at this
    linarith
  have hqI : q ∈ Ioo (min X x₁) ξ₀ :=
    ⟨lt_of_le_of_ne hq.1 (Ne.symm hqX), lt_of_le_of_ne hq.2 hq0⟩
  have hloc : IsLocalMin φ q := hqmin.isLocalMin (Icc_mem_nhds hqI.1 hqI.2)
  have h1 : φ' q = 0 := hloc.hasDerivAt_eq_zero (hφ q)
  have h2 : 0 ≤ φ'' q := ODE.deriv2_nonneg_of_isLocalMin hφ (hφ' q) hloc
  have h3 := hineq q hqI.2
  rw [h1, mul_zero, add_zero] at h3
  have h5 : 0 < m q * (-φ q) := mul_pos (hm q hqI.2) (by linarith)
  nlinarith [mul_nonneg hD h2]

variable {d r a b c : ℝ} {U V : ℝ → ℝ}

/-- Derivatives of a wave up to order three, from the equations. -/
theorem lvWave_hasDerivAt3 (hd : 0 < d) (hw : IsLVTravelingWave d r a b c U V) :
    (∀ x, HasDerivAt U (deriv U x) x) ∧ (∀ x, HasDerivAt V (deriv V x) x) ∧
    (∀ x, HasDerivAt (deriv U) (deriv (deriv U) x) x) ∧
    (∀ x, HasDerivAt (deriv V) (deriv (deriv V) x) x) ∧
    (∀ x, deriv (deriv U) x = -(c * deriv U x) - U x * (1 - U x - a * V x)) ∧
    (∀ x, deriv (deriv V) x = (-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d) ∧
    (∀ x, HasDerivAt (deriv (deriv U)) (-(c * deriv (deriv U) x) -
      (deriv U x * (1 - U x - a * V x) + U x * (-deriv U x - a * deriv V x))) x) ∧
    (∀ x, HasDerivAt (deriv (deriv V)) ((-(c * deriv (deriv V) x) -
      r * (deriv V x * (1 - V x - b * U x) + V x * (-deriv V x - b * deriv U x))) / d) x) := by
  obtain ⟨hU2, hV2, hUeq, hVeq, -⟩ := hw
  obtain ⟨hU1, hU1'⟩ := ODE.hasDerivAt_of_contDiff_two hU2
  obtain ⟨hV1, hV1'⟩ := ODE.hasDerivAt_of_contDiff_two hV2
  have eU : ∀ x, deriv (deriv U) x = -(c * deriv U x) - U x * (1 - U x - a * V x) := fun x => by
    linarith [hUeq x]
  have eV : ∀ x, deriv (deriv V) x = (-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d :=
    fun x => by field_simp; linarith [hVeq x]
  have fU : deriv (deriv U) = fun x => -(c * deriv U x) - U x * (1 - U x - a * V x) :=
    funext eU
  have fV : deriv (deriv V) = fun x =>
      (-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d := funext eV
  refine ⟨hU1, hV1, hU1', hV1', eU, eV, fun x => ?_, fun x => ?_⟩
  · rw [fU]
    have := ((hU1' x).const_mul c).neg.sub ((hU1 x).mul
      (((hU1 x).const_sub 1).sub ((hV1 x).const_mul a)))
    refine this.congr_deriv ?_
    rw [eU x]
    simp only [Pi.sub_apply]
  · rw [fV]
    have := (((hV1' x).const_mul c).neg.sub (((hV1 x).const_mul r).mul
      (((hV1 x).const_sub 1).sub ((hU1 x).const_mul b)))).div_const d
    refine this.congr_deriv ?_
    rw [eV x]
    simp only [Pi.sub_apply]
    ring

/-- From the tail dichotomy: `−C₁U ≤ U' ≤ −s₁U` on a right half-line. -/
theorem lvWave_right_logDeriv (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc : 2 * Real.sqrt (1 - a) < c) (hw : IsLVTravelingWave d r a b c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    ∃ s₁ C₁ ξ₁ : ℝ, 0 < s₁ ∧ ∀ x, ξ₁ ≤ x →
      deriv U x ≤ -(s₁ * U x) ∧ -deriv U x ≤ C₁ * U x := by
  obtain ⟨-, -, hUb, hVb⟩ := LV.lvWave_bounds hw hmono
  have hb0 : 0 < b := by linarith
  have hdich := Competition.Internal.lvWave_tail_dichotomy ha₀ ha₁ hb0 hc hw
    (fun ξ => ⟨(hUb ξ).1.le, (hUb ξ).2.le⟩) (fun ξ => ⟨(hVb ξ).1.le, (hVb ξ).2.le⟩)
  have hdisc : Real.sqrt (c ^ 2 - 4 * (1 - a)) < c := by
    have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
    rw [Real.sqrt_lt' hc0]
    linarith
  have hs0 := Real.sqrt_nonneg (c ^ 2 - 4 * (1 - a))
  obtain ⟨L, hL, hlim⟩ : ∃ L : ℝ, L < 0 ∧ Tendsto (fun ξ => deriv U ξ / U ξ) atTop (𝓝 L) := by
    rcases hdich with h | h
    · exact ⟨_, by linarith, h⟩
    · exact ⟨_, by linarith, h⟩
  obtain ⟨ξ₁, hξ₁⟩ := eventually_atTop.1 (hlim.eventually (Ioo_mem_nhds
    (show L - 1 < L by linarith) (show L < L / 2 by linarith)))
  refine ⟨-L / 2, 1 - L, ξ₁, by linarith, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hξ₁ x hx
  have hU := (hUb x).1
  rw [lt_div_iff₀ hU] at h1
  rw [div_lt_iff₀ hU] at h2
  constructor <;> nlinarith

/-- **Right tails.** `1 − V ≤ KV'`, `U ≤ KV'` and `U ≤ K(−U')` on a right half-line. -/
theorem lvWave_right_ratio (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc : 2 * Real.sqrt (1 - a) < c) (hw : IsLVTravelingWave d r a b c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    ∃ K ξp : ℝ, ∀ x, ξp ≤ x → 1 - V x ≤ K * deriv V x ∧ U x ≤ K * deriv V x ∧
      U x ≤ K * (-deriv U x) := by
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hb0 : 0 < b := by linarith
  obtain ⟨-, -, hUb, hVb⟩ := LV.lvWave_bounds hw hmono
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb.le]
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb.le]
  rw [hus] at hUb
  rw [hvs] at hVb
  obtain ⟨s₁, C₁, ξ₁, hs₁, hlog⟩ := lvWave_right_logDeriv ha₀ ha₁ hb hc hw hmono
  obtain ⟨hU1, hV1, hU1', hV1', eU, eV, hU3, hV3⟩ := lvWave_hasDerivAt3 hd hw
  have hVtop := hw.2.2.2.2.2.2.2
  have hUtop := hw.2.2.2.2.2.2.1
  obtain ⟨ξ₂, hξ₂⟩ := eventually_atTop.1 (hVtop.eventually (lt_mem_nhds
    (show (3 : ℝ) / 4 < 1 by norm_num)))
  set ξ₀ := max ξ₁ ξ₂ with hξ₀
  have hξ₀1 : ∀ x, ξ₀ ≤ x → ξ₁ ≤ x := fun x hx => (le_max_left _ _).trans hx
  have hξ₀2 : ∀ x, ξ₀ ≤ x → 3 / 4 < V x := fun x hx => hξ₂ x ((le_max_right _ _).trans hx)
  set m : ℝ → ℝ := fun x => r * (2 * V x + b * U x - 1) with hm
  have hmpos : ∀ x, ξ₀ < x → 0 < m x := fun x hx => by
    have := hξ₀2 x hx.le
    have := mul_pos hb0 (hUb x).1
    simp only [hm]
    exact mul_pos hr (by linarith)
  have hW0 : 0 < 1 - V ξ₀ := by linarith [(hVb ξ₀).2]
  -- `M[V'] = rbVU'`, `M[W] = r(W² − bU)`
  have keyP : ∀ x, d * ((-(c * deriv (deriv V) x) - r * (deriv V x * (1 - V x - b * U x) +
      V x * (-deriv V x - b * deriv U x))) / d) + c * deriv (deriv V) x - m x * deriv V x =
      r * b * V x * deriv U x := fun x => by
    simp only [hm]
    field_simp
    ring
  have keyW : ∀ x, d * (-deriv (deriv V) x) + c * (-deriv V x) - m x * (1 - V x) =
      r * ((1 - V x) ^ 2 - b * U x) := fun x => by
    simp only [hm]
    rw [eV x]
    field_simp
    ring
  -- first function: `V' − κ₁(1 − V)`
  set κ₁ := min (s₁ / 2) (deriv V ξ₀ / (1 - V ξ₀)) with hκ₁
  have hκ₁0 : 0 < κ₁ := lt_min (by linarith) (div_pos (hmono ξ₀).2 hW0)
  have hφ₁ := nonneg_of_minPrinciple_Ici (φ := fun x => deriv V x - κ₁ * (1 - V x))
    (φ' := fun x => deriv (deriv V) x - κ₁ * (-deriv V x))
    (φ'' := fun x => (-(c * deriv (deriv V) x) - r * (deriv V x * (1 - V x - b * U x) +
      V x * (-deriv V x - b * deriv U x))) / d - κ₁ * (-deriv (deriv V) x))
    (m := m) (D := d) (p := c) (ξ₀ := ξ₀)
    (fun x => (hV1' x).sub (((hV1 x).const_sub 1).const_mul κ₁) |>.congr_deriv (by ring))
    (fun x => (hV3 x).sub ((hV1' x).neg.const_mul κ₁)) hd.le hmpos
    (fun x hx => by
      have h1 := keyP x
      have h2 := keyW x
      have hV := hξ₀2 x hx.le
      have hlg := (hlog x (hξ₀1 x hx.le)).1
      have hU := (hUb x).1
      have hU' := (hmono x).1
      have hκs : κ₁ ≤ s₁ / 2 := min_le_left _ _
      have e : d * ((-(c * deriv (deriv V) x) - r * (deriv V x * (1 - V x - b * U x) +
          V x * (-deriv V x - b * deriv U x))) / d - κ₁ * (-deriv (deriv V) x)) +
          c * (deriv (deriv V) x - κ₁ * (-deriv V x)) - m x * (deriv V x - κ₁ * (1 - V x)) =
          r * b * V x * deriv U x - κ₁ * (r * ((1 - V x) ^ 2 - b * U x)) := by
        linear_combination h1 - κ₁ * h2
      rw [e]
      have h3 : V x * deriv U x ≤ -(s₁ * U x) * (3 / 4) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hV.le) hU'.le]
      have h4 : 0 ≤ r * b := by positivity
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      have h6 : 0 ≤ κ₁ * r * (1 - V x) ^ 2 := by positivity
      have h7 : κ₁ * (r * b * U x) ≤ s₁ / 2 * (r * b * U x) :=
        mul_le_mul_of_nonneg_right hκs (by positivity)
      have h8 : 0 ≤ r * b * s₁ * U x := by positivity
      linarith)
    (by
      have : κ₁ * (1 - V ξ₀) ≤ deriv V ξ₀ := by
        have := min_le_right (s₁ / 2) (deriv V ξ₀ / (1 - V ξ₀))
        rw [← hκ₁, le_div_iff₀ hW0] at this
        exact this
      linarith)
    (fun ε hε => by
      have h1 : Tendsto (fun x => κ₁ * (1 - V x)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hVtop).const_mul κ₁
      filter_upwards [h1.eventually (gt_mem_nhds hε)] with x hx
      have := (hmono x).2
      linarith)
  -- second function: `V' − κ₂U`
  set C₂ := d + c * C₁ + r * (1 + b) with hC₂
  have hC₁ : 0 ≤ C₁ := by
    obtain ⟨-, h⟩ := hlog ξ₁ le_rfl
    have := (hmono ξ₁).1
    have hU := (hUb ξ₁).1
    by_contra hneg
    push Not at hneg
    nlinarith
  have hC₂0 : 0 < C₂ := by positivity
  set κ₂ := min (r * b * s₁ / (2 * C₂)) (deriv V ξ₀ / U ξ₀) with hκ₂
  have hκ₂0 : 0 < κ₂ := lt_min (by positivity) (div_pos (hmono ξ₀).2 (hUb ξ₀).1)
  have hφ₂ := nonneg_of_minPrinciple_Ici (φ := fun x => deriv V x - κ₂ * U x)
    (φ' := fun x => deriv (deriv V) x - κ₂ * deriv U x)
    (φ'' := fun x => (-(c * deriv (deriv V) x) - r * (deriv V x * (1 - V x - b * U x) +
      V x * (-deriv V x - b * deriv U x))) / d - κ₂ * deriv (deriv U) x)
    (m := m) (D := d) (p := c) (ξ₀ := ξ₀)
    (fun x => (hV1' x).sub ((hU1 x).const_mul κ₂))
    (fun x => (hV3 x).sub ((hU1' x).const_mul κ₂)) hd.le hmpos
    (fun x hx => by
      have h1 := keyP x
      have hV := hξ₀2 x hx.le
      obtain ⟨hlg1, hlg2⟩ := hlog x (hξ₀1 x hx.le)
      have hU := (hUb x).1
      have hU1x := (hUb x).2
      have hVx := hVb x
      have hU' := (hmono x).1
      have hκs : κ₂ ≤ r * b * s₁ / (2 * C₂) := min_le_left _ _
      have e : d * ((-(c * deriv (deriv V) x) - r * (deriv V x * (1 - V x - b * U x) +
          V x * (-deriv V x - b * deriv U x))) / d - κ₂ * deriv (deriv U) x) +
          c * (deriv (deriv V) x - κ₂ * deriv U x) - m x * (deriv V x - κ₂ * U x) =
          r * b * V x * deriv U x -
            κ₂ * (d * deriv (deriv U) x + c * deriv U x - m x * U x) := by
        linear_combination h1
      rw [e]
      -- `−(dU'' + cU' − mU) ≤ C₂U`
      have hMU : -(d * deriv (deriv U) x + c * deriv U x - m x * U x) ≤ C₂ * U x := by
        rw [eU x]
        have hav : 0 < a * V x := mul_pos ha₀ hVx.1
        have q1 : U x * (1 - U x - a * V x) ≤ U x :=
          mul_le_of_le_one_right hU.le (by linarith)
        have hbU : b * U x < b * 1 := mul_lt_mul_of_pos_left hU1x hb0
        have q2 : m x ≤ r * (1 + b) := by
          simp only [hm]
          exact mul_le_mul_of_nonneg_left (by linarith [hVx.2]) hr.le
        have q3 : d * c * deriv U x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hd hc0).le hU'.le
        have e1 : -(d * (-(c * deriv U x) - U x * (1 - U x - a * V x)) + c * deriv U x -
            m x * U x) = d * c * deriv U x + d * (U x * (1 - U x - a * V x)) +
            c * (-deriv U x) + m x * U x := by ring
        have t1 := mul_le_mul_of_nonneg_left q1 hd.le
        have t2 := mul_le_mul_of_nonneg_left hlg2 hc0.le
        have t3 := mul_le_mul_of_nonneg_right q2 hU.le
        have e2 : C₂ * U x = d * U x + c * (C₁ * U x) + r * (1 + b) * U x := by
          rw [hC₂]; ring
        rw [e1, e2]
        linarith
      have h3 : V x * deriv U x ≤ -(s₁ * U x) * (3 / 4) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hV.le) hU'.le]
      have h4 : 0 ≤ r * b := by positivity
      have h3' := mul_le_mul_of_nonneg_left h3 h4
      have h5 : κ₂ * (C₂ * U x) ≤ r * b * s₁ / (2 * C₂) * (C₂ * U x) :=
        mul_le_mul_of_nonneg_right hκs (by positivity)
      have h6 : r * b * s₁ / (2 * C₂) * (C₂ * U x) = r * b * s₁ * U x / 2 := by
        field_simp
      have h7 := mul_le_mul_of_nonneg_left hMU hκ₂0.le
      have h8 : 0 ≤ r * b * s₁ * U x := by positivity
      linarith)
    (by
      have : κ₂ * U ξ₀ ≤ deriv V ξ₀ := by
        have := min_le_right (r * b * s₁ / (2 * C₂)) (deriv V ξ₀ / U ξ₀)
        rw [← hκ₂, le_div_iff₀ (hUb ξ₀).1] at this
        exact this
      linarith)
    (fun ε hε => by
      have h1 : Tendsto (fun x => κ₂ * U x) atTop (𝓝 0) := by
        simpa using hUtop.const_mul κ₂
      filter_upwards [h1.eventually (gt_mem_nhds hε)] with x hx
      have := (hmono x).2
      linarith)
  refine ⟨max (1 / κ₁) (max (1 / κ₂) (1 / s₁)), ξ₀, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have h := hφ₁ x hx
    have h1 : 1 - V x ≤ 1 / κ₁ * deriv V x := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hκ₁0]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hmono x).2.le)
  · have h := hφ₂ x hx
    have h1 : U x ≤ 1 / κ₂ * deriv V x := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hκ₂0]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (hmono x).2.le)
  · have h := (hlog x (hξ₀1 x hx)).1
    have h1 : U x ≤ 1 / s₁ * (-deriv U x) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs₁]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by linarith [(hmono x).1]))

/-- `V' ≤ C V` on a left half-line (`b > 1`), from the Riccati dichotomy for `V'/V`. -/
theorem lvWave_logDeriv_le (hd : 0 < d) (hr : 0 < r) (hb : 1 < b)
    (hw : IsLVTravelingWave d r a b c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    ∃ C ξ₃ : ℝ, ∀ x, x ≤ ξ₃ → deriv V x ≤ C * V x := by
  obtain ⟨hV1, hV2⟩ := ODE.hasDerivAt_of_contDiff_two hw.2.1
  obtain ⟨-, -, -, hbV⟩ := LV.lvWave_bounds hw hmono
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb.le]
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb.le]
  have hVpos : ∀ x, 0 < V x := fun x => by have := (hbV x).1; rwa [hvs] at this
  set ρ := r * (b - 1) / d with hρ
  have hρ0 : 0 < ρ := by have : 0 < b - 1 := by linarith
                         positivity
  set g : ℝ → ℝ := fun x => r / d * (b * U x + V x - 1) with hg
  have hglim : Tendsto g atBot (𝓝 ρ) := by
    have := (((hw.2.2.2.2.1.const_mul b).add hw.2.2.2.2.2.1).sub_const 1).const_mul (r / d)
    rw [hus, hvs] at this
    convert this using 2
    simp only [hρ, add_zero]; ring
  have hz : ∀ x, HasDerivAt (fun x => deriv V x / V x)
      (-(deriv V x / V x) ^ 2 - c / d * (deriv V x / V x) + g x) x := by
    intro x
    have hne := (hVpos x).ne'
    refine ((hV2 x).div (hV1 x) hne).congr_deriv ?_
    have hv2 : deriv (deriv V) x =
        (-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d := by
      field_simp; linarith [hw.2.2.2.1 x]
    rw [hv2, hg]
    field_simp
    ring
  set e := c / d with he
  set sq := Real.sqrt (e ^ 2 + 4 * ρ) with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.2 (by positivity)
  have hsq2 : sq ^ 2 = e ^ 2 + 4 * ρ := Real.sq_sqrt (by positivity)
  set α := (e + sq) / 2
  set β := (e - sq) / 2
  set ℓ : ℝ → ℝ := fun s => -(deriv V (-s) / V (-s)) with hℓ
  have hℓd : ∀ s, (0 : ℝ) ≤ s → HasDerivAt ℓ (-(ℓ s - α) * (ℓ s - β) + (g (-s) - ρ)) s := by
    intro s _
    have h1 := ((hz (-s)).comp s (hasDerivAt_neg s)).neg
    refine h1.congr_deriv ?_
    simp only [hℓ, α, β]
    linear_combination (-1 / 4 : ℝ) * hsq2
  have hG : Tendsto (fun s => g (-s) - ρ) atTop (𝓝 0) := by
    have := (hglim.comp tendsto_neg_atTop_atBot).sub_const ρ
    simpa using this
  obtain ⟨L, hL⟩ : ∃ L, Tendsto ℓ atTop (𝓝 L) := by
    rcases Competition.Internal.riccati_dichotomy (show β < α by simp only [α, β]; linarith)
      hℓd hG with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hL.eventually (lt_mem_nhds
    (show L - 1 < L by linarith)))
  refine ⟨1 - L, -s₀, fun x hx => ?_⟩
  have h := hs₀ (-x) (by linarith)
  simp only [hℓ, neg_neg] at h
  have hV := hVpos x
  have : deriv V x / V x < 1 - L := by linarith
  rw [div_lt_iff₀ hV] at this
  linarith

/-- **Left tails.** `V ≤ K(−U')` and `V ≤ KV'` on a left half-line. -/
theorem lvWave_left_ratio (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hw : IsLVTravelingWave d r a b c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    ∃ K ξm : ℝ, ∀ x, x ≤ ξm → V x ≤ K * (-deriv U x) ∧ V x ≤ K * deriv V x := by
  have hb0 : 0 < b := by linarith
  obtain ⟨-, -, hUb, hVb⟩ := LV.lvWave_bounds hw hmono
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb.le]
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb.le]
  rw [hus] at hUb
  rw [hvs] at hVb
  obtain ⟨μ, hμ, ξL, hμV⟩ := LV.lvWave_left_riccati hd hr hb hw hmono
  obtain ⟨C₃, ξ₃, hC₃⟩ := lvWave_logDeriv_le hd hr hb hw hmono
  obtain ⟨hU1, hV1, hU1', hV1', eU, eV, hU3, hV3⟩ := lvWave_hasDerivAt3 hd hw
  have hUbot := hw.2.2.2.2.1
  have hVbot := hw.2.2.2.2.2.1
  rw [hus] at hUbot
  rw [hvs] at hVbot
  obtain ⟨ξ₄, hξ₄⟩ := eventually_atBot.1 (hUbot.eventually (lt_mem_nhds
    (show (3 : ℝ) / 4 < 1 by norm_num)))
  set ξ₀ := min (min ξL ξ₃) ξ₄ with hξ₀
  have hξL : ∀ x, x ≤ ξ₀ → x ≤ ξL := fun x hx =>
    hx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξ3 : ∀ x, x ≤ ξ₀ → x ≤ ξ₃ := fun x hx =>
    hx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ4 : ∀ x, x ≤ ξ₀ → 3 / 4 < U x := fun x hx => hξ₄ x (hx.trans (min_le_right _ _))
  have hC₃0 : 0 ≤ C₃ := by
    have h := hC₃ ξ₃ le_rfl
    have := (hmono ξ₃).2
    have hV := (hVb ξ₃).1
    by_contra hneg
    push Not at hneg
    nlinarith
  set m : ℝ → ℝ := fun x => 2 * U x + a * V x - 1 with hm
  have hmpos : ∀ x, x < ξ₀ → 0 < m x := fun x hx => by
    have := hξ4 x hx.le
    have := mul_pos ha₀ (hVb x).1
    simp only [hm]
    linarith
  set C₄ := (c * C₃ + r) / d + 1 + a with hC₄
  have hc0 : 0 ≤ |c| := abs_nonneg c
  set C₄' := (|c| * C₃ + r) / d + |c| * C₃ + 1 + a with hC₄'
  have hC₄'0 : 0 < C₄' := by positivity
  set κ := min (a * μ / (2 * C₄')) (-deriv U ξ₀ / V ξ₀) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (div_pos (by linarith [(hmono ξ₀).1]) (hVb ξ₀).1)
  have keyZ : ∀ x, -(-(c * deriv (deriv U) x) - (deriv U x * (1 - U x - a * V x) +
      U x * (-deriv U x - a * deriv V x))) + c * (-deriv (deriv U) x) -
      m x * (-deriv U x) = -(a * U x * deriv V x) := fun x => by
    simp only [hm]
    ring
  have hφ := nonneg_of_minPrinciple_Iic (φ := fun x => -deriv U x - κ * V x)
    (φ' := fun x => -deriv (deriv U) x - κ * deriv V x)
    (φ'' := fun x => -(-(c * deriv (deriv U) x) - (deriv U x * (1 - U x - a * V x) +
      U x * (-deriv U x - a * deriv V x))) - κ * deriv (deriv V) x)
    (m := m) (D := 1) (p := c) (ξ₀ := ξ₀)
    (fun x => (hU1' x).neg.sub ((hV1 x).const_mul κ))
    (fun x => (hU3 x).neg.sub ((hV1' x).const_mul κ)) zero_le_one hmpos
    (fun x hx => by
      have h1 := keyZ x
      have hU := hξ4 x hx.le
      have hU1x := (hUb x).2
      have hV := (hVb x).1
      have hV1x := (hVb x).2
      have hμx := hμV x (hξL x hx.le)
      have hCx := hC₃ x (hξ3 x hx.le)
      have hV' := (hmono x).2
      have hκs : κ ≤ a * μ / (2 * C₄') := min_le_left _ _
      have e : 1 * (-(-(c * deriv (deriv U) x) - (deriv U x * (1 - U x - a * V x) +
          U x * (-deriv U x - a * deriv V x))) - κ * deriv (deriv V) x) +
          c * (-deriv (deriv U) x - κ * deriv V x) - m x * (-deriv U x - κ * V x) =
          -(a * U x * deriv V x) - κ * (deriv (deriv V) x + c * deriv V x - m x * V x) := by
        linear_combination h1
      rw [e]
      -- `−(V'' + cV' − mV) ≤ C₄'V`
      have hLV : -(deriv (deriv V) x + c * deriv V x - m x * V x) ≤ C₄' * V x := by
        rw [eV x]
        have q1 : |c * deriv V x| ≤ |c| * C₃ * V x := by
          rw [abs_mul, abs_of_pos hV', mul_assoc]
          exact mul_le_mul_of_nonneg_left hCx (abs_nonneg c)
        have hrV : 0 ≤ r * V x := by positivity
        have hbU : 0 ≤ b * U x := by positivity
        have q3 : m x * V x ≤ (1 + a) * V x := by
          refine mul_le_mul_of_nonneg_right ?_ hV.le
          have : a * V x ≤ a * 1 := mul_le_mul_of_nonneg_left hV1x.le ha₀.le
          simp only [hm]; linarith
        have q4 : (c * deriv V x + r * V x * (1 - V x - b * U x)) / d ≤
            (|c| * C₃ * V x + r * V x) / d := by
          apply div_le_div_of_nonneg_right _ hd.le
          have : r * V x * (1 - V x - b * U x) ≤ r * V x * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hrV
          linarith [le_abs_self (c * deriv V x)]
        have e2 : -((-(c * deriv V x) - r * V x * (1 - V x - b * U x)) / d + c * deriv V x -
            m x * V x) = (c * deriv V x + r * V x * (1 - V x - b * U x)) / d -
            c * deriv V x + m x * V x := by ring
        rw [e2, hC₄']
        have e3 : ((|c| * C₃ + r) / d + |c| * C₃ + 1 + a) * V x =
            (|c| * C₃ * V x + r * V x) / d + |c| * C₃ * V x + (1 + a) * V x := by ring
        rw [e3]
        linarith [neg_abs_le (c * deriv V x), q1]
      have t1 : 3 / 4 * deriv V x ≤ U x * deriv V x :=
        mul_le_mul_of_nonneg_right hU.le hV'.le
      have t2 : a * (3 / 4 * (μ * V x)) ≤ a * (U x * deriv V x) :=
        mul_le_mul_of_nonneg_left (by linarith) ha₀.le
      have h5 : κ * (C₄' * V x) ≤ a * μ / (2 * C₄') * (C₄' * V x) :=
        mul_le_mul_of_nonneg_right hκs (by positivity)
      have h6 : a * μ / (2 * C₄') * (C₄' * V x) = a * μ * V x / 2 := by
        field_simp
      have h7 := mul_le_mul_of_nonneg_left hLV hκ0.le
      have h8 : 0 ≤ a * μ * V x := by positivity
      linarith)
    (by
      have : κ * V ξ₀ ≤ -deriv U ξ₀ := by
        have := min_le_right (a * μ / (2 * C₄')) (-deriv U ξ₀ / V ξ₀)
        rw [← hκ, le_div_iff₀ (hVb ξ₀).1] at this
        exact this
      linarith)
    (fun ε hε => by
      have h1 : Tendsto (fun x => κ * V x) atBot (𝓝 0) := by
        simpa using hVbot.const_mul κ
      filter_upwards [h1.eventually (gt_mem_nhds hε)] with x hx
      have := (hmono x).1
      linarith)
  refine ⟨max (1 / κ) (1 / μ), ξ₀, fun x hx => ⟨?_, ?_⟩⟩
  · have h := hφ x hx
    have h1 : V x ≤ 1 / κ * (-deriv U x) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hκ0]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [(hmono x).1]))
  · have h := hμV x (hξL x hx)
    have h1 : V x ≤ 1 / μ * deriv V x := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hμ]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hmono x).2.le)

/-- On a compact interval, a continuous function is bounded by a multiple of a positive
continuous function. -/
theorem exists_le_mul_on_Icc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ x, 0 < g x) (x₁ x₂ : ℝ) : ∃ K, ∀ x ∈ Icc x₁ x₂, f x ≤ K * g x := by
  rcases le_or_gt x₁ x₂ with h | h
  · obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h)
      ((hf.div hg fun x => (hg0 x).ne').continuousOn)
    refine ⟨f y / g y, fun x hx => ?_⟩
    have := hy hx
    simp only [Set.mem_ofPred_eq, Pi.div_apply] at this
    rwa [div_le_iff₀ (hg0 x)] at this
  · exact ⟨0, fun x hx => absurd (hx.1.trans hx.2) (not_le.2 h)⟩

/-- **Ratio bounds** (`b > 1`). For a strictly monotone wave of speed
`c > 2√(1 − a)`: `UV ≤ K(−U')`, `V(1 − V) ≤ KV'`, `UV ≤ KV'` on `ℝ`. -/
theorem lvWave_ratio_bounds (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc : 2 * Real.sqrt (1 - a) < c) (hw : IsLVTravelingWave d r a b c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    ∃ K, ∀ ξ, U ξ * V ξ ≤ K * (-deriv U ξ) ∧ V ξ * (1 - V ξ) ≤ K * deriv V ξ ∧
      U ξ * V ξ ≤ K * deriv V ξ := by
  obtain ⟨-, -, hUb, hVb⟩ := LV.lvWave_bounds hw hmono
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb.le]
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb.le]
  rw [hus] at hUb
  rw [hvs] at hVb
  obtain ⟨Kp, ξp, hR⟩ := lvWave_right_ratio hd hr ha₀ ha₁ hb hc hw hmono
  obtain ⟨Km, ξm, hL⟩ := lvWave_left_ratio hd hr ha₀ ha₁ hb hw hmono
  have hU1c : Continuous (deriv U) := hw.1.continuous_deriv (by norm_num)
  have hV1c : Continuous (deriv V) := hw.2.1.continuous_deriv (by norm_num)
  have hUc : Continuous U := hw.1.continuous
  have hVc : Continuous V := hw.2.1.continuous
  obtain ⟨K₁, hK₁⟩ := exists_le_mul_on_Icc (f := fun x => U x * V x)
    (g := fun x => -deriv U x) (by fun_prop) (by fun_prop)
    (fun x => by linarith [(hmono x).1]) ξm ξp
  obtain ⟨K₂, hK₂⟩ := exists_le_mul_on_Icc (f := fun x => V x * (1 - V x)) (g := deriv V)
    (by fun_prop) hV1c (fun x => (hmono x).2) ξm ξp
  obtain ⟨K₃, hK₃⟩ := exists_le_mul_on_Icc (f := fun x => U x * V x) (g := deriv V)
    (by fun_prop) hV1c (fun x => (hmono x).2) ξm ξp
  set K := max (max Kp Km) (max K₁ (max K₂ K₃)) with hK
  have hKp : Kp ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKm : Km ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK1 : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2 : K₂ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK3 : K₃ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨K, fun x => ?_⟩
  have hU0 := (hUb x).1
  have hU1 := (hUb x).2
  have hV0 := (hVb x).1
  have hV1 := (hVb x).2
  have hnU : 0 < -deriv U x := by linarith [(hmono x).1]
  have hpV := (hmono x).2
  have hUV : U x * V x ≤ V x := by nlinarith
  have hUV' : U x * V x ≤ U x := by nlinarith
  have hVW : V x * (1 - V x) ≤ V x := by nlinarith
  have hVW' : V x * (1 - V x) ≤ 1 - V x := by nlinarith
  rcases le_or_gt x ξm with h1 | h1
  · obtain ⟨a1, a2⟩ := hL x h1
    refine ⟨hUV.trans (a1.trans (mul_le_mul_of_nonneg_right hKm hnU.le)),
      hVW.trans (a2.trans (mul_le_mul_of_nonneg_right hKm hpV.le)),
      hUV.trans (a2.trans (mul_le_mul_of_nonneg_right hKm hpV.le))⟩
  rcases le_or_gt ξp x with h2 | h2
  · obtain ⟨a1, a2, a3⟩ := hR x h2
    refine ⟨hUV'.trans (a3.trans (mul_le_mul_of_nonneg_right hKp hnU.le)),
      hVW'.trans (a1.trans (mul_le_mul_of_nonneg_right hKp hpV.le)),
      hUV'.trans (a2.trans (mul_le_mul_of_nonneg_right hKp hpV.le))⟩
  have hx : x ∈ Icc ξm ξp := ⟨h1.le, h2.le⟩
  refine ⟨(hK₁ x hx).trans (mul_le_mul_of_nonneg_right hK1 hnU.le),
    (hK₂ x hx).trans (mul_le_mul_of_nonneg_right hK2 hpV.le),
    (hK₃ x hx).trans (mul_le_mul_of_nonneg_right hK3 hpV.le)⟩

end GirardinLam.Internal

end
