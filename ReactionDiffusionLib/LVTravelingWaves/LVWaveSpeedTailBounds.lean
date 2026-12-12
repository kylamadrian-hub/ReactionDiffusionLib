/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.LVWaveRiccatiDecay
public import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound
public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSuperBGtOneConsts
public import ReactionDiffusionLib.LVTravelingWaves.LVWaveEntireDefs
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# A given Lotka–Volterra wave: bounds, minimal speed, tails

Let `(U, V)` satisfy `IsLVTravelingWave d r a b c₀ U V` with `U' < 0 < V'` (strict
monotonicity is a hypothesis). In the cooperative variables `(U, W) = (U, 1 − V)`:

* `lvWave_coopForm`: the profile equations with `F₁ = lvF₁ a`, `F₂ = lvF₂ r b`;
* `lvWave_bounds`: `0 < U < u⋆`, `0 < V`, `v⋆ < V < 1`;
* `lvWave_two_sqrt_le_speed`: `c₀ ≥ 2√(1 − a)`;
* `lvWave_right_riccati_decay`: for `c > c₀`, there are `s₁ > λ_c`, `ξ_R`, `C_U`, `ν₀`, `M₀`
  with `U' ≤ −s₁U` on `[ξ_R, ∞)`, `U ≤ C_U e^{−s₁ξ}` and `1 − V ≤ M₀ e^{−ν₀ξ}` on `[0, ∞)`;
* `lvWave_left_riccati` (`b > 1`): `μ V ≤ V'` on some `(−∞, ξ_L]`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- **The cooperative form** of the wave equations. -/
theorem lvWave_coopForm {d r a b c₀ : ℝ} {U V : ℝ → ℝ} (h : IsLVTravelingWave d r a b c₀ U V) :
    (∀ x, deriv (deriv U) x + c₀ * deriv U x + lvF₁ a (U x) (1 - V x) = 0) ∧
    (∀ x, d * -deriv (deriv V) x + c₀ * -deriv V x + lvF₂ r b (U x) (1 - V x) = 0) := by
  obtain ⟨-, -, heU, heV, -⟩ := h
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold lvF₁; linear_combination heU x
  · unfold lvF₂; linear_combination -(heV x)

/-- `v⋆ ≥ 0`. -/
theorem lvVStar_nonneg {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) : 0 ≤ lvVStar a b := by
  unfold lvVStar
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact div_nonneg (by linarith) (by nlinarith)

/-- **Bounds** of a strictly monotone wave. -/
theorem lvWave_bounds {d r a b c₀ : ℝ} {U V : ℝ → ℝ} (h : IsLVTravelingWave d r a b c₀ U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    StrictAnti U ∧ StrictMono V ∧ (∀ x, 0 < U x ∧ U x < lvUStar a b) ∧
      ∀ x, lvVStar a b < V x ∧ V x < 1 := by
  have hUbot := h.2.2.2.2.1
  have hVbot := h.2.2.2.2.2.1
  have hUtop := h.2.2.2.2.2.2.1
  have hVtop := h.2.2.2.2.2.2.2
  have hUs : StrictAnti U := strictAnti_of_deriv_neg fun x => (hmono x).1
  have hVs : StrictMono V := strictMono_of_deriv_pos fun x => (hmono x).2
  refine ⟨hUs, hVs, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt (hUs.antitone.le_of_tendsto hUtop (x + 1)) (hUs (lt_add_one x))
  · exact lt_of_lt_of_le (hUs (sub_one_lt x)) (hUs.antitone.ge_of_tendsto hUbot (x - 1))
  · exact lt_of_le_of_lt (hVs.monotone.le_of_tendsto hVbot (x - 1)) (hVs (sub_one_lt x))
  · exact lt_of_lt_of_le (hVs (lt_add_one x)) (hVs.monotone.ge_of_tendsto hVtop (x + 1))

/-- The coefficient `q = 1 − U − aV` of the `U`-equation: continuous, `→ 1 − a` at `+∞`. -/
theorem lvWave_coeffU {d r a b c₀ : ℝ} {U V : ℝ → ℝ} (h : IsLVTravelingWave d r a b c₀ U V) :
    Continuous (fun x => 1 - U x - a * V x) ∧
      Tendsto (fun x => 1 - U x - a * V x) atTop (𝓝 (1 - a)) ∧
      ∀ x, deriv (deriv U) x + c₀ * deriv U x + (1 - U x - a * V x) * U x = 0 := by
  refine ⟨(continuous_const.sub h.1.continuous).sub (continuous_const.mul h.2.1.continuous),
    ?_, fun x => by linear_combination h.2.2.1 x⟩
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h.2.2.2.2.2.2.1 |>.sub
    (h.2.2.2.2.2.2.2.const_mul a)
  simpa using this

/-- **Minimal speed** for a strictly monotone wave: `c₀ ≥ 2√(1 − a)`. -/
theorem lvWave_two_sqrt_le_speed {d r a b c₀ : ℝ} {U V : ℝ → ℝ} (ha1 : a < 1)
    (h : IsLVTravelingWave d r a b c₀ U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    2 * Real.sqrt (1 - a) ≤ c₀ := by
  obtain ⟨hqc, hql, heq⟩ := lvWave_coeffU h
  obtain ⟨hU1, hU2⟩ := hasDerivAt_of_contDiff_two h.1
  have hb := (lvWave_bounds h hmono).2.2.1
  exact speed_ge (by linarith) hqc hql hU1 hU2 heq (fun x => (hb x).1.le) ⟨0, (hb 0).1.ne'⟩
    h.2.2.2.2.2.2.1

/-- **Right Riccati bound and decay of `W`** for a strictly monotone wave and a speed `c > c₀`. -/
theorem lvWave_right_riccati_decay {d r a b c₀ c lam Lam : ℝ} {U V : ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hcc : c₀ < c) (hsum : lam + Lam = c)
    (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam)
    (h : IsLVTravelingWave d r a b c₀ U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    ∃ s₁ ξR CU ν₀ M₀ : ℝ, lam < s₁ ∧ (∀ x, ξR ≤ x → deriv U x ≤ -(s₁ * U x)) ∧
      (∀ x, 0 ≤ x → U x ≤ CU * Real.exp (-(s₁ * x))) ∧ 0 < ν₀ ∧
      ∀ x, 0 ≤ x → 1 - V x ≤ M₀ * Real.exp (-(ν₀ * x)) := by
  have hκ : 0 < 1 - a := by linarith
  have hspeed := lvWave_two_sqrt_le_speed ha1 h hmono
  have hsq := Real.sqrt_nonneg (1 - a)
  -- `λ < √(1 − a) ≤ c₀/2`
  have hlsq : lam < Real.sqrt (1 - a) := by
    rw [Real.lt_sqrt hlam.le]; nlinarith
  have hc₀ : 0 < c₀ := by linarith
  have hcc0 : 0 < c - c₀ := by linarith
  -- `s₁ = λ + t`
  obtain ⟨t, ⟨ht0, ht1⟩, ht2⟩ := ((eventually_pos_le (by linarith :
    (0 : ℝ) < (Real.sqrt (1 - a) - lam) / 2)).and (eventually_mul_le c₀ (by positivity :
    (0 : ℝ) < (c - c₀) * lam / 2))).exists
  set s₁ := lam + t with hs₁
  have hs₁0 : 0 < s₁ := by linarith
  have hs₁c : s₁ ≤ c₀ / 2 := by linarith
  have hp0 : lam ^ 2 - c * lam + (1 - a) = 0 := by rw [← hsum, ← hprod]; ring
  have hp : 0 < s₁ ^ 2 - c₀ * s₁ + (1 - a) := by
    have : s₁ ^ 2 - c₀ * s₁ + (1 - a) =
        (lam ^ 2 - c * lam + (1 - a)) + (c - c₀) * lam + t * (2 * lam + t) - t * c₀ := by
      rw [hs₁]; ring
    rw [this, hp0]
    have := mul_pos ht0 (show 0 < 2 * lam + t by linarith)
    have := mul_pos hcc0 hlam
    linarith
  obtain ⟨hqc, hql, heq⟩ := lvWave_coeffU h
  obtain ⟨hU1, hU2⟩ := hasDerivAt_of_contDiff_two h.1
  obtain ⟨hV1, hV2⟩ := hasDerivAt_of_contDiff_two h.2.1
  obtain ⟨-, -, hbU, hbV⟩ := lvWave_bounds h hmono
  -- right Riccati bound
  obtain ⟨ξR, -, hR⟩ := right_riccati hU1 hU2 heq (fun x => (hbU x).1) (fun x => (hmono x).1)
    hql hs₁0 hs₁c hp
  have hR' : ∀ x, ξR ≤ x → deriv U x ≤ -(s₁ * U x) := fun x hx => by
    have h1 := hR x hx
    rw [← neg_div, le_div_iff₀ (hbU x).1] at h1
    linarith
  obtain ⟨CU, -, hCU⟩ := right_exp_bound hs₁0.le hU1 (fun x => (hbU x).1)
    (fun x => (hbU x).2.le) hR
  -- decay of `W`
  have hW1 : ∀ x, HasDerivAt (fun x => 1 - V x) (-deriv V x) x := fun x =>
    by simpa using (hV1 x).const_sub 1
  have hW2 : ∀ x, HasDerivAt (fun x => -deriv V x) (-deriv (deriv V) x) x := fun x =>
    (hV2 x).neg
  have hvs := lvVStar_nonneg (b := b) ha0 ha1
  obtain ⟨M₀, hM₀⟩ := decay_W hd hr hb hc₀.le hs₁0 hW1 hW2
    (fun x => by linear_combination -(h.2.2.2.1 x))
    (fun x => ⟨by linarith [(hbV x).2], by linarith [(hbV x).1]⟩) (fun x => (hbU x).1.le) hCU
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h.2.2.2.2.2.2.2)
  refine ⟨s₁, ξR, CU, _, M₀, by linarith, hR', hCU, lt_min (by linarith)
    (Real.sqrt_pos.2 (by positivity)), hM₀⟩

/-- **Left Riccati bound** for a strictly monotone wave with `b > 1`: `μ V ≤ V'` on a left
half-line. -/
theorem lvWave_left_riccati {d r a b c₀ : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r) (hb : 1 < b)
    (h : IsLVTravelingWave d r a b c₀ U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) :
    ∃ μ, 0 < μ ∧ ∃ ξL, ∀ x, x ≤ ξL → μ * V x ≤ deriv V x := by
  obtain ⟨hV1, hV2⟩ := hasDerivAt_of_contDiff_two h.2.1
  obtain ⟨-, -, -, hbV⟩ := lvWave_bounds h hmono
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb.le]
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb.le]
  have hVpos : ∀ x, 0 < V x := fun x => by have := (hbV x).1; rwa [hvs] at this
  set g : ℝ → ℝ := fun x => r / d * (b * U x + V x - 1) with hg
  have hglim : Tendsto g atBot (𝓝 (r * (b - 1) / d)) := by
    have := (((h.2.2.2.2.1.const_mul b).add h.2.2.2.2.2.1).sub_const 1).const_mul (r / d)
    rw [hus, hvs] at this
    convert this using 2
    simp only [add_zero]; ring
  have hz : ∀ x, HasDerivAt (fun x => deriv V x / V x)
      (-(deriv V x / V x) ^ 2 - c₀ / d * (deriv V x / V x) + g x) x := by
    intro x
    have hne := (hVpos x).ne'
    refine ((hV2 x).div (hV1 x) hne).congr_deriv ?_
    have hv2 : deriv (deriv V) x =
        (-(c₀ * deriv V x) - r * V x * (1 - V x - b * U x)) / d := by
      field_simp; linarith [h.2.2.2.1 x]
    rw [hv2, hg]
    field_simp
    ring
  obtain ⟨μ, hμ, ξL, hL⟩ := left_riccati (z := fun x => deriv V x / V x)
    (by positivity : 0 < r * (b - 1) / d) hz (fun x => rfl)
    (fun x => div_pos (hmono x).2 (hVpos x)) hglim
  refine ⟨μ, hμ, ξL, fun x hx => ?_⟩
  have := hL x hx
  rwa [le_div_iff₀ (hVpos x)] at this

end ReactionDiffusionLib.LV

end
