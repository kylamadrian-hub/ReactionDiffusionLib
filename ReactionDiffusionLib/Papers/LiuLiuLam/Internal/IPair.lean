/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReactionDiffusionLib.LVTravelingWaves.LVWaveSpeedTailBounds
import ReactionDiffusionLib.LVTravelingWaves.LVWaveRiccatiDecay
import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound
import ReactionDiffusionLib.Foundations.LinearODETools.AntitoneGlueChoices
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# An enlarged wave pair for a faster speed (weak competition)

Let `(U, V)` be a strictly monotone wave of the Lotka–Volterra competition system
`U'' + cU' + U(1 − U − aV) = 0`, `dV'' + cV' + rV(1 − V − bU) = 0`, `0 < a, b < 1`,
connecting `(k₁, k₂)` at `−∞` to `(0, 1)` at `+∞`, with `c > 0`, and let `c' > c`. For small
constants `p, q₀ > 0` with `ap < q₀ < p/b` and a fixed `θ > 0`, the pair
`Ū = min(U + q₀, (1 + θ)U)`, `V̲ = V − p` satisfies, at speed `c'`, the inequalities of a
super-solution in `u` and a sub-solution in `v` (branch by branch for `Ū`).

With `m = −U' > 0`, `g = 1 − U − aV`, `h = 1 − V − bU`, the residuals are
`−(c' − c)m + q₀g + (U + q₀)(ap − q₀)` (branch `U + q₀`),
`(1 + θ)(−(c' − c)m + U(ap − θU))` (branch `(1 + θ)U`), and
`(c' − c)V' + r((V − p)(p − bΔ) − ph)` with `Δ = Ū − U ∈ [0, q₀]` (for `V − p`).
The analytic input is the ratio bound `−U' ≥ μ₀U` on every right half-line (compactness and the
Riccati equation `w' = w² − cw + g` for `w = −U'/U`); the Riccati equation also bounds `w`
from above, which gives an exponential lower bound for `U`.

## Main statements

* `LiuLiuLam.Internal.PartI.ratio_le_of_riccati`
* `LiuLiuLam.Internal.PartI.lvWave_exp_lower`
* `LiuLiuLam.Internal.PartI.lvWave_ratio_lower`
* `LiuLiuLam.Internal.PartI.exists_enlargedPair`
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.LV ReactionDiffusionLib.ODE

/-- The Riccati equation of `w = −U'/U` for a positive solution of `U'' + cU' + qU = 0`. -/
theorem hasDerivAt_neg_ratio {U U' U'' q : ℝ → ℝ} {c : ℝ}
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (heq : ∀ x, U'' x + c * U' x + q x * U x = 0) (hpos : ∀ x, 0 < U x) (x : ℝ) :
    HasDerivAt (fun y => -(U' y / U y))
      ((-(U' x / U x)) ^ 2 - c * (-(U' x / U x)) + q x) x := by
  have hd := ((hU' x).div (hU x) (hpos x).ne').neg
  convert hd using 1
  have hU'' : U'' x = -(c * U' x) - q x * U x := by linarith [heq x]
  have hUx := (hpos x).ne'
  rw [hU'']
  field_simp
  ring

/-- **Upper ratio bound.** For a positive solution of `U'' + cU' + qU = 0` with `c > 0` and
`q ≥ −a` (`a > 0`): `−U'/U ≤ 2c + 2 + a` everywhere (otherwise `w = −U'/U` blows up). -/
theorem ratio_le_of_riccati {U U' U'' q : ℝ → ℝ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (heq : ∀ x, U'' x + c * U' x + q x * U x = 0) (hpos : ∀ x, 0 < U x)
    (hq : ∀ x, -a ≤ q x) : ∀ x, -(U' x / U x) ≤ 2 * c + 2 + a := by
  intro x₀
  by_contra hlt
  push Not at hlt
  set w : ℝ → ℝ := fun y => -(U' y / U y) with hw
  set K := 2 * c + 2 + a with hK
  have hwd : ∀ x, HasDerivAt w (w x ^ 2 - c * w x + q x) x :=
    hasDerivAt_neg_ratio hU hU' heq hpos
  have hgrow : ∀ y, K ≤ w y → w y ^ 2 / 2 ≤ w y ^ 2 - c * w y + q y := by
    intro y hy
    have h1 : 1 + a / 2 ≤ w y / 2 - c := by linarith
    have h2 : 2 + a ≤ w y := by linarith
    have h3 : (2 + a) * (1 + a / 2) ≤ w y * (w y / 2 - c) :=
      mul_le_mul h2 h1 (by positivity) (by linarith)
    nlinarith [hq y]
  have hstay : ∀ x, x₀ ≤ x → K ≤ w x := by
    intro x hx
    have := image_le_of_deriv_right_lt_deriv_boundary (a := x₀) (b := x)
      (f := fun y => K - w y) (f' := fun y => -(w y ^ 2 - c * w y + q y))
      (B := fun _ => 0) (B' := fun _ => 0)
      (fun y _ => ((hwd y).const_sub K).continuousAt.continuousWithinAt)
      (fun y _ => ((hwd y).const_sub K).hasDerivWithinAt.congr_deriv (by ring))
      (by linarith) (fun _ => hasDerivAt_const _ _)
      (fun y _ hyB => by
        have hwy : w y = K := by linarith
        have := hgrow y hwy.ge
        have : 0 < w y ^ 2 / 2 := by rw [hwy]; positivity
        linarith)
      ⟨hx, le_rfl⟩
    linarith
  refine riccati_blowup (f := fun y => w y / 2) (f' := fun y => (w y ^ 2 - c * w y + q y) / 2)
    (x₀ := x₀) (fun x _ => (hwd x).div_const 2) (fun x hx => ?_) ?_
  · have := hgrow x (hstay x hx)
    have e : (w x / 2) ^ 2 = w x ^ 2 / 4 := by ring
    rw [e]
    linarith
  · linarith

/-- From `−U'/U ≤ K`: `U(0)e^{−Kξ} ≤ U(ξ)` for `ξ ≥ 0`. -/
theorem exp_lower_of_ratio_le {U U' : ℝ → ℝ} {K : ℝ} (hU : ∀ x, HasDerivAt U (U' x) x)
    (hpos : ∀ x, 0 < U x) (hK : ∀ x, -(U' x / U x) ≤ K) :
    ∀ ξ, 0 ≤ ξ → U 0 * exp (-(K * ξ)) ≤ U ξ := by
  have hφ : ∀ x, HasDerivAt (fun y => U y * exp (K * y))
      (U' x * exp (K * x) + U x * (exp (K * x) * K)) x := by
    intro x
    have he : HasDerivAt (fun y => exp (K * y)) (exp (K * x) * K) x := by
      have := ((hasDerivAt_id x).const_mul K).exp
      simpa using this
    exact (hU x).mul he
  have hmono : Monotone fun y => U y * exp (K * y) := by
    refine monotone_of_deriv_nonneg (fun x => (hφ x).differentiableAt) fun x => ?_
    rw [(hφ x).deriv]
    have h1 : -U' x ≤ K * U x := by
      have := hK x
      rw [← neg_div, div_le_iff₀ (hpos x)] at this
      linarith
    have : 0 ≤ U' x + K * U x := by linarith
    have e : U' x * exp (K * x) + U x * (exp (K * x) * K) = (U' x + K * U x) * exp (K * x) := by
      ring
    rw [e]
    positivity
  intro ξ hξ
  have h := hmono hξ
  simp only [mul_zero, exp_zero, mul_one] at h
  have e : U ξ = U ξ * exp (K * ξ) * exp (-(K * ξ)) := by
    rw [mul_assoc, ← exp_add]; simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

/-- A continuous positive function has a positive lower bound on every compact interval. -/
theorem exists_pos_le_on_Icc {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x)
    (x₁ x₂ : ℝ) : ∃ μ > (0 : ℝ), ∀ x ∈ Icc x₁ x₂, μ ≤ f x := by
  by_cases h : x₁ ≤ x₂
  · obtain ⟨x₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h) hf.continuousOn
    exact ⟨f x₀, hpos _, fun x hx => hmin hx⟩
  · exact ⟨1, one_pos, fun x hx => absurd (hx.1.trans hx.2) h⟩

variable {d r a b c : ℝ} {U V : ℝ → ℝ}

/-- **Exponential lower bound** of the `U`-profile of a strictly monotone wave (`0 < a < 1`,
`c > 0`): `κe^{−Lξ} ≤ U(ξ)` on `[0, ∞)`. -/
theorem lvWave_exp_lower (ha0 : 0 < a) (hc : 0 < c) (hw : IsLVTravelingWave d r a b c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) (hU1 : ∀ ξ, U ξ ≤ 1) :
    ∃ L κ : ℝ, 0 ≤ L ∧ 0 < κ ∧ ∀ ξ, 0 ≤ ξ → κ * exp (-(L * ξ)) ≤ U ξ := by
  obtain ⟨-, -, hbU, hbV⟩ := lvWave_bounds hw hmono
  obtain ⟨-, -, heq⟩ := lvWave_coeffU hw
  obtain ⟨hU1', hU2'⟩ := hasDerivAt_of_contDiff_two hw.1
  have hK := ratio_le_of_riccati hc ha0 hU1' hU2' heq (fun x => (hbU x).1) (fun x => by
    have := hU1 x; have := (hbV x).2; nlinarith)
  exact ⟨_, _, by linarith, (hbU 0).1, exp_lower_of_ratio_le hU1' (fun x => (hbU x).1) hK⟩

/-- **Lower ratio bound** on a right half-line: `μ U ≤ −U'` on `[ξ_L, ∞)`, for a strictly
monotone wave with `a < 1`, `c > 0`, `U ≤ 1`. -/
theorem lvWave_ratio_lower (ha1 : a < 1) (hc : 0 < c)
    (hw : IsLVTravelingWave d r a b c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ)
    (hU1 : ∀ ξ, U ξ ≤ 1) (ξL : ℝ) : ∃ μ > (0 : ℝ), ∀ ξ, ξL ≤ ξ → μ * U ξ ≤ -deriv U ξ := by
  obtain ⟨-, -, hbU, -⟩ := lvWave_bounds hw hmono
  obtain ⟨-, hql, heq⟩ := lvWave_coeffU hw
  obtain ⟨hU1', hU2'⟩ := hasDerivAt_of_contDiff_two hw.1
  set s₁ := min (c / 2) ((1 - a) / (2 * c)) with hs₁
  have hs₁0 : 0 < s₁ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hcs : c * s₁ ≤ (1 - a) / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (c / 2) ((1 - a) / (2 * c))) hc.le
    have e : c * ((1 - a) / (2 * c)) = (1 - a) / 2 := by field_simp
    linarith
  obtain ⟨ξR, -, hR⟩ := right_riccati hU1' hU2' heq (fun x => (hbU x).1) (fun x => (hmono x).1)
    hql hs₁0 (min_le_left _ _) (by nlinarith)
  obtain ⟨m₀, hm₀, hm⟩ := exists_pos_le_on_Icc (f := fun x => -deriv U x)
    (hw.1.continuous_deriv (by norm_num)).neg (fun x => neg_pos.2 (hmono x).1) ξL ξR
  refine ⟨min s₁ m₀, lt_min hs₁0 hm₀, fun ξ hξ => ?_⟩
  have hU0 := (hbU ξ).1
  by_cases h : ξR ≤ ξ
  · have h1 := hR ξ h
    rw [← neg_div, le_div_iff₀ hU0] at h1
    have := mul_le_mul_of_nonneg_right (min_le_left s₁ m₀) hU0.le
    linarith
  · push Not at h
    have h1 := hm ξ ⟨hξ, h.le⟩
    have h2 := mul_le_mul_of_nonneg_right (min_le_right s₁ m₀) hU0.le
    have h3 : m₀ * U ξ ≤ m₀ := by nlinarith [hU1 ξ]
    linarith

/-- **The enlarged pair.** For a strictly monotone wave `(U, V)` of speed `c > 0`
(`0 < a, b < 1`), a faster speed `c' > c` and `η > 0`, there are `0 < p ≤ η`, `0 < q₀ ≤ η`,
`θ > 0` with `ap < q₀`, `bq₀ < p` such that, at speed `c'`, the branch `U + q₀` of
`Ū = min(U + q₀, (1 + θ)U)` is a super-solution of the `u`-equation (with `v = V − p`) where
`q₀ ≤ θU`, the branch `(1 + θ)U` is one where `θU ≤ q₀`, and `V − p` is a sub-solution of the
`v`-equation (with `u = Ū`) everywhere. Moreover `0 < U`, `U + q₀ ≤ 1`, `p < V ≤ 1`. -/
theorem exists_enlargedPair (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) {c' : ℝ} (hw : IsLVTravelingWave d r a b c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) (hc : 0 < c) (hcc : c < c') {η : ℝ}
    (hη : 0 < η) :
    ∃ p q₀ θ : ℝ, 0 < p ∧ p ≤ η ∧ 0 < q₀ ∧ q₀ ≤ η ∧ 0 < θ ∧ a * p < q₀ ∧ b * q₀ < p ∧
      (∀ ξ, 0 < U ξ ∧ U ξ + q₀ ≤ 1) ∧ (∀ ξ, p < V ξ ∧ V ξ ≤ 1) ∧
      (∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + c' * deriv U ξ +
          (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0) ∧
      (∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
          (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0) ∧
      (∀ ξ, 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
          r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ))) := by
  obtain ⟨hUa, -, hbU, hbV⟩ := lvWave_bounds hw hmono
  have hab : a * b < 1 := by nlinarith
  have hk₁ : lvUStar a b = (1 - a) / (1 - a * b) := by simp [lvUStar, not_le.2 hb1]
  have hk₂ : lvVStar a b = (1 - b) / (1 - a * b) := by simp [lvVStar, not_le.2 hb1]
  have hk₁1 : lvUStar a b < 1 := by rw [hk₁, div_lt_one (by linarith)]; nlinarith
  have hk₁0 : 0 < lvUStar a b := by rw [hk₁]; exact div_pos (by linarith) (by linarith)
  have hk₂0 : 0 < lvVStar a b := by rw [hk₂]; exact div_pos (by linarith) (by linarith)
  have hne : 1 - a * b ≠ 0 := by linarith
  have hsum1 : lvUStar a b + a * lvVStar a b = 1 := by
    rw [hk₁, hk₂, mul_div_assoc', ← add_div, div_eq_one_iff_eq hne]; ring
  have hsum2 : lvVStar a b + b * lvUStar a b = 1 := by
    rw [hk₁, hk₂, mul_div_assoc', ← add_div, div_eq_one_iff_eq hne]; ring
  set k₁ := lvUStar a b with hk₁d
  set k₂ := lvVStar a b with hk₂d
  have hU0 : ∀ ξ, 0 < U ξ := fun ξ => (hbU ξ).1
  have hU1 : ∀ ξ, U ξ < 1 := fun ξ => (hbU ξ).2.trans hk₁1
  have hVk : ∀ ξ, k₂ < V ξ := fun ξ => (hbV ξ).1
  have hV1 : ∀ ξ, V ξ < 1 := fun ξ => (hbV ξ).2
  have hUeq := hw.2.2.1
  have hVeq := hw.2.2.2.1
  -- the ratio `q₀ / p = Q`
  set Q := (1 + a * b) / (2 * b) with hQd
  have hQ0 : 0 < Q := by positivity
  have hbQ : b * Q = (1 + a * b) / 2 := by rw [hQd]; field_simp
  have hQa : a < Q := by
    rw [hQd, lt_div_iff₀ (by positivity)]; nlinarith
  have hbQ1 : b * Q < 1 := by rw [hbQ]; linarith
  -- the left cut `ξ_L`: `Q g ≤ (Q − a) U` on `(−∞, ξ_L]`
  have hlimL : Tendsto (fun ξ => (Q - a) * U ξ - Q * (1 - U ξ - a * V ξ)) atBot
      (𝓝 ((Q - a) * k₁)) := by
    have := (hw.2.2.2.2.1.const_mul (Q - a)).sub
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hw.2.2.2.2.1).sub
        (hw.2.2.2.2.2.1.const_mul a)).const_mul Q)
    convert this using 2
    rw [show 1 - k₁ - a * k₂ = 0 by linarith]
    ring
  obtain ⟨ξL, hξL⟩ := eventually_atBot.1
    (hlimL.eventually (lt_mem_nhds (mul_pos (sub_pos.2 hQa) hk₁0)))
  -- the cuts `ξ₁, ξ₂`: `h < k₂(1 − bQ)/2` outside `[ξ₁, ξ₂]`
  have hβ : 0 < k₂ * (1 - b * Q) / 2 := by
    have := sub_pos.2 hbQ1; positivity
  have hlimBot : Tendsto (fun ξ => 1 - V ξ - b * U ξ) atBot (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw.2.2.2.2.2.1).sub
      (hw.2.2.2.2.1.const_mul b)
    convert this using 2
    linarith
  have hlimTop : Tendsto (fun ξ => 1 - V ξ - b * U ξ) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw.2.2.2.2.2.2.2).sub
      (hw.2.2.2.2.2.2.1.const_mul b)
    convert this using 2
    ring
  obtain ⟨ξ₁, hξ₁⟩ := eventually_atBot.1 (hlimBot.eventually (gt_mem_nhds hβ))
  obtain ⟨ξ₂, hξ₂⟩ := eventually_atTop.1 (hlimTop.eventually (gt_mem_nhds hβ))
  -- the ratio bound and the lower bound of `V'` on `[ξ₁, ξ₂]`
  obtain ⟨μ₀, hμ₀, hμ⟩ := lvWave_ratio_lower ha1 hc hw hmono (fun ξ => (hU1 ξ).le) ξL
  obtain ⟨n₀, hn₀, hn⟩ := exists_pos_le_on_Icc (f := deriv V)
    (hw.2.1.continuous_deriv (by norm_num)) (fun x => (hmono x).2) ξ₁ ξ₂
  have hcc0 : 0 < c' - c := by linarith
  set θ := (c' - c) * μ₀ with hθd
  have hθ : 0 < θ := mul_pos hcc0 hμ₀
  -- the scale `s = p`, `q₀ = sQ`
  obtain ⟨s, ⟨hs0, hsη⟩, hsQ, hsk, hsQ1, hsL, hsa, hsr⟩ :=
    ((eventually_pos_le hη).and ((eventually_mul_le Q hη).and
      ((eventually_mul_le 1 (half_pos hk₂0)).and ((eventually_mul_le Q (sub_pos.2 hk₁1)).and
      ((eventually_mul_le Q (half_pos (mul_pos hθ (hU0 ξL)))).and
      ((eventually_mul_le a (mul_pos hcc0 hμ₀)).and
        (eventually_mul_le r (mul_pos hcc0 hn₀)))))))).exists
  have hQa0 : 0 < Q - a := sub_pos.2 hQa
  refine ⟨s, s * Q, θ, hs0, hsη, by positivity, hsQ, hθ, ?_, ?_, fun ξ => ⟨hU0 ξ, ?_⟩,
    fun ξ => ⟨?_, (hV1 ξ).le⟩, ?_, ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left hQa hs0]
  · nlinarith [mul_lt_mul_of_pos_left hbQ1 hs0]
  · linarith [(hbU ξ).2]
  · linarith [hVk ξ]
  · -- the branch `U + q₀`
    intro ξ hξ
    have e := hUeq ξ
    have hm := (hmono ξ).1
    have key : deriv (deriv U) ξ + c' * deriv U ξ +
        (U ξ + s * Q) * (1 - (U ξ + s * Q) - a * (V ξ - s)) =
        (c' - c) * deriv U ξ + s * (Q * (1 - U ξ - a * V ξ) - (Q - a) * U ξ) -
          s * Q * (s * (Q - a)) := by
      linear_combination e
    rw [key]
    have h4 : 0 ≤ s * Q * (s * (Q - a)) := by positivity
    by_cases hL : ξ ≤ ξL
    · have := hξL ξ hL
      have h1 : (c' - c) * deriv U ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcc0.le hm.le
      have h2 : s * (Q * (1 - U ξ - a * V ξ) - (Q - a) * U ξ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs0.le (by linarith)
      linarith
    · push Not at hL
      have h1 := hμ ξ hL.le
      have h5 : (c' - c) * (μ₀ * U ξ) ≤ (c' - c) * (-deriv U ξ) :=
        mul_le_mul_of_nonneg_left h1 hcc0.le
      have e2 : θ * U ξ = (c' - c) * (μ₀ * U ξ) := by rw [hθd]; ring
      have hg : Q * (1 - U ξ - a * V ξ) - (Q - a) * U ξ ≤ Q := by
        have : 0 < a * V ξ := mul_pos ha0 (by linarith [hVk ξ])
        nlinarith [hU0 ξ]
      have h3 := mul_le_mul_of_nonneg_left hg hs0.le
      linarith
  · -- the branch `(1 + θ)U`
    intro ξ hξ
    have hL : ξL ≤ ξ := by
      by_contra h
      push Not at h
      have h1 := mul_le_mul_of_nonneg_left (hUa.antitone h.le) hθ.le
      have := mul_pos hθ (hU0 ξL)
      linarith
    have e := hUeq ξ
    have key : (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
        (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - s)) =
        (1 + θ) * ((c' - c) * deriv U ξ + U ξ * (a * s - θ * U ξ)) := by
      linear_combination (1 + θ) * e
    rw [key]
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    have h1 := hμ ξ hL
    have h5 : (c' - c) * (μ₀ * U ξ) ≤ (c' - c) * (-deriv U ξ) :=
      mul_le_mul_of_nonneg_left h1 hcc0.le
    have h6 : s * a * U ξ ≤ (c' - c) * μ₀ * U ξ :=
      mul_le_mul_of_nonneg_right hsa (hU0 ξ).le
    have h7 : 0 ≤ θ * U ξ * U ξ := by have := hU0 ξ; positivity
    linarith
  · -- the `v`-component
    intro ξ
    set M := min (U ξ + s * Q) ((1 + θ) * U ξ) with hM
    have hMU : U ξ ≤ M := le_min (le_add_of_nonneg_right (by positivity))
      (le_mul_of_one_le_left (hU0 ξ).le (by linarith))
    have hMq : M ≤ U ξ + s * Q := min_le_left _ _
    have e := hVeq ξ
    have key : d * deriv (deriv V) ξ + c' * deriv V ξ +
        r * (V ξ - s) * (1 - (V ξ - s) - b * M) =
        (c' - c) * deriv V ξ + r * ((V ξ - s) * (s - b * (M - U ξ)) -
          s * (1 - V ξ - b * U ξ)) := by
      linear_combination e
    rw [key]
    have hV' := (hmono ξ).2
    have hVs : k₂ / 2 ≤ V ξ - s := by linarith [hVk ξ]
    have hbM : b * (M - U ξ) ≤ b * (s * Q) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
    have hA : k₂ / 2 * (s * (1 - b * Q)) ≤ (V ξ - s) * (s - b * (M - U ξ)) := by
      have : 0 ≤ s * (1 - b * Q) := mul_nonneg hs0.le (by linarith)
      exact mul_le_mul hVs (by linarith) this (by linarith)
    have hA0 : 0 ≤ (V ξ - s) * (s - b * (M - U ξ)) :=
      le_trans (by have := sub_pos.2 hbQ1; positivity) hA
    have er : r * ((V ξ - s) * (s - b * (M - U ξ)) - s * (1 - V ξ - b * U ξ)) =
        r * ((V ξ - s) * (s - b * (M - U ξ))) - r * (s * (1 - V ξ - b * U ξ)) := by ring
    rw [er]
    have hrA := mul_nonneg hr.le hA0
    by_cases hI : ξ₁ ≤ ξ ∧ ξ ≤ ξ₂
    · have h3 : (c' - c) * n₀ ≤ (c' - c) * deriv V ξ :=
        mul_le_mul_of_nonneg_left (hn ξ hI) hcc0.le
      have h4 : s * (1 - V ξ - b * U ξ) ≤ s := by
        have : 0 < b * U ξ := mul_pos hb0 (hU0 ξ)
        exact mul_le_of_le_one_right hs0.le (by linarith [hVk ξ])
      have h5 := mul_le_mul_of_nonneg_left h4 hr.le
      linarith
    · have hh : 1 - V ξ - b * U ξ < k₂ * (1 - b * Q) / 2 := by
        by_cases h1 : ξ ≤ ξ₁
        · exact hξ₁ ξ h1
        · have h2 : ξ₂ ≤ ξ := by
            by_contra h2
            exact hI ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
          exact hξ₂ ξ h2
      have h4 : s * (1 - V ξ - b * U ξ) ≤ k₂ / 2 * (s * (1 - b * Q)) := by
        have := mul_le_mul_of_nonneg_left hh.le hs0.le
        linarith
      have h5 := mul_le_mul_of_nonneg_left (h4.trans hA) hr.le
      have h6 := mul_nonneg hcc0.le hV'.le
      linarith

end LiuLiuLam.Internal.PartI

end
