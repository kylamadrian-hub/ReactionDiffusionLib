/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Facts about a given wave: Riccati bounds and decay

All statements are about general solutions of the profile equations, written with explicit
derivatives (`HasDerivAt`). Strict monotonicity of the wave (`U' < 0`, `V' > 0`) is an explicit
hypothesis.

* `halfline_min_principle`: if `d y'' + c y' − k y ≤ 0` with `k > 0` on `[ξ₀, ∞)`, `y(ξ₀) ≥ 0`
  and `y → 0` at `+∞`, then `y ≥ 0` on `[ξ₀, ∞)`.
* `right_riccati`: `−U'/U ≥ s₁` on a right half-line, and `right_exp_bound`:
  `U ≤ C e^{−s₁ξ}` on `[0, ∞)`.
* `decay_W`: `W ≤ M₀ e^{−ν₀ξ}` on `[0, ∞)`, `ν₀ = min(s₁/2, √(r/(4d)))`.
* `left_riccati`: `V'/V ≥ μ⋆ > 0` on a left half-line.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- **Minimum principle on a half-line.** If `d y'' + c y' − k y ≤ 0` with `d > 0` and `k > 0`
on `[ξ₀, ∞)`, `y(ξ₀) ≥ 0` and `y → 0` at `+∞`, then `y ≥ 0` on `[ξ₀, ∞)`. -/
private theorem halfline_min_principle {y y' y'' k : ℝ → ℝ} {d c ξ₀ : ℝ} (hd : 0 < d)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (y'' x) x)
    (hk : ∀ x, ξ₀ ≤ x → 0 < k x) (hL : ∀ x, ξ₀ ≤ x → d * y'' x + c * y' x - k x * y x ≤ 0)
    (h0 : 0 ≤ y ξ₀) (hlim : Tendsto y atTop (𝓝 0)) : ∀ x, ξ₀ ≤ x → 0 ≤ y x := by
  intro x hx
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    (hlim.eventually (Ioi_mem_nhds (show y x / 2 < 0 by linarith)))
  set R := max R₀ x with hR
  have hcont : ContinuousOn y (Icc ξ₀ R) := fun z _ => (hy z).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (hx.trans (le_max_right _ _))) hcont
  have hmx : y m ≤ y x := hmin ⟨hx, le_max_right _ _⟩
  have hm0 : ξ₀ < m := by
    rcases hm.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hmx; linarith
  have hmR : m < R := by
    rcases hm.2.lt_or_eq with h | h
    · exact h
    · have := hR₀ R (le_max_left _ _)
      rw [h] at hmx
      linarith
  have hloc : IsLocalMin y m := hmin.isLocalMin (Icc_mem_nhds hm0 hmR)
  have hd0 : y' m = 0 := hloc.hasDerivAt_eq_zero (hy m)
  have h2 := deriv2_nonneg_of_isLocalMin hy (hy' m) hloc
  have hL' := hL m hm0.le
  rw [hd0, mul_zero, add_zero] at hL'
  have : 0 < k m * (-y m) := mul_pos (hk m hm0.le) (by linarith)
  nlinarith

/-- **Right Riccati bound.** Let `U > 0` with `U' < 0` solve
`U'' + c₀ U' + q U = 0`, `q → κ` at `+∞`, and let `0 < s₁ ≤ c₀/2` with `s₁² − c₀s₁ + κ > 0`.
Then `−U'/U ≥ s₁` on some `[ξ_R, ∞)` with `ξ_R ≥ 0`. -/
theorem right_riccati {U U' U'' q : ℝ → ℝ} {c₀ κ s₁ : ℝ}
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (heq : ∀ x, U'' x + c₀ * U' x + q x * U x = 0) (hpos : ∀ x, 0 < U x)
    (hmono : ∀ x, U' x < 0) (hqlim : Tendsto q atTop (𝓝 κ)) (hs₁ : 0 < s₁)
    (hs₁c : s₁ ≤ c₀ / 2) (hδ : 0 < s₁ ^ 2 - c₀ * s₁ + κ) :
    ∃ ξR, 0 ≤ ξR ∧ ∀ x, ξR ≤ x → s₁ ≤ -(U' x / U x) := by
  set δ := s₁ ^ 2 - c₀ * s₁ + κ with hδdef
  set w : ℝ → ℝ := fun y => -(U' y / U y) with hw
  have hwd : ∀ x, HasDerivAt w (w x ^ 2 - c₀ * w x + q x) x := by
    intro x
    have hd := ((hU' x).div (hU x) (hpos x).ne').neg
    convert hd using 1
    have hU'' : U'' x = -(c₀ * U' x) - q x * U x := by linarith [heq x]
    have hUx := (hpos x).ne'
    simp only [hw]
    rw [hU'']
    field_simp
    ring
  have hwpos : ∀ x, 0 < w x := fun x => by
    simp only [hw]
    exact neg_pos.2 (div_neg_of_neg_of_pos (hmono x) (hpos x))
  obtain ⟨ξ', hξ'⟩ := eventually_atTop.1
    (hqlim.eventually (Ioi_mem_nhds (show κ - δ / 2 < κ by linarith)))
  -- where `w ≤ s₁`, `w' ≥ δ/2`
  have hslope : ∀ x, ξ' ≤ x → w x ≤ s₁ → δ / 2 ≤ w x ^ 2 - c₀ * w x + q x := by
    intro x hx hwx
    have hq := hξ' x hx
    have : s₁ ^ 2 - c₀ * s₁ ≤ w x ^ 2 - c₀ * w x := by
      nlinarith [hwpos x]
    rw [hδdef] at hq ⊢
    linarith
  -- step 1: `w` reaches `s₁`
  have hreach : ∃ x₁, ξ' ≤ x₁ ∧ s₁ ≤ w x₁ := by
    by_contra hno
    push Not at hno
    have hlin := le_of_deriv_ge (m := δ / 2) (fun y _ => hwd y)
      (fun y hy => hslope y hy (hno y hy).le)
    obtain ⟨x₂, hx₂d⟩ : ∃ x₂, x₂ = ξ' + 2 * s₁ / δ := ⟨_, rfl⟩
    have hx₂ : ξ' ≤ x₂ := by
      have : 0 ≤ 2 * s₁ / δ := by positivity
      linarith
    have h := hlin x₂ hx₂
    have hxx : δ / 2 * (x₂ - ξ') = s₁ := by
      rw [hx₂d]; field_simp; ring
    rw [hxx] at h
    linarith [hwpos ξ', hno x₂ hx₂]
  obtain ⟨x₁, hx₁, hwx₁⟩ := hreach
  -- step 2: `w` stays `≥ s₁`
  have hstay : ∀ x, x₁ ≤ x → s₁ ≤ w x := by
    intro x hx
    have := image_le_of_deriv_right_lt_deriv_boundary (a := x₁) (b := x)
      (f := fun y => s₁ - w y) (f' := fun y => -(w y ^ 2 - c₀ * w y + q y))
      (B := fun _ => 0) (B' := fun _ => 0)
      (fun y _ => ((hwd y).const_sub s₁).continuousAt.continuousWithinAt)
      (fun y _ => ((hwd y).const_sub s₁).hasDerivWithinAt.congr_deriv (by ring))
      (by simp; linarith) (fun _ => hasDerivAt_const _ _)
      (fun y hy hyB => by
        have hwy : w y = s₁ := by linarith
        have := hslope y (hx₁.trans hy.1) hwy.le
        have : 0 < δ / 2 := by positivity
        linarith)
      ⟨hx, le_rfl⟩
    linarith
  refine ⟨max x₁ 0, le_max_right _ _, fun x hx => ?_⟩
  exact hstay x ((le_max_left _ _).trans hx)

/-- From `−U'/U ≥ s₁` on `[ξ_R, ∞)` and `U ≤ M`: `U ≤ C e^{−s₁ξ}` on `[0, ∞)`. -/
theorem right_exp_bound {U U' : ℝ → ℝ} {s₁ ξR M : ℝ} (hs₁ : 0 ≤ s₁)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hpos : ∀ x, 0 < U x) (hM : ∀ x, U x ≤ M)
    (hR : ∀ x, ξR ≤ x → s₁ ≤ -(U' x / U x)) :
    ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x → U x ≤ C * Real.exp (-(s₁ * x)) := by
  have hM0 : 0 < M := (hpos 0).trans_le (hM 0)
  refine ⟨M * Real.exp (s₁ * ξR), by positivity, fun x hx => ?_⟩
  rcases le_or_gt ξR x with hxR | hxR
  · -- `U e^{s₁ x}` is nonincreasing on `[ξR, ∞)`
    have hd : ∀ y, ξR ≤ y → HasDerivAt (fun y => -(U y * Real.exp (s₁ * y)))
        (-((U' y + s₁ * U y) * Real.exp (s₁ * y))) y := by
      intro y _
      have he : HasDerivAt (fun y => Real.exp (s₁ * y)) (Real.exp (s₁ * y) * s₁) y := by
        simpa using ((hasDerivAt_id y).const_mul s₁).exp
      convert ((hU y).mul he).neg using 1
      ring
    have hd0 : ∀ y, ξR ≤ y → (0 : ℝ) ≤ -((U' y + s₁ * U y) * Real.exp (s₁ * y)) := by
      intro y hy
      have h := hR y hy
      have hUy := hpos y
      rw [le_neg, div_le_iff₀ hUy] at h
      have : U' y + s₁ * U y ≤ 0 := by linarith
      have := Real.exp_pos (s₁ * y)
      nlinarith
    have h := le_of_deriv_ge (m := 0) hd hd0 x hxR
    simp only [zero_mul, add_zero, neg_le_neg_iff] at h
    have hk : U x = U x * Real.exp (s₁ * x) * Real.exp (-(s₁ * x)) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rw [hk]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc U x * Real.exp (s₁ * x) ≤ U ξR * Real.exp (s₁ * ξR) := h
      _ ≤ M * Real.exp (s₁ * ξR) :=
        mul_le_mul_of_nonneg_right (hM ξR) (Real.exp_pos _).le
  · have h1 : 1 ≤ Real.exp (s₁ * ξR) * Real.exp (-(s₁ * x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc U x ≤ M := hM x
      _ = M * 1 := by ring
      _ ≤ M * (Real.exp (s₁ * ξR) * Real.exp (-(s₁ * x))) :=
        mul_le_mul_of_nonneg_left h1 hM0.le
      _ = M * Real.exp (s₁ * ξR) * Real.exp (-(s₁ * x)) := by ring

/-- **Decay of `W₀ = 1 − V₀`.** Let `0 < W < 1` solve
`d W'' + c₀ W' − r(1−W)W = −r b (1−W) U` with `W → 0` at `+∞`, where `0 ≤ U ≤ C_U e^{−s₁ξ}`
on `[0, ∞)`. Then `W ≤ M₀ e^{−ν₀ξ}` on `[0, ∞)` with `ν₀ = min(s₁/2, √(r/(4d)))`. -/
theorem decay_W {W W' W'' U : ℝ → ℝ} {d r b c₀ s₁ CU : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hb : 0 ≤ b) (hc₀ : 0 ≤ c₀) (hs₁ : 0 < s₁)
    (hW : ∀ x, HasDerivAt W (W' x) x) (hW' : ∀ x, HasDerivAt W' (W'' x) x)
    (heq : ∀ x, d * W'' x + c₀ * W' x - r * (1 - W x) * W x = -(r * b * (1 - W x) * U x))
    (hW01 : ∀ x, 0 < W x ∧ W x < 1) (hU0 : ∀ x, 0 ≤ U x)
    (hUb : ∀ x, 0 ≤ x → U x ≤ CU * Real.exp (-(s₁ * x))) (hlim : Tendsto W atTop (𝓝 0)) :
    ∃ M₀, ∀ x, 0 ≤ x →
      W x ≤ M₀ * Real.exp (-(min (s₁ / 2) (Real.sqrt (r / (4 * d))) * x)) := by
  set ν := min (s₁ / 2) (Real.sqrt (r / (4 * d))) with hν
  have hν0 : 0 ≤ ν := le_min (by positivity) (Real.sqrt_nonneg _)
  have hνs : ν ≤ s₁ := (min_le_left _ _).trans (by linarith)
  have hν2 : d * ν ^ 2 ≤ r / 4 := by
    have h1 : ν ≤ Real.sqrt (r / (4 * d)) := min_le_right _ _
    have h2 : ν ^ 2 ≤ r / (4 * d) := by
      calc ν ^ 2 ≤ Real.sqrt (r / (4 * d)) ^ 2 := pow_le_pow_left₀ hν0 h1 2
        _ = r / (4 * d) := Real.sq_sqrt (by positivity)
    calc d * ν ^ 2 ≤ d * (r / (4 * d)) := mul_le_mul_of_nonneg_left h2 hd.le
      _ = r / 4 := by field_simp
  have hCU : 0 ≤ CU := by
    have := (hU0 0).trans (hUb 0 le_rfl)
    simpa using this
  obtain ⟨ξ₁, hξ₁⟩ := eventually_atTop.1
    (hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  set ξ'' := max ξ₁ 0 with hξ''
  set M := max (4 * b * CU) (Real.exp (ν * ξ'')) with hM
  refine ⟨M, fun x hx => ?_⟩
  have hMexp : Real.exp (ν * ξ'') ≤ M := le_max_right _ _
  have hMb : 4 * b * CU ≤ M := le_max_left _ _
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hMexp
  -- the barrier `ψ = M e^{−νξ}` and `y = ψ − W`
  set ψ : ℝ → ℝ := fun y => M * Real.exp (-(ν * y)) with hψ
  have hψd : ∀ y, HasDerivAt ψ (-ν * ψ y) y := by
    intro y
    have := (((hasDerivAt_id y).const_mul (-ν)).exp).const_mul M
    convert this using 1
    · funext z; simp [hψ]
    · simp [hψ]; ring
  have hψd' : ∀ y, HasDerivAt (fun y => -ν * ψ y) (ν ^ 2 * ψ y) y := by
    intro y
    convert (hψd y).const_mul (-ν) using 1
    ring
  have hψpos : ∀ y, 0 < ψ y := fun y => by simp only [hψ]; positivity
  -- on `[0, ξ'']` the bound is trivial
  rcases le_or_gt ξ'' x with hxξ | hxξ
  swap
  · have h1ψ : 1 ≤ ψ x := by
      simp only [hψ]
      calc (1 : ℝ) = Real.exp (ν * ξ'') * Real.exp (-(ν * ξ'')) := by
            rw [← Real.exp_add]; simp
        _ ≤ M * Real.exp (-(ν * x)) := by
            apply mul_le_mul hMexp (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
              hM0.le
    have hψx : ψ x = M * Real.exp (-(ν * x)) := rfl
    linarith [(hW01 x).2]
  -- on `[ξ'', ∞)`: the minimum principle for `y = ψ − W`
  have hy := halfline_min_principle (y := fun z => ψ z - W z)
    (y' := fun z => -ν * ψ z - W' z) (y'' := fun z => ν ^ 2 * ψ z - W'' z)
    (k := fun z => r * (1 - W z)) (d := d) (c := c₀) (ξ₀ := ξ'') hd
    (fun z => (hψd z).sub (hW z)) (fun z => (hψd' z).sub (hW' z))
    (fun z _ => mul_pos hr (by linarith [(hW01 z).2]))
    (fun z hz => by
      have hz0 : 0 ≤ z := (le_max_right _ _).trans hz
      have hWz : W z < 1 / 2 := hξ₁ z ((le_max_left _ _).trans hz)
      have hWz0 := (hW01 z).1
      have he := heq z
      have hUz := hUb z hz0
      have hUz0 := hU0 z
      have hψz := hψpos z
      -- `b C_U e^{−s₁z} ≤ (M/4) e^{−νz} = ψ z / 4`
      have hexp : Real.exp (-(s₁ * z)) ≤ Real.exp (-(ν * z)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hbU : b * U z ≤ ψ z / 4 := by
        calc b * U z ≤ b * (CU * Real.exp (-(s₁ * z))) := mul_le_mul_of_nonneg_left hUz hb
          _ ≤ b * (CU * Real.exp (-(ν * z))) := by
              apply mul_le_mul_of_nonneg_left _ hb
              exact mul_le_mul_of_nonneg_left hexp hCU
          _ = (4 * b * CU) * Real.exp (-(ν * z)) / 4 := by ring
          _ ≤ M * Real.exp (-(ν * z)) / 4 := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              exact mul_le_mul_of_nonneg_right hMb (Real.exp_pos _).le
          _ = ψ z / 4 := by simp [hψ]
      have hcν : 0 ≤ c₀ * ν * ψ z := by positivity
      have h1 : d * ν ^ 2 * ψ z ≤ r / 4 * ψ z := mul_le_mul_of_nonneg_right hν2 hψz.le
      have h2 : r * b * (1 - W z) * U z ≤ r * (b * U z) := by
        have : 0 ≤ b * U z := mul_nonneg hb hUz0
        nlinarith [mul_nonneg (mul_nonneg hr.le this) hWz0.le]
      have h3 : r * (b * U z) ≤ r * (ψ z / 4) := mul_le_mul_of_nonneg_left hbU hr.le
      have h4 : r / 2 * ψ z ≤ r * (1 - W z) * ψ z := by
        apply mul_le_mul_of_nonneg_right _ hψz.le
        nlinarith
      linarith)
    (by
      have : 1 ≤ ψ ξ'' := by
        simp only [hψ]
        calc (1 : ℝ) = Real.exp (ν * ξ'') * Real.exp (-(ν * ξ'')) := by
              rw [← Real.exp_add]; simp
          _ ≤ M * Real.exp (-(ν * ξ'')) :=
              mul_le_mul_of_nonneg_right hMexp (Real.exp_pos _).le
      have := (hW01 ξ'').2
      linarith)
    (by
      have hψlim : Tendsto ψ atTop (𝓝 0) := by
        have hν' : 0 < ν := lt_min (by positivity)
          (Real.sqrt_pos.2 (by positivity))
        have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hν')).const_mul M
        simpa [hψ, Function.comp_def] using this
      simpa using hψlim.sub hlim)
    x hxξ
  simp only [hψ] at hy
  linarith

/-- **Left Riccati bound.** Let `z = V'/V > 0` satisfy
`z' = −z² − c' z + g` with `g → ρ > 0` at `−∞`. Then `z ≥ μ⋆ > 0` on some `(−∞, ξ_L]`. -/
theorem left_riccati {z z' g : ℝ → ℝ} {c' ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ x, HasDerivAt z (z' x) x) (heq : ∀ x, z' x = -(z x ^ 2) - c' * z x + g x)
    (hzpos : ∀ x, 0 < z x) (hglim : Tendsto g atBot (𝓝 ρ)) :
    ∃ μ, 0 < μ ∧ ∃ ξL, ∀ x, x ≤ ξL → μ ≤ z x := by
  set μ := min 1 (ρ / (4 * (1 + |c'|))) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμc : μ * (1 + |c'|) ≤ ρ / 4 := by
    have h := min_le_right 1 (ρ / (4 * (1 + |c'|)))
    rw [← hμ] at h
    calc μ * (1 + |c'|) ≤ ρ / (4 * (1 + |c'|)) * (1 + |c'|) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ρ / 4 := by field_simp
  obtain ⟨ξL, hξL⟩ := eventually_atBot.1
    (hglim.eventually (Ioi_mem_nhds (show ρ / 2 < ρ by linarith)))
  refine ⟨μ, hμ0, ξL, fun x₂ hx₂ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  -- where `0 < z ≤ μ` on `(−∞, ξL]`: `z' ≥ ρ/4`
  have hslope : ∀ x, x ≤ ξL → z x ≤ μ → ρ / 4 ≤ z' x := by
    intro x hx hzx
    have hg := hξL x hx
    rw [heq x]
    have hz0 := hzpos x
    have h1 : z x ^ 2 ≤ μ * z x := by nlinarith
    have h2 : -(c' * z x) ≥ -(|c'| * z x) := by
      have := neg_abs_le c'
      nlinarith [le_abs_self c']
    have h3 : μ * z x + |c'| * z x ≤ μ * (1 + |c'|) := by
      have : z x * (1 + |c'|) ≤ μ * (1 + |c'|) :=
        mul_le_mul_of_nonneg_right hzx (by positivity)
      nlinarith [abs_nonneg c']
    nlinarith
  -- going left from `x₂`, `z(x₂ − t) ≤ z(x₂) − ρ t / 8`
  have hcomp : ∀ t, 0 ≤ t → z (x₂ - t) ≤ z x₂ - ρ / 8 * t := by
    intro t ht
    have hfd : ∀ s, HasDerivAt (fun s => z (x₂ - s) - (z x₂ - ρ / 8 * s))
        (-z' (x₂ - s) + ρ / 8) s := by
      intro s
      have h1 := (hz (x₂ - s)).comp s ((hasDerivAt_id s).const_sub x₂)
      have h2 := ((hasDerivAt_id s).const_mul (ρ / 8)).const_sub (z x₂)
      exact (h1.sub h2).congr_deriv (by simp)
    have := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (f := fun s => z (x₂ - s) - (z x₂ - ρ / 8 * s)) (f' := fun s => -z' (x₂ - s) + ρ / 8)
      (B := fun _ => 0) (B' := fun _ => 0)
      (fun s _ => (hfd s).continuousAt.continuousWithinAt)
      (fun s _ => (hfd s).hasDerivWithinAt) (by simp) (fun _ => hasDerivAt_const _ _)
      (fun s hs hsB => by
        have hzs : z (x₂ - s) = z x₂ - ρ / 8 * s := by linarith
        have hle : z (x₂ - s) ≤ μ := by
          rw [hzs]; nlinarith [hs.1]
        have := hslope (x₂ - s) (by linarith [hs.1]) hle
        linarith)
      ⟨ht, le_rfl⟩
    linarith
  obtain ⟨t, htd⟩ : ∃ t, t = 8 * z x₂ / ρ + 1 := ⟨_, rfl⟩
  have ht : 0 ≤ t := by
    have : 0 ≤ 8 * z x₂ / ρ := by have := hzpos x₂; positivity
    linarith
  have h := hcomp t ht
  have : ρ / 8 * t = z x₂ + ρ / 8 := by rw [htd]; field_simp
  rw [this] at h
  have := hzpos (x₂ - t)
  linarith

end ReactionDiffusionLib.LV

end
