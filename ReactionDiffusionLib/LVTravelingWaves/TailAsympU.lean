/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.FirstOrderTailDecay
public import ReactionDiffusionLib.LVTravelingWaves.LVWaveSpeedTailBounds

/-!
# Tail asymptotics of the faster wave: the component `U`

Let `(U, V)` satisfy `IsLVTravelingWave d r a β c U V` with `U' < 0 < V'`, and let `0 < λ < Λ` be
the roots of `s² − cs + (1 − a)`, with `κe^{−λξ} ≤ U ≤ Ce^{−λξ}` on a right half-line (as for
the waves of `FasterWaveExistence`).

* (T0) `1 − V ≤ M₁e^{−ν₁ξ}` on `[0, ∞)` for some `ν₁ > 0` (`decay_W` with `s₁ = λ`).
* (T1) `U = a₀e^{−λξ} + O(e^{−(λ+ε)ξ})` and `U' = −λa₀e^{−λξ} + O(e^{−(λ+ε)ξ})` with `a₀ > 0`.

The proof of (T1) factors `U'' + cU' + (1 − a)U = (∂ + Λ)(∂ + λ)U = U(U − a(1 − V))`: the function
`Y = U' + λU` solves `Y' + ΛY = U(U − a(1 − V)) = O(e^{−(λ+ε)ξ})`, so `Y = O(e^{−(λ+ε)ξ})`
(`first_order_decay`), and `(e^{λξ}U)' = e^{λξ}Y = O(e^{−εξ})` gives the limit `a₀` at a rate
(`exists_limit_rate`).
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- `e^{−ax}e^{−bx} = e^{−(a+b)x}`. -/
theorem expNeg_mul_expNeg (a b x : ℝ) :
    Real.exp (-(a * x)) * Real.exp (-(b * x)) = Real.exp (-((a + b) * x)) := by
  rw [← Real.exp_add]; ring_nf

/-- An exponential bound on a right half-line extends to `[0, ∞)` for a bounded function. -/
private theorem exp_bound_from {U : ℝ → ℝ} {lam C B ξs : ℝ} (hlam : 0 ≤ lam) (hB : ∀ x, U x ≤ B)
    (hB0 : 0 ≤ B) (hC : ∀ x, ξs ≤ x → U x ≤ C * Real.exp (-(lam * x))) :
    ∃ CU, ∀ x, 0 ≤ x → U x ≤ CU * Real.exp (-(lam * x)) := by
  set s := max ξs 0
  refine ⟨max C (B * Real.exp (lam * s)), fun x hx => ?_⟩
  have he := Real.exp_pos (-(lam * x))
  rcases le_or_gt ξs x with h | h
  · exact (hC x h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
  · have hxs : x ≤ s := (le_of_lt h).trans (le_max_left _ _)
    have h1 : 1 ≤ Real.exp (lam * s) * Real.exp (-(lam * x)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc U x ≤ B := hB x
      _ ≤ B * (Real.exp (lam * s) * Real.exp (-(lam * x))) := by nlinarith
      _ = B * Real.exp (lam * s) * Real.exp (-(lam * x)) := by ring
      _ ≤ max C (B * Real.exp (lam * s)) * Real.exp (-(lam * x)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) he.le

/-- **Decay of `1 − V` (T0).** -/
theorem lvWave_one_sub_V_le_exp {d r a β c lam : ℝ} {U V : ℝ → ℝ} (hd : 0 < d)
    (hr : 0 < r) (ha0 : 0 ≤ a)
    (ha1 : a < 1) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hlam : 0 < lam) (h : IsLVTravelingWave d r a β c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) {C ξs : ℝ}
    (hb : ∀ ξ, ξs ≤ ξ → U ξ ≤ C * Real.exp (-(lam * ξ))) :
    ∃ ν₁ M₁, 0 < ν₁ ∧ ∀ ξ, 0 ≤ ξ → 1 - V ξ ≤ M₁ * Real.exp (-(ν₁ * ξ)) := by
  obtain ⟨-, -, hbU, hbV⟩ := lvWave_bounds h hmono
  obtain ⟨hV1, hV2⟩ := hasDerivAt_of_contDiff_two h.2.1
  obtain ⟨CU, hCU⟩ := exp_bound_from hlam.le (fun x => (hbU x).2.le)
    ((hbU 0).1.le.trans (hbU 0).2.le) hb
  have hvs := lvVStar_nonneg (b := β) ha0 ha1
  obtain ⟨M₀, hM₀⟩ := decay_W (W := fun x => 1 - V x) (W' := fun x => -deriv V x)
    (W'' := fun x => -deriv (deriv V) x) hd hr hβ hc hlam
    (fun x => by simpa using (hV1 x).const_sub 1)
    (fun x => (hV2 x).neg) (fun x => by linear_combination -(h.2.2.2.1 x))
    (fun x => ⟨by linarith [(hbV x).2], by linarith [(hbV x).1]⟩) (fun x => (hbU x).1.le) hCU
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h.2.2.2.2.2.2.2)
  exact ⟨_, M₀, lt_min (half_pos hlam) (Real.sqrt_pos.2 (by positivity)), hM₀⟩

/-- **Asymptotics of `U` (T1).** -/
theorem lvWave_tail_U {d r a β c lam Lam : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r) (ha0 : 0 ≤ a)
    (ha1 : a < 1) (hβ : 0 ≤ β) (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a)
    (hlam : 0 < lam) (hLam : lam < Lam) (h : IsLVTravelingWave d r a β c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) {κ C ξs : ℝ} (hκ : 0 < κ)
    (hb : ∀ ξ, ξs ≤ ξ → κ * Real.exp (-(lam * ξ)) ≤ U ξ ∧ U ξ ≤ C * Real.exp (-(lam * ξ))) :
    ∃ a₀ ε K ξ₁, 0 < a₀ ∧ 0 < ε ∧ ∀ ξ, ξ₁ ≤ ξ →
      |U ξ - a₀ * Real.exp (-(lam * ξ))| ≤ K * Real.exp (-((lam + ε) * ξ)) ∧
      |deriv U ξ + lam * a₀ * Real.exp (-(lam * ξ))| ≤ K * Real.exp (-((lam + ε) * ξ)) := by
  have hc : 0 ≤ c := by linarith
  obtain ⟨ν₁, M₁, hν₁, hM₁⟩ :=
      lvWave_one_sub_V_le_exp hd hr ha0 ha1 hβ hc hlam h hmono fun ξ hξ => (hb ξ hξ).2
  obtain ⟨-, -, hbU, hbV⟩ := lvWave_bounds h hmono
  obtain ⟨hU1, hU2⟩ := hasDerivAt_of_contDiff_two h.1
  set ε := min (min lam ν₁) ((Lam - lam) / 2) with hεdef
  have hε : 0 < ε := lt_min (lt_min hlam hν₁) (by linarith)
  have hεl : ε ≤ lam := (min_le_left _ _).trans (min_le_left _ _)
  have hεν : ε ≤ ν₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hεL : ε ≤ (Lam - lam) / 2 := min_le_right _ _
  set ξ₁ := max ξs 0 with hξ₁
  have hξ₁0 : 0 ≤ ξ₁ := le_max_right _ _
  have hC0 : 0 ≤ C := by
    have h1 := (hbU ξ₁).1.le.trans (hb ξ₁ (le_max_left _ _)).2
    by_contra hn; push Not at hn
    have := mul_neg_of_neg_of_pos hn (Real.exp_pos (-(lam * ξ₁))); linarith
  have hM₁0 : 0 ≤ M₁ := by
    have h1 := hM₁ 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    linarith [(hbV 0).2]
  -- `Y = U' + λU` solves `Y' + ΛY = U(U − a(1 − V))`
  set Y : ℝ → ℝ := fun x => deriv U x + lam * U x with hY
  have hYd : ∀ x, ξ₁ ≤ x → HasDerivAt Y (deriv (deriv U) x + lam * deriv U x) x :=
    fun x _ => (hU2 x).add ((hU1 x).const_mul lam)
  have hYeq : ∀ x, ξ₁ ≤ x → (deriv (deriv U) x + lam * deriv U x) + Lam * Y x =
      U x * (U x - a * (1 - V x)) := fun x _ => by
    have he := h.2.2.1 x
    simp only [hY]
    linear_combination he + (deriv U x) * hsum + U x * hprod
  have hf : ∀ x, ξ₁ ≤ x → |U x * (U x - a * (1 - V x))| ≤
      (C * (C + a * M₁)) * Real.exp (-((lam + ε) * x)) := fun x hx => by
    have hx0 : 0 ≤ x := hξ₁0.trans hx
    have hU := (hb x ((le_max_left _ _).trans hx)).2
    have hU0 := (hbU x).1
    have hW0 : 0 ≤ 1 - V x := by linarith [(hbV x).2]
    have hW := hM₁ x hx0
    have e1 : Real.exp (-(lam * x)) * Real.exp (-(lam * x)) ≤ Real.exp (-((lam + ε) * x)) := by
      rw [expNeg_mul_expNeg]; exact expNeg_le_expNeg (by linarith) hx0
    have e2 : Real.exp (-(lam * x)) * Real.exp (-(ν₁ * x)) ≤ Real.exp (-((lam + ε) * x)) := by
      rw [expNeg_mul_expNeg]; exact expNeg_le_expNeg (by linarith) hx0
    have hbd : |U x - a * (1 - V x)| ≤
        C * Real.exp (-(lam * x)) + a * (M₁ * Real.exp (-(ν₁ * x))) := by
        rw [abs_le]; constructor
        · nlinarith [mul_le_mul_of_nonneg_left hW ha0]
        · nlinarith [mul_nonneg ha0 hW0]
    rw [abs_mul, abs_of_pos hU0]
    calc U x * |U x - a * (1 - V x)| ≤
          (C * Real.exp (-(lam * x))) *
            (C * Real.exp (-(lam * x)) + a * (M₁ * Real.exp (-(ν₁ * x)))) :=
          mul_le_mul hU hbd (abs_nonneg _) (by positivity)
      _ = C * C * (Real.exp (-(lam * x)) * Real.exp (-(lam * x))) +
          C * a * M₁ * (Real.exp (-(lam * x)) * Real.exp (-(ν₁ * x))) := by ring
      _ ≤ C * C * Real.exp (-((lam + ε) * x)) + C * a * M₁ * Real.exp (-((lam + ε) * x)) := by
          gcongr
      _ = (C * (C + a * M₁)) * Real.exp (-((lam + ε) * x)) := by ring
  obtain ⟨C₁, hC₁⟩ := first_order_decay (Λ := Lam) (σ := lam + ε) (by linarith) hξ₁0 hYd hYeq hf
  -- `g = e^{λx}U` has `g' = e^{λx}Y = O(e^{−εx})`
  have hg : ∀ x, ξ₁ ≤ x → HasDerivAt (fun x => Real.exp (lam * x) * U x)
      (Real.exp (lam * x) * Y x) x := fun x _ => by
    have hE : HasDerivAt (fun x => Real.exp (lam * x)) (Real.exp (lam * x) * lam) x := by
      simpa using ((hasDerivAt_id x).const_mul lam).exp
    convert hE.mul (hU1 x) using 1
    simp only [hY]; ring
  have hgb : ∀ x, ξ₁ ≤ x → |Real.exp (lam * x) * Y x| ≤ C₁ * Real.exp (-(ε * x)) :=
    fun x hx => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (lam * x) * |Y x| ≤ Real.exp (lam * x) * (C₁ * Real.exp (-((lam + ε) * x))) :=
            mul_le_mul_of_nonneg_left (hC₁ x hx) (Real.exp_pos _).le
        _ = C₁ * Real.exp (-(ε * x)) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
  obtain ⟨a₀, ha₀⟩ := exists_limit_rate hε hg hgb
  have hgU : ∀ x, ξ₁ ≤ x → κ ≤ Real.exp (lam * x) * U x := fun x hx => by
    have h1 := (hb x ((le_max_left _ _).trans hx)).1
    have h2 : Real.exp (lam * x) * Real.exp (-(lam * x)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (lam * x)]
  -- `a₀ ≥ κ/2 > 0`
  have ha₀pos : 0 < a₀ := by
    have t := (tendsto_expNeg_atTop hε).const_mul (C₁ / ε)
    rw [mul_zero] at t
    obtain ⟨x, hx⟩ := ((t.eventually (ge_mem_nhds (half_pos hκ))).and
      (eventually_ge_atTop ξ₁)).exists
    have := ha₀ x hx.2
    have := hgU x hx.2
    rw [abs_le] at *
    linarith [this, hx.1]
  have hC₁0 : 0 ≤ C₁ := by
    have := (abs_nonneg _).trans (hC₁ ξ₁ le_rfl)
    by_contra hn; push Not at hn
    have := mul_neg_of_neg_of_pos hn (Real.exp_pos (-((lam + ε) * ξ₁))); linarith
  refine ⟨a₀, ε, C₁ / ε + C₁ + lam * (C₁ / ε), ξ₁, ha₀pos, hε, fun x hx => ?_⟩
  have hEl := Real.exp_pos (-(lam * x))
  have hEle := Real.exp_pos (-((lam + ε) * x))
  have hK1 : 0 ≤ C₁ / ε := div_nonneg hC₁0 hε.le
  -- `|U − a₀e^{−λx}| = e^{−λx}|g − a₀| ≤ (C₁/ε)e^{−(λ+ε)x}`
  have hUa : |U x - a₀ * Real.exp (-(lam * x))| ≤ C₁ / ε * Real.exp (-((lam + ε) * x)) := by
    have h1 := ha₀ x hx
    have e : U x - a₀ * Real.exp (-(lam * x)) =
        Real.exp (-(lam * x)) * (Real.exp (lam * x) * U x - a₀) := by
      rw [mul_sub, ← mul_assoc, ← Real.exp_add]; simp [mul_comm]
    rw [e, abs_mul, abs_of_pos hEl]
    calc Real.exp (-(lam * x)) * |Real.exp (lam * x) * U x - a₀| ≤
          Real.exp (-(lam * x)) * (C₁ / ε * Real.exp (-(ε * x))) :=
          mul_le_mul_of_nonneg_left h1 hEl.le
      _ = C₁ / ε * Real.exp (-((lam + ε) * x)) := by rw [mul_left_comm, expNeg_mul_expNeg]
  refine ⟨hUa.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hlam.le hK1]) hEle.le),
    ?_⟩
  -- `U' + λa₀e^{−λx} = Y − λ(U − a₀e^{−λx})`
  have e : deriv U x + lam * a₀ * Real.exp (-(lam * x)) =
      Y x - lam * (U x - a₀ * Real.exp (-(lam * x))) := by simp only [hY]; ring
  rw [e]
  have h1 := hC₁ x hx
  have h2 := mul_le_mul_of_nonneg_left hUa hlam.le
  calc |Y x - lam * (U x - a₀ * Real.exp (-(lam * x)))| ≤
        |Y x| + lam * |U x - a₀ * Real.exp (-(lam * x))| := by
        have := abs_sub (Y x) (lam * (U x - a₀ * Real.exp (-(lam * x))))
        rwa [abs_mul, abs_of_pos hlam] at this
    _ ≤ C₁ * Real.exp (-((lam + ε) * x)) + lam * (C₁ / ε * Real.exp (-((lam + ε) * x))) := by
        linarith
    _ ≤ (C₁ / ε + C₁ + lam * (C₁ / ε)) * Real.exp (-((lam + ε) * x)) := by
        nlinarith [mul_nonneg hK1 hEle.le]

end ReactionDiffusionLib.LV

end
