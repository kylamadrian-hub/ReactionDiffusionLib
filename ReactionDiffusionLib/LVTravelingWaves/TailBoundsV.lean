/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.TailFactorizationW
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# Tail asymptotics of the faster wave: two-sided bounds for `V'`

With `W = 1 − V` and `Z = W' + γW ≥ 0`, so that `V' = γW − Z` and `(e^{γξ}W)' = e^{γξ}Z`, the
three cases give, on a right half-line, `kν_* ≤ V' ≤ Kν_*`, `1 − V ≤ Kν_*` and `U ≤ Kν_*`, with

    ν_*(ξ) = e^{−λξ} (λ < γ),   (1 + ξ)e^{−λξ} (λ = γ),   e^{−γξ} (γ < λ)

(`nuStar`). In the case `γ < λ` the positivity of the leading coefficient comes from the
monotonicity of `e^{γξ}W` (since `Z ≥ 0`).
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- The weight `ν_*` of the tail asymptotics of `V`. -/
@[expose] noncomputable def nuStar (lam γ x : ℝ) : ℝ :=
  if lam < γ then Real.exp (-(lam * x))
  else if lam = γ then (1 + x) * Real.exp (-(lam * x)) else Real.exp (-(γ * x))

variable {W U Z : ℝ → ℝ} {γ lam C Kz K₀ ε ξ₀ : ℝ}

/-- **Case `λ < γ`.** -/
theorem tail_W_of_lt (hlγ : lam < γ) (hlam : 0 < lam) (hK₀ : 0 < K₀) (hε : 0 < ε)
    (hξ₀ : 0 ≤ ξ₀) (hW : ∀ x, ξ₀ ≤ x → HasDerivAt W (Z x - γ * W x) x)
    (hZ0 : ∀ x, ξ₀ ≤ x → 0 ≤ Z x) (hZ : ∀ x, ξ₀ ≤ x → Z x ≤ Kz * Real.exp (-(lam * x)))
    (hlead : ∀ x, ξ₀ ≤ x → |Z x - K₀ * Real.exp (-(lam * x))| ≤
      Kz * Real.exp (-((lam + ε) * x)))
    (hU : ∀ x, ξ₀ ≤ x → U x ≤ C * Real.exp (-(lam * x))) (hW0 : ∀ x, ξ₀ ≤ x → 0 ≤ W x) :
    ∃ ξ₂ k K, ξ₀ ≤ ξ₂ ∧ 0 < k ∧ ∀ x, ξ₂ ≤ x →
      k * Real.exp (-(lam * x)) ≤ γ * W x - Z x ∧ γ * W x - Z x ≤ K * Real.exp (-(lam * x)) ∧
      W x ≤ K * Real.exp (-(lam * x)) ∧ U x ≤ K * Real.exp (-(lam * x)) := by
  have hγ : 0 < γ := hlam.trans hlγ
  -- `W = O(e^{−λx})`
  obtain ⟨CW, hCW⟩ := first_order_decay (Y := W) (Y' := fun x => Z x - γ * W x) (f := Z)
    (Λ := γ) (σ := lam) hlγ hξ₀ hW (fun x _ => by ring)
    (fun x hx => by rw [abs_of_nonneg (hZ0 x hx)]; exact hZ x hx)
  -- `W̃ = W − K₀/(γ−λ) e^{−λx}` solves `W̃' + γW̃ = Z − K₀e^{−λx}`
  set ε' := min ε ((γ - lam) / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  set q := K₀ / (γ - lam) with hq
  have hWt : ∀ x, ξ₀ ≤ x → HasDerivAt (fun x => W x - q * Real.exp (-(lam * x)))
      ((Z x - γ * W x) - q * (-lam * Real.exp (-(lam * x)))) x := fun x hx =>
    (hW x hx).sub ((hasDerivAt_expNeg lam x).const_mul q)
  obtain ⟨CT, hCT⟩ := first_order_decay (Λ := γ) (σ := lam + ε')
    (f := fun x => Z x - K₀ * Real.exp (-(lam * x))) (by linarith [min_le_right ε ((γ - lam) / 2)])
    hξ₀ hWt (fun x _ => by
      have : q * (γ - lam) = K₀ := by rw [hq]; field_simp
      linear_combination (-(Real.exp (-(lam * x)))) * this)
    (fun x hx => (hlead x hx).trans (mul_le_mul_of_nonneg_left
      (expNeg_le_expNeg (by linarith [min_le_left ε ((γ - lam) / 2)]) (hξ₀.trans hx))
      (by have := (abs_nonneg _).trans (hlead x hx)
          by_contra hn; push Not at hn
          have := mul_neg_of_neg_of_pos hn (Real.exp_pos (-((lam + ε) * x))); linarith)))
  -- the lower bound
  set k₀ := lam * K₀ / (γ - lam) with hk₀
  have hk₀pos : 0 < k₀ := by rw [hk₀]; exact div_pos (mul_pos hlam hK₀) (by linarith)
  obtain ⟨x₃, hx₃, hsmall⟩ := eventually_small (K := γ * |CT| + Kz) (ξ₀ := ξ₀) hε'0
    (half_pos hk₀pos)
  refine ⟨x₃, k₀ / 2, max (γ * |CW|) (max |CW| C), hx₃, half_pos hk₀pos, fun x hx => ?_⟩
  have hx0 : ξ₀ ≤ x := hx₃.trans hx
  have hE := Real.exp_pos (-(lam * x))
  have hE' := Real.exp_pos (-((lam + ε') * x))
  have hsplit : Real.exp (-((lam + ε') * x)) = Real.exp (-(lam * x)) * Real.exp (-(ε' * x)) :=
    by rw [expNeg_mul_expNeg]
  have hWb := (le_abs_self _).trans (hCW x hx0)
  have hWa := hCW x hx0
  have hTt := hCT x hx0
  have hLe := hlead x hx0
  have hZx := hZ x hx0
  have hZ0x := hZ0 x hx0
  have hW0x := hW0 x hx0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `V' = k₀e^{−λx} + γW̃ − (Z − K₀e^{−λx})`
    have e : γ * W x - Z x = k₀ * Real.exp (-(lam * x)) +
        γ * (W x - q * Real.exp (-(lam * x))) - (Z x - K₀ * Real.exp (-(lam * x))) := by
      have : q * (γ - lam) = K₀ := by rw [hq]; field_simp
      have hqk : k₀ = lam * q := by rw [hk₀, hq]; ring
      rw [hqk]; linear_combination (Real.exp (-(lam * x))) * this
    have h1 : -(γ * |CT| * Real.exp (-((lam + ε') * x))) ≤
        γ * (W x - q * Real.exp (-(lam * x))) := by
      have := neg_abs_le (W x - q * Real.exp (-(lam * x)))
      have h2 : |W x - q * Real.exp (-(lam * x))| ≤ |CT| * Real.exp (-((lam + ε') * x)) :=
        hTt.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE'.le)
      nlinarith [hγ]
    have h2 : Z x - K₀ * Real.exp (-(lam * x)) ≤ Kz * Real.exp (-((lam + ε') * x)) := by
      have := le_abs_self (Z x - K₀ * Real.exp (-(lam * x)))
      have h3 : Real.exp (-((lam + ε) * x)) ≤ Real.exp (-((lam + ε') * x)) :=
        expNeg_le_expNeg (by linarith [min_le_left ε ((γ - lam) / 2)]) (hξ₀.trans hx0)
      have hKz : 0 ≤ Kz := by
        by_contra hn; push Not at hn
        have := mul_neg_of_neg_of_pos hn (Real.exp_pos (-((lam + ε) * x)))
        linarith [(abs_nonneg _).trans hLe]
      nlinarith
    have hs := hsmall x hx
    have h4 : (γ * |CT| + Kz) * Real.exp (-((lam + ε') * x)) ≤ k₀ / 2 * Real.exp (-(lam * x)) := by
      rw [hsplit]
      calc (γ * |CT| + Kz) * (Real.exp (-(lam * x)) * Real.exp (-(ε' * x))) =
            Real.exp (-(lam * x)) * ((γ * |CT| + Kz) * Real.exp (-(ε' * x))) := by ring
        _ ≤ Real.exp (-(lam * x)) * (k₀ / 2) := mul_le_mul_of_nonneg_left hs hE.le
        _ = k₀ / 2 * Real.exp (-(lam * x)) := by ring
    rw [e]; nlinarith
  · have hWx' : W x ≤ |CW| * Real.exp (-(lam * x)) :=
      hWb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE.le)
    have : γ * W x ≤ γ * |CW| * Real.exp (-(lam * x)) := by
      have := mul_le_mul_of_nonneg_left hWx' hγ.le
      linarith [mul_assoc γ |CW| (Real.exp (-(lam * x)))]
    have h5 : γ * |CW| * Real.exp (-(lam * x)) ≤
        max (γ * |CW|) (max |CW| C) * Real.exp (-(lam * x)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le
    linarith
  · calc W x ≤ |CW| * Real.exp (-(lam * x)) :=
          hWb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE.le
  · exact (hU x hx0).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hE.le)

/-- `(e^{γx}W)' = e^{γx}Z` when `W' = Z − γW`. -/
private theorem hasDerivAt_expW {W Z : ℝ → ℝ} {γ x : ℝ} (hW : HasDerivAt W (Z x - γ * W x) x) :
    HasDerivAt (fun x => Real.exp (γ * x) * W x) (Real.exp (γ * x) * Z x) x := by
  have hE : HasDerivAt (fun x => Real.exp (γ * x)) (Real.exp (γ * x) * γ) x := by
    simpa using ((hasDerivAt_id x).const_mul γ).exp
  convert hE.mul hW using 1; ring

private theorem exp_mul_expNeg (s x : ℝ) : Real.exp (s * x) * Real.exp (-(s * x)) = 1 := by
  rw [← Real.exp_add]; simp

/-- **Case `λ = γ`.** -/
theorem tail_W_of_eq (hlam : 0 < lam) (hK₀ : 0 < K₀) (hε : 0 < ε) (hξ₀ : 0 ≤ ξ₀)
    (hW : ∀ x, ξ₀ ≤ x → HasDerivAt W (Z x - lam * W x) x)
    (hZ0 : ∀ x, ξ₀ ≤ x → 0 ≤ Z x) (hZ : ∀ x, ξ₀ ≤ x → Z x ≤ Kz * Real.exp (-(lam * x)))
    (hlead : ∀ x, ξ₀ ≤ x → |Z x - K₀ * Real.exp (-(lam * x))| ≤
      Kz * Real.exp (-((lam + ε) * x)))
    (hU : ∀ x, ξ₀ ≤ x → U x ≤ C * Real.exp (-(lam * x))) (hW0 : ∀ x, ξ₀ ≤ x → 0 ≤ W x) :
    ∃ ξ₂ k K, ξ₀ ≤ ξ₂ ∧ 0 < k ∧ ∀ x, ξ₂ ≤ x →
      k * ((1 + x) * Real.exp (-(lam * x))) ≤ lam * W x - Z x ∧
      lam * W x - Z x ≤ K * ((1 + x) * Real.exp (-(lam * x))) ∧
      W x ≤ K * ((1 + x) * Real.exp (-(lam * x))) ∧
      U x ≤ K * ((1 + x) * Real.exp (-(lam * x))) := by
  set g : ℝ → ℝ := fun x => Real.exp (lam * x) * W x with hg
  have hgd : ∀ x, ξ₀ ≤ x → HasDerivAt g (Real.exp (lam * x) * Z x) x :=
    fun x hx => hasDerivAt_expW (hW x hx)
  have hEZ : ∀ x, ξ₀ ≤ x → Real.exp (lam * x) * Z x ≤ |Kz| := fun x hx => by
    have := mul_le_mul_of_nonneg_left ((hZ x hx).trans (mul_le_mul_of_nonneg_right
      (le_abs_self Kz) (Real.exp_pos _).le)) (Real.exp_pos (lam * x)).le
    calc Real.exp (lam * x) * Z x ≤ Real.exp (lam * x) * (|Kz| * Real.exp (-(lam * x))) := this
      _ = |Kz| := by rw [mul_left_comm, exp_mul_expNeg, mul_one]
  -- `g ≤ g(ξ₀) + |Kz|(x − ξ₀)`
  have hgup : ∀ x, ξ₀ ≤ x → g x ≤ g ξ₀ + |Kz| * (x - ξ₀) := fun x hx => by
    have := le_of_deriv_ge (f := fun x => |Kz| * x - g x)
      (f' := fun y => |Kz| - Real.exp (lam * y) * Z y) (m := 0)
      (fun y hy => (((hasDerivAt_id y).const_mul |Kz|).sub (hgd y hy)).congr_deriv
        (by rw [mul_one]))
      (fun y hy => by have := hEZ y hy; linarith) x hx
    linarith
  -- `Z ≥ (K₀/2)e^{−λx}` eventually, so `g` grows linearly
  obtain ⟨x₃, hx₃, hsmall⟩ := eventually_small (K := |Kz|) (ξ₀ := ξ₀) hε (half_pos hK₀)
  have hZlow : ∀ x, x₃ ≤ x → K₀ / 2 ≤ Real.exp (lam * x) * Z x := fun x hx => by
    have hx0 := hx₃.trans hx
    have hL := hlead x hx0
    have h2 : Kz * Real.exp (-((lam + ε) * x)) ≤ |Kz| * Real.exp (-((lam + ε) * x)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h3 : K₀ * Real.exp (-(lam * x)) - |Kz| * Real.exp (-((lam + ε) * x)) ≤ Z x := by
      have := neg_abs_le (Z x - K₀ * Real.exp (-(lam * x))); linarith
    have h4 : Real.exp (lam * x) * (|Kz| * Real.exp (-((lam + ε) * x))) =
        |Kz| * Real.exp (-(ε * x)) := by
      rw [← expNeg_mul_expNeg lam ε x]
      have := exp_mul_expNeg lam x
      linear_combination (|Kz| * Real.exp (-(ε * x))) * this
    have h5 := hsmall x hx
    have h6 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (lam * x)).le
    rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (lam * x)) K₀, mul_assoc, exp_mul_expNeg,
      h4] at h6
    linarith
  have hglow : ∀ x, x₃ ≤ x → K₀ / 2 * (x - x₃) ≤ g x := fun x hx => by
    have := le_of_deriv_ge (m := K₀ / 2) (fun y hy => hgd y (hx₃.trans hy)) hZlow x hx
    have h0 : 0 ≤ g x₃ := mul_nonneg (Real.exp_pos _).le (hW0 x₃ hx₃)
    linarith
  -- constants
  set A := |g ξ₀| + |Kz| with hA
  set x₄ := 2 * |x₃| + 1 + 4 * |Kz| / (lam * K₀) with hx₄
  have hx₃₄ : x₃ ≤ x₄ := by
    have : 0 ≤ 4 * |Kz| / (lam * K₀) := by positivity
    linarith [le_abs_self x₃, abs_nonneg x₃]
  refine ⟨x₄, lam * K₀ / 4, max (lam * A) (max A |C|), hx₃.trans hx₃₄, by positivity,
    fun x hx => ?_⟩
  have hx3 : x₃ ≤ x := hx₃₄.trans hx
  have hx0 : ξ₀ ≤ x := hx₃.trans hx3
  have hxp : 0 ≤ x := hξ₀.trans hx0
  have hE := Real.exp_pos (-(lam * x))
  have hWg : W x = g x * Real.exp (-(lam * x)) := by
    simp only [hg]; rw [mul_comm (Real.exp (lam * x)), mul_assoc, exp_mul_expNeg, mul_one]
  have hWup : W x ≤ A * ((1 + x) * Real.exp (-(lam * x))) := by
    rw [hWg]
    have h1 := hgup x hx0
    have h2 : g ξ₀ + |Kz| * (x - ξ₀) ≤ A * (1 + x) := by
      have := le_abs_self (g ξ₀)
      have : |Kz| * (x - ξ₀) ≤ |Kz| * (1 + x) := mul_le_mul_of_nonneg_left (by linarith)
        (abs_nonneg _)
      nlinarith [abs_nonneg (g ξ₀), abs_nonneg Kz]
    have := mul_le_mul_of_nonneg_right (h1.trans h2) hE.le
    linarith [mul_assoc A (1 + x) (Real.exp (-(lam * x)))]
  have hZx := hZ x hx0
  have hZ0x := hZ0 x hx0
  have hK : 0 ≤ A := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `λW − Z ≥ (λK₀/2)(x − x₃)e^{−λx} − |Kz|e^{−λx} ≥ (λK₀/4)(1 + x)e^{−λx}`
    have hWl : K₀ / 2 * (x - x₃) * Real.exp (-(lam * x)) ≤ W x := by
      rw [hWg]; exact mul_le_mul_of_nonneg_right (hglow x hx3) hE.le
    have hZu : Z x ≤ |Kz| * Real.exp (-(lam * x)) :=
      hZx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE.le)
    have hlin : lam * K₀ / 4 * (1 + x) ≤ lam * (K₀ / 2 * (x - x₃)) - |Kz| := by
      have h1 : 4 * |Kz| / (lam * K₀) * (lam * K₀) = 4 * |Kz| := by field_simp
      have h2 : 2 * |x₃| + 1 + 4 * |Kz| / (lam * K₀) ≤ x := hx
      have h3 := le_abs_self x₃
      have hlk : 0 < lam * K₀ := mul_pos hlam hK₀
      nlinarith
    have := mul_le_mul_of_nonneg_right hlin hE.le
    nlinarith
  · have : lam * W x ≤ lam * A * ((1 + x) * Real.exp (-(lam * x))) := by
      have := mul_le_mul_of_nonneg_left hWup hlam.le; linarith
    have h5 : lam * A * ((1 + x) * Real.exp (-(lam * x))) ≤
        max (lam * A) (max A |C|) * ((1 + x) * Real.exp (-(lam * x))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  · exact hWup.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity))
  · calc U x ≤ C * Real.exp (-(lam * x)) := hU x hx0
      _ ≤ |C| * ((1 + x) * Real.exp (-(lam * x))) := by
          have h1 : C * Real.exp (-(lam * x)) ≤ |C| * Real.exp (-(lam * x)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hE.le
          have h2 : Real.exp (-(lam * x)) ≤ (1 + x) * Real.exp (-(lam * x)) := by nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (by positivity)

/-- **Case `γ < λ`.** -/
theorem tail_W_of_gt {ρ' : ℝ} (hγl : γ < lam) (hγ : 0 < γ) (hγρ : γ < ρ') (hξ₀ : 0 ≤ ξ₀)
    (hW : ∀ x, ξ₀ ≤ x → HasDerivAt W (Z x - γ * W x) x)
    (hZ0 : ∀ x, ξ₀ ≤ x → 0 ≤ Z x) (hZ : ∀ x, ξ₀ ≤ x → Z x ≤ Kz * Real.exp (-(ρ' * x)))
    (hU : ∀ x, ξ₀ ≤ x → U x ≤ C * Real.exp (-(lam * x))) (hWpos : 0 < W ξ₀) :
    ∃ ξ₂ k K, ξ₀ ≤ ξ₂ ∧ 0 < k ∧ ∀ x, ξ₂ ≤ x →
      k * Real.exp (-(γ * x)) ≤ γ * W x - Z x ∧ γ * W x - Z x ≤ K * Real.exp (-(γ * x)) ∧
      W x ≤ K * Real.exp (-(γ * x)) ∧ U x ≤ K * Real.exp (-(γ * x)) := by
  set g : ℝ → ℝ := fun x => Real.exp (γ * x) * W x with hg
  have hgd : ∀ x, ξ₀ ≤ x → HasDerivAt g (Real.exp (γ * x) * Z x) x :=
    fun x hx => hasDerivAt_expW (hW x hx)
  set δ := ρ' - γ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hgb : ∀ x, ξ₀ ≤ x → |Real.exp (γ * x) * Z x| ≤ |Kz| * Real.exp (-(δ * x)) :=
    fun x hx => by
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hZ0 x hx))]
      have := mul_le_mul_of_nonneg_left ((hZ x hx).trans (mul_le_mul_of_nonneg_right
        (le_abs_self Kz) (Real.exp_pos _).le)) (Real.exp_pos (γ * x)).le
      calc Real.exp (γ * x) * Z x ≤ Real.exp (γ * x) * (|Kz| * Real.exp (-(ρ' * x))) := this
        _ = |Kz| * Real.exp (-(δ * x)) := by
            rw [mul_left_comm, ← Real.exp_add, hδ]; ring_nf
  obtain ⟨L, hL⟩ := exists_limit_rate hδ0 hgd hgb
  set g₀ := g ξ₀ with hg₀
  have hg₀ : 0 < g₀ := mul_pos (Real.exp_pos _) hWpos
  have hgmono : ∀ x, ξ₀ ≤ x → g₀ ≤ g x := fun x hx => by
    have := le_of_deriv_ge (m := 0) hgd (fun y hy => mul_nonneg (Real.exp_pos _).le (hZ0 y hy))
      x hx
    linarith
  obtain ⟨x₃, hx₃, hsmall⟩ := eventually_small (K := |Kz|) (ξ₀ := ξ₀) hδ0 (half_pos
    (mul_pos hγ hg₀))
  set A := |L| + |Kz| / δ with hA
  refine ⟨x₃, γ * g₀ / 2, max (γ * A) (max A |C|), hx₃, by positivity, fun x hx => ?_⟩
  have hx0 : ξ₀ ≤ x := hx₃.trans hx
  have hxp : 0 ≤ x := hξ₀.trans hx0
  have hE := Real.exp_pos (-(γ * x))
  have hWg : W x = g x * Real.exp (-(γ * x)) := by
    simp only [hg]; rw [mul_comm (Real.exp (γ * x)), mul_assoc, exp_mul_expNeg, mul_one]
  have hgA : g x ≤ A := by
    have h1 := hL x hx0
    have h2 : |Kz| / δ * Real.exp (-(δ * x)) ≤ |Kz| / δ :=
      mul_le_of_le_one_right (by positivity) (expNeg_le_one hδ0.le hxp)
    rw [abs_le] at h1
    have := le_abs_self L
    linarith
  have hWup : W x ≤ A * Real.exp (-(γ * x)) := by
    rw [hWg]; exact mul_le_mul_of_nonneg_right hgA hE.le
  have hA0 : 0 ≤ A := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `γW − Z ≥ γg₀e^{−γx} − |Kz|e^{−ρ'x}`
    have hWl : g₀ * Real.exp (-(γ * x)) ≤ W x := by
      rw [hWg]; exact mul_le_mul_of_nonneg_right (hgmono x hx0) hE.le
    have hZu : Z x ≤ |Kz| * Real.exp (-(ρ' * x)) :=
      (hZ x hx0).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    have hsplit : Real.exp (-(ρ' * x)) = Real.exp (-(γ * x)) * Real.exp (-(δ * x)) := by
      rw [expNeg_mul_expNeg, hδ]; ring_nf
    have h5 := hsmall x hx
    have h6 : |Kz| * Real.exp (-(ρ' * x)) ≤ γ * g₀ / 2 * Real.exp (-(γ * x)) := by
      rw [hsplit]
      calc |Kz| * (Real.exp (-(γ * x)) * Real.exp (-(δ * x))) =
            Real.exp (-(γ * x)) * (|Kz| * Real.exp (-(δ * x))) := by ring
        _ ≤ Real.exp (-(γ * x)) * (γ * g₀ / 2) := mul_le_mul_of_nonneg_left h5 hE.le
        _ = γ * g₀ / 2 * Real.exp (-(γ * x)) := by ring
    have := mul_le_mul_of_nonneg_left hWl hγ.le
    nlinarith
  · have : γ * W x ≤ γ * A * Real.exp (-(γ * x)) := by
      have := mul_le_mul_of_nonneg_left hWup hγ.le; linarith
    have h5 : γ * A * Real.exp (-(γ * x)) ≤ max (γ * A) (max A |C|) * Real.exp (-(γ * x)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le
    linarith [hZ0 x hx0]
  · exact hWup.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      hE.le)
  · calc U x ≤ C * Real.exp (-(lam * x)) := hU x hx0
      _ ≤ |C| * Real.exp (-(γ * x)) := by
          have h1 := le_abs_self C
          have h2 : Real.exp (-(lam * x)) ≤ Real.exp (-(γ * x)) := expNeg_le_expNeg hγl.le hxp
          nlinarith [abs_nonneg C, Real.exp_pos (-(lam * x))]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hE.le

end ReactionDiffusionLib.LV

end
