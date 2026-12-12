/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound
public import ReactionDiffusionLib.Foundations.LinearODETools.AntitoneGlueChoices
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# First-order decay estimates on a half-line

Second-order profile equations factor into two first-order ones, e.g.
`U'' + cU' + (1 − a)U = (∂ + Λ)(∂ + λ)U`. The tails then follow from two elementary facts on a
half-line `[ξ₀, ∞)`:

* `first_order_decay`: if `Y' + ΛY = f` with `|f| ≤ He^{−σξ}` and `σ < Λ`, then
  `|Y| ≤ Ce^{−σξ}`;
* `exists_limit_rate`: if `|g'| ≤ Ce^{−εξ}` with `ε > 0`, then `g → L` and
  `|g − L| ≤ (C/ε)e^{−εξ}`.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- Monotonicity on a half-line from a sign of the derivative. -/
theorem le_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ x, x₀ ≤ x → HasDerivAt f (f' x) x) (h : ∀ x, x₀ ≤ x → 0 ≤ f' x) {x y : ℝ}
    (hx : x₀ ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  have := le_of_deriv_ge (m := 0) (fun z hz => hf z (hx.trans hz))
    (fun z hz => h z (hx.trans hz)) y hxy
  linarith

/-- **First-order decay.** If `Y' + ΛY = f` on `[ξ₀, ∞)` (`ξ₀ ≥ 0`) with `|f| ≤ He^{−σξ}` and
`σ < Λ`, then `|Y| ≤ Ce^{−σξ}` on `[ξ₀, ∞)`. -/
theorem first_order_decay {Y Y' f : ℝ → ℝ} {Λ σ H ξ₀ : ℝ} (hσΛ : σ < Λ)
    (h₀ : 0 ≤ ξ₀) (hY : ∀ x, ξ₀ ≤ x → HasDerivAt Y (Y' x) x)
    (heq : ∀ x, ξ₀ ≤ x → Y' x + Λ * Y x = f x)
    (hf : ∀ x, ξ₀ ≤ x → |f x| ≤ H * Real.exp (-(σ * x))) :
    ∃ C, ∀ x, ξ₀ ≤ x → |Y x| ≤ C * Real.exp (-(σ * x)) := by
  set δ := Λ - σ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hH : 0 ≤ H := by
    have := (abs_nonneg _).trans (hf ξ₀ le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _) |> fun h => by
      by_contra hn; push Not at hn
      have := mul_neg_of_neg_of_pos hn (Real.exp_pos (-(σ * ξ₀))); linarith
  -- `e^{Λx}Y ∓ H e^{δx}/δ` are monotone
  have hE : ∀ x, HasDerivAt (fun x => Real.exp (Λ * x)) (Real.exp (Λ * x) * Λ) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul Λ).exp
  have hD : ∀ x, HasDerivAt (fun x => H * Real.exp (δ * x) / δ) (H * Real.exp (δ * x)) x :=
    fun x => by
      have := ((((hasDerivAt_id' x).const_mul δ).exp).const_mul H).div_const δ
      convert this using 1; field_simp
  have key : ∀ x, ξ₀ ≤ x → |Real.exp (Λ * x) * f x| ≤ H * Real.exp (δ * x) := fun x hx => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (Λ * x) * |f x| ≤ Real.exp (Λ * x) * (H * Real.exp (-(σ * x))) :=
          mul_le_mul_of_nonneg_left (hf x hx) (Real.exp_pos _).le
      _ = H * Real.exp (δ * x) := by
          rw [mul_left_comm, ← Real.exp_add, hδ]; ring_nf
  have hd : ∀ x, ξ₀ ≤ x → HasDerivAt (fun x => Real.exp (Λ * x) * Y x)
      (Real.exp (Λ * x) * f x) x := fun x hx => by
    have := (hE x).mul (hY x hx)
    convert this using 1
    rw [← heq x hx]; ring
  have hup : ∀ x, ξ₀ ≤ x → Real.exp (Λ * x) * Y x - H * Real.exp (δ * x) / δ ≤
      Real.exp (Λ * ξ₀) * Y ξ₀ - H * Real.exp (δ * ξ₀) / δ := fun x hx => by
    have := le_of_deriv_nonneg_Ici (f := fun x => -(Real.exp (Λ * x) * Y x -
      H * Real.exp (δ * x) / δ)) (fun z hz => ((hd z hz).sub (hD z)).neg)
      (fun z hz => by have := key z hz; have := le_abs_self (Real.exp (Λ * z) * f z); linarith)
      le_rfl hx
    linarith
  have hlo : ∀ x, ξ₀ ≤ x → Real.exp (Λ * ξ₀) * Y ξ₀ + H * Real.exp (δ * ξ₀) / δ ≤
      Real.exp (Λ * x) * Y x + H * Real.exp (δ * x) / δ := fun x hx =>
    le_of_deriv_nonneg_Ici (f := fun x => Real.exp (Λ * x) * Y x + H * Real.exp (δ * x) / δ)
      (fun z hz => (hd z hz).add (hD z))
      (fun z hz => by have := key z hz; have := neg_abs_le (Real.exp (Λ * z) * f z); linarith)
      le_rfl hx
  set A := Real.exp (Λ * ξ₀) * |Y ξ₀| with hA
  refine ⟨A + H / δ, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := h₀.trans hx
  have hEΛ := Real.exp_pos (Λ * x)
  have hEσ := Real.exp_pos (-(σ * x))
  -- `|e^{Λx}Y| ≤ A + H e^{δx}/δ`
  have hb : |Real.exp (Λ * x) * Y x| ≤ A + H * Real.exp (δ * x) / δ := by
    have h1 := hup x hx
    have h2 := hlo x hx
    have h3 := le_abs_self (Y ξ₀)
    have h4 := neg_abs_le (Y ξ₀)
    have h5 : 0 ≤ H * Real.exp (δ * ξ₀) / δ := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (Λ * ξ₀)).le
    have h7 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (Λ * ξ₀)).le
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hEΛ] at hb
  -- divide by `e^{Λx}`: `|Y| ≤ A e^{−Λx} + (H/δ) e^{−σx}`
  have e1 : Real.exp (δ * x) = Real.exp (Λ * x) * Real.exp (-(σ * x)) := by
    rw [← Real.exp_add, hδ]; ring_nf
  have e2 : Real.exp (-(Λ * x)) ≤ Real.exp (-(σ * x)) := Real.exp_le_exp.2 (by nlinarith)
  have hA0 : 0 ≤ A := by positivity
  have h1 : |Y x| ≤ A * Real.exp (-(Λ * x)) + H / δ * Real.exp (-(σ * x)) := by
    have : Real.exp (Λ * x) * |Y x| ≤
        Real.exp (Λ * x) * (A * Real.exp (-(Λ * x)) + H / δ * Real.exp (-(σ * x))) := by
      have e3 : Real.exp (Λ * x) * Real.exp (-(Λ * x)) = 1 := by
        rw [← Real.exp_add]; simp
      have e4 : Real.exp (Λ * x) * (A * Real.exp (-(Λ * x))) = A := by
        rw [mul_left_comm, e3, mul_one]
      have e5 : Real.exp (Λ * x) * (H / δ * Real.exp (-(σ * x))) = H * Real.exp (δ * x) / δ := by
        rw [e1]; ring
      rw [mul_add, e4, e5]
      exact hb
    exact le_of_mul_le_mul_left this hEΛ
  calc |Y x| ≤ A * Real.exp (-(Λ * x)) + H / δ * Real.exp (-(σ * x)) := h1
    _ ≤ A * Real.exp (-(σ * x)) + H / δ * Real.exp (-(σ * x)) := by gcongr
    _ = (A + H / δ) * Real.exp (-(σ * x)) := by ring

/-- **Limit at a rate.** If `|g'| ≤ Ce^{−εξ}` on `[ξ₀, ∞)` with `ε > 0`, then there is `L` with
`|g − L| ≤ (C/ε)e^{−εξ}` on `[ξ₀, ∞)`. -/
theorem exists_limit_rate {g g' : ℝ → ℝ} {C ε ξ₀ : ℝ} (hε : 0 < ε)
    (hg : ∀ x, ξ₀ ≤ x → HasDerivAt g (g' x) x)
    (hb : ∀ x, ξ₀ ≤ x → |g' x| ≤ C * Real.exp (-(ε * x))) :
    ∃ L, ∀ x, ξ₀ ≤ x → |g x - L| ≤ C / ε * Real.exp (-(ε * x)) := by
  have hE : ∀ x, HasDerivAt (fun x => C / ε * Real.exp (-(ε * x)))
      (-(C * Real.exp (-(ε * x)))) x := fun x => by
    have := (hasDerivAt_expNeg ε x).const_mul (C / ε)
    convert this using 1; field_simp
  set hp : ℝ → ℝ := fun x => g x + C / ε * Real.exp (-(ε * x)) with hhp
  set hm : ℝ → ℝ := fun x => g x - C / ε * Real.exp (-(ε * x)) with hhm
  have hpd : ∀ x y, ξ₀ ≤ x → x ≤ y → hp y ≤ hp x := fun x y hx hxy => by
    have := le_of_deriv_nonneg_Ici (f := fun x => -hp x)
      (fun z hz => ((hg z hz).add (hE z)).neg)
      (fun z hz => by have := hb z hz; have := le_abs_self (g' z); linarith) hx hxy
    simp only [hhp] at this ⊢; linarith
  have hmd : ∀ x y, ξ₀ ≤ x → x ≤ y → hm x ≤ hm y := fun x y hx hxy =>
    le_of_deriv_nonneg_Ici (f := hm) (fun z hz => (hg z hz).sub (hE z))
      (fun z hz => by have := hb z hz; have := neg_abs_le (g' z); linarith) hx hxy
  have hmp : ∀ x, hm x ≤ hp x := fun x => by
    simp only [hhm, hhp]
    have : 0 ≤ C / ε * Real.exp (-(ε * x)) ∨ C / ε * Real.exp (-(ε * x)) < 0 := le_or_gt _ _
    rcases this with h | h
    · linarith
    · -- then `C < 0`, impossible at `ξ₀`
      exfalso
      have hC : C < 0 := by
        by_contra hc; push Not at hc
        have : 0 ≤ C / ε * Real.exp (-(ε * x)) := by positivity
        linarith
      have := (abs_nonneg _).trans (hb ξ₀ le_rfl)
      have := mul_neg_of_neg_of_pos hC (Real.exp_pos (-(ε * ξ₀)))
      linarith
  -- `G = hp ∘ max ξ₀` is antitone and bounded below
  set G : ℝ → ℝ := fun x => hp (max x ξ₀) with hG
  have hGa : Antitone G := fun x y hxy =>
    hpd _ _ (le_max_right _ _) (max_le_max hxy le_rfl)
  have hGb : BddBelow (range G) := ⟨hm ξ₀, by
    rintro _ ⟨x, rfl⟩
    exact (hmd _ _ le_rfl (le_max_right x ξ₀)).trans (hmp _)⟩
  have hlim := tendsto_atTop_ciInf hGa hGb
  set L := ⨅ x, G x
  refine ⟨L, fun x hx => ?_⟩
  have h1 : L ≤ hp x := by
    have := hGa.le_of_tendsto hlim x
    simpa [hG, max_eq_left hx] using this
  have h2 : hm x ≤ L := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    exact (hmd _ _ hx (hy.trans (le_max_left y ξ₀))).trans (hmp _)
  simp only [hhp, hhm] at h1 h2
  rw [abs_le]; constructor <;> linarith

end ReactionDiffusionLib.ODE

end
