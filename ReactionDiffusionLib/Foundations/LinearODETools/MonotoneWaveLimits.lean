/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.WavePositivitySpeedBound

/-!
# Limits of bounded monotone waves are equilibria

* `reaction_limit_eq_zero`: if `D U'' + c U' + G = 0` on `ℝ` with `U` bounded, `D > 0`, and
  `G → f` at `+∞`, then `f = 0`. (Integrate: `(D U' + c U)' = −G`; if `f ≠ 0` then `U'` tends to
  `∓∞` and `U` is unbounded.)
* `reaction_limit_eq_zero_atBot`: the same at `−∞`, by reflection.
* `wave_limits`: a bounded antitone solution of the two-component system has limits at `±∞`, and
  they are zeros of both reaction terms.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- **Limits are equilibria, scalar form at `+∞`.** -/
theorem reaction_limit_eq_zero {U U' U'' G : ℝ → ℝ} {D c f M : ℝ} (hD : 0 < D)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (heq : ∀ x, D * U'' x + c * U' x + G x = 0) (hbdd : ∀ x, |U x| ≤ M)
    (hG : Tendsto G atTop (𝓝 f)) : f = 0 := by
  -- `Γ = D U' + c U` has derivative `−G`
  have hΓ : ∀ x, HasDerivAt (fun x => D * U' x + c * U x) (-G x) x := fun x => by
    have := ((hU' x).const_mul D).add ((hU x).const_mul c)
    exact this.congr_deriv (by linarith [heq x])
  have hM : ∀ x, -M ≤ U x ∧ U x ≤ M := fun x => abs_le.1 (hbdd x)
  rcases lt_trichotomy f 0 with hf | hf | hf
  · -- `f < 0`: `U'` eventually `≥ 1`, so `U` is unbounded above
    exfalso
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (hG.eventually (gt_mem_nhds (by linarith :
      f < f / 2)))
    have hlin := le_of_deriv_ge (m := -f / 2) (fun x _ => hΓ x)
      (fun x hx => by have := hx₁ x hx; linarith)
    -- `D U' x ≥ Γ(x₁) − f/2 (x − x₁) − c U x ≥ D` for large `x`
    set K := D * U' x₁ + c * U x₁ - |c| * M with hK
    obtain ⟨x₂, hx₂d⟩ : ∃ x₂, x₂ = max x₁ (x₁ + (D - K) / (-f / 2)) := ⟨_, rfl⟩
    have hU'1 : ∀ x, x₂ ≤ x → 1 ≤ U' x := by
      intro x hx
      have hx1 : x₁ ≤ x := (le_max_left _ _).trans (hx₂d ▸ hx)
      have h := hlin x hx1
      have hcU : c * U x ≤ |c| * M := by
        calc c * U x ≤ |c * U x| := le_abs_self _
          _ = |c| * |U x| := abs_mul _ _
          _ ≤ |c| * M := mul_le_mul_of_nonneg_left (hbdd x) (abs_nonneg c)
      have hx2 : x₁ + (D - K) / (-f / 2) ≤ x := (le_max_right _ _).trans (hx₂d ▸ hx)
      have hgain : D - K ≤ -f / 2 * (x - x₁) := by
        have hpos : 0 < -f / 2 := by linarith
        have h3 : (D - K) / (-f / 2) ≤ x - x₁ := by linarith
        have := (div_le_iff₀ hpos).1 h3
        linarith
      have : D * 1 ≤ D * U' x := by rw [hK] at hgain; nlinarith
      exact le_of_mul_le_mul_left this hD
    have hgrow := le_of_deriv_ge (m := 1) (fun x _ => hU x) hU'1
    have hM0 : 0 ≤ M := (abs_nonneg (U 0)).trans (hbdd 0)
    have := hgrow (x₂ + 2 * M + 1) (by linarith)
    have h1 := (hM x₂).1
    have h2 := (hM (x₂ + 2 * M + 1)).2
    linarith
  · exact hf
  · -- `f > 0`: `U'` eventually `≤ −1`, so `U` is unbounded below
    exfalso
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (hG.eventually (lt_mem_nhds (by linarith :
      f / 2 < f)))
    have hlin := le_of_deriv_ge (m := f / 2) (fun x _ => (hΓ x).neg)
      (fun x hx => by have := hx₁ x hx; linarith)
    set K := D * U' x₁ + c * U x₁ + |c| * M with hK
    obtain ⟨x₂, hx₂d⟩ : ∃ x₂, x₂ = max x₁ (x₁ + (K + D) / (f / 2)) := ⟨_, rfl⟩
    have hU'1 : ∀ x, x₂ ≤ x → -1 ≥ U' x := by
      intro x hx
      have hx1 : x₁ ≤ x := (le_max_left _ _).trans (hx₂d ▸ hx)
      have h := hlin x hx1
      simp only [Pi.neg_apply] at h
      have hcU : -(|c| * M) ≤ c * U x := by
        have : |c * U x| ≤ |c| * M := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdd x) (abs_nonneg c)
        linarith [neg_abs_le (c * U x)]
      have hx2 : x₁ + (K + D) / (f / 2) ≤ x := (le_max_right _ _).trans (hx₂d ▸ hx)
      have hgain : K + D ≤ f / 2 * (x - x₁) := by
        have hpos : 0 < f / 2 := by linarith
        have h3 : (K + D) / (f / 2) ≤ x - x₁ := by linarith
        have := (div_le_iff₀ hpos).1 h3
        linarith
      have : D * U' x ≤ D * (-1) := by rw [hK] at hgain; nlinarith
      exact le_of_mul_le_mul_left this hD
    have hgrow := le_of_deriv_ge (m := 1) (fun x _ => (hU x).neg)
      (fun x hx => by have := hU'1 x hx; linarith)
    have hM0 : 0 ≤ M := (abs_nonneg (U 0)).trans (hbdd 0)
    have := hgrow (x₂ + 2 * M + 1) (by linarith)
    have h1 := (hM x₂).2
    have h2 := (hM (x₂ + 2 * M + 1)).1
    simp only [Pi.neg_apply] at this
    linarith

/-- **Limits are equilibria, scalar form at `−∞`** (by reflection `x ↦ −x`). -/
theorem reaction_limit_eq_zero_atBot {U U' U'' G : ℝ → ℝ} {D c f M : ℝ} (hD : 0 < D)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (heq : ∀ x, D * U'' x + c * U' x + G x = 0) (hbdd : ∀ x, |U x| ≤ M)
    (hG : Tendsto G atBot (𝓝 f)) : f = 0 := by
  refine reaction_limit_eq_zero (U := fun x => U (-x)) (U' := fun x => -U' (-x))
    (U'' := fun x => U'' (-x)) (G := fun x => G (-x)) (c := -c) hD (fun x => ?_) (fun x => ?_)
    (fun x => ?_) (fun x => hbdd (-x)) (hG.comp tendsto_neg_atTop_atBot)
  · exact ((hU (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  · have := ((hU' (-x)).comp x (hasDerivAt_neg x)).neg
    exact this.congr_deriv (by ring)
  · have := heq (-x)
    linarith

/-- **Limits of monotone waves are equilibria.** A bounded antitone `C²` solution of the
two-component wave system with continuous reaction terms has limits at `±∞`, which are zeros of
`F₁` and `F₂`. -/
theorem wave_limits {U W U' U'' W' W'' : ℝ → ℝ} {D₁ D₂ c lo₁ hi₁ lo₂ hi₂ : ℝ}
    {F₁ F₂ : ℝ → ℝ → ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hF₁ : Continuous (Function.uncurry F₁)) (hF₂ : Continuous (Function.uncurry F₂))
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (hW : ∀ x, HasDerivAt W (W' x) x) (hW' : ∀ x, HasDerivAt W' (W'' x) x)
    (he₁ : ∀ x, D₁ * U'' x + c * U' x + F₁ (U x) (W x) = 0)
    (he₂ : ∀ x, D₂ * W'' x + c * W' x + F₂ (U x) (W x) = 0)
    (haU : Antitone U) (haW : Antitone W) (hbU : ∀ x, lo₁ ≤ U x ∧ U x ≤ hi₁)
    (hbW : ∀ x, lo₂ ≤ W x ∧ W x ≤ hi₂) :
    ∃ Lm₁ Lm₂ Lp₁ Lp₂ : ℝ, Tendsto U atBot (𝓝 Lm₁) ∧ Tendsto W atBot (𝓝 Lm₂) ∧
      Tendsto U atTop (𝓝 Lp₁) ∧ Tendsto W atTop (𝓝 Lp₂) ∧
      F₁ Lm₁ Lm₂ = 0 ∧ F₂ Lm₁ Lm₂ = 0 ∧ F₁ Lp₁ Lp₂ = 0 ∧ F₂ Lp₁ Lp₂ = 0 := by
  have bddA : ∀ {g : ℝ → ℝ} {lo hi : ℝ}, (∀ x, lo ≤ g x ∧ g x ≤ hi) →
      BddAbove (range g) ∧ BddBelow (range g) := fun h =>
    ⟨⟨_, by rintro _ ⟨x, rfl⟩; exact (h x).2⟩, ⟨_, by rintro _ ⟨x, rfl⟩; exact (h x).1⟩⟩
  have tU1 := tendsto_atTop_ciInf haU (bddA hbU).2
  have tU2 := tendsto_atBot_ciSup haU (bddA hbU).1
  have tW1 := tendsto_atTop_ciInf haW (bddA hbW).2
  have tW2 := tendsto_atBot_ciSup haW (bddA hbW).1
  have absb : ∀ {g : ℝ → ℝ} {lo hi : ℝ}, (∀ x, lo ≤ g x ∧ g x ≤ hi) →
      ∀ x, |g x| ≤ |lo| + |hi| := fun {g lo hi} h x => by
    rw [abs_le]
    constructor <;> linarith [(h x).1, (h x).2, neg_abs_le lo, le_abs_self hi, abs_nonneg lo,
      abs_nonneg hi]
  have g1p := (hF₁.tendsto _).comp (tU1.prodMk_nhds tW1)
  have g2p := (hF₂.tendsto _).comp (tU1.prodMk_nhds tW1)
  have g1m := (hF₁.tendsto _).comp (tU2.prodMk_nhds tW2)
  have g2m := (hF₂.tendsto _).comp (tU2.prodMk_nhds tW2)
  refine ⟨_, _, _, _, tU2, tW2, tU1, tW1, ?_, ?_, ?_, ?_⟩
  · exact reaction_limit_eq_zero_atBot hD₁ hU hU' he₁ (absb hbU) g1m
  · exact reaction_limit_eq_zero_atBot hD₂ hW hW' he₂ (absb hbW) g2m
  · exact reaction_limit_eq_zero hD₁ hU hU' he₁ (absb hbU) g1p
  · exact reaction_limit_eq_zero hD₂ hW hW' he₂ (absb hbW) g2p

end ReactionDiffusionLib.ODE

end
