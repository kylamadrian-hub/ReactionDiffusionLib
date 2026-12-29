/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bounded functions on a left half-line: bounds for the derivative

Two elementary facts on a function which is bounded on `(−∞, β]`.

## Main statements

* `eq_zero_of_tendsto_deriv_of_bounded_Iic`: if the derivative has a limit at `−∞`, the limit
  is `0`.
* `abs_le_div_of_bounded_Iic`: if `|y'' + p y'| ≤ F` with `p > 0`, then `|y'| ≤ F / p`.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- A lower bound `m` for the derivative on `(−∞, x₀]` gives `g x ≤ g x₀ − m (x₀ − x)`. -/
theorem le_sub_of_le_deriv_Iic {g g' : ℝ → ℝ} {x₀ m : ℝ}
    (hg : ∀ x ≤ x₀, HasDerivAt g (g' x) x) (hm : ∀ x ≤ x₀, m ≤ g' x) :
    ∀ x ≤ x₀, g x ≤ g x₀ - m * (x₀ - x) := by
  intro x hx
  have hd : ∀ y ≤ x₀, HasDerivAt (fun y => g y - m * y) (g' y - m) y := fun y hy => by
    have h := (hg y hy).sub ((hasDerivAt_id y).const_mul m)
    simp only [id, mul_one] at h
    exact h
  have hmono : MonotoneOn (fun y => g y - m * y) (Iic x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic x₀)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Iic] at hy
      exact (hd y hy.le).differentiableAt.differentiableWithinAt
    · rw [interior_Iic] at hy
      rw [(hd y hy.le).deriv]
      linarith [hm y hy.le]
  have := hmono (mem_Iic.2 hx) (mem_Iic.2 le_rfl) hx
  simp only at this
  linarith

private theorem not_pos_of_tendsto_deriv_of_bounded_Iic {g g' : ℝ → ℝ} {β L M : ℝ}
    (hg : ∀ x ≤ β, HasDerivAt g (g' x) x) (hlim : Tendsto g' atBot (𝓝 L))
    (hM : ∀ x ≤ β, |g x| ≤ M) : L ≤ 0 := by
  by_contra hL
  rw [not_le] at hL
  obtain ⟨x₁, hx₁⟩ := eventually_atBot.1 (hlim.eventually (eventually_ge_nhds (half_lt_self hL)))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = min x₁ β := ⟨_, rfl⟩
  have h1 : x₀ ≤ x₁ := hx₀ ▸ min_le_left _ _
  have h2 : x₀ ≤ β := hx₀ ▸ min_le_right _ _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM β le_rfl)
  have hpt : x₀ - (4 * M + 2) / L ≤ x₀ := by
    have : 0 ≤ (4 * M + 2) / L := by positivity
    linarith
  have key := le_sub_of_le_deriv_Iic (g := g) (g' := g') (m := L / 2)
    (fun x hx => hg x (hx.trans h2)) (fun x hx => hx₁ x (hx.trans h1))
    (x₀ - (4 * M + 2) / L) hpt
  have e : L / 2 * (x₀ - (x₀ - (4 * M + 2) / L)) = 2 * M + 1 := by
    field_simp
    ring
  rw [e] at key
  have h3 := abs_le.1 (hM x₀ h2)
  have h4 := abs_le.1 (hM (x₀ - (4 * M + 2) / L) (hpt.trans h2))
  linarith [h3.2, h4.1]

/-- If `g` is bounded on `(−∞, β]` and `g'` has a limit at `−∞`, the limit is `0`. -/
theorem eq_zero_of_tendsto_deriv_of_bounded_Iic {g g' : ℝ → ℝ} {β L M : ℝ}
    (hg : ∀ x ≤ β, HasDerivAt g (g' x) x) (hlim : Tendsto g' atBot (𝓝 L))
    (hM : ∀ x ≤ β, |g x| ≤ M) : L = 0 := by
  refine le_antisymm (not_pos_of_tendsto_deriv_of_bounded_Iic hg hlim hM) ?_
  have := not_pos_of_tendsto_deriv_of_bounded_Iic (g := fun x => -g x) (g' := fun x => -g' x)
    (L := -L) (M := M) (fun x hx => (hg x hx).neg) hlim.neg (fun x hx => by
      rw [abs_neg]
      exact hM x hx)
  linarith

private theorem neg_div_le_of_bounded_Iic {p F M β : ℝ} (hp : 0 < p) (hF : 0 ≤ F)
    {y y1 y2 : ℝ → ℝ} (hy : ∀ x ≤ β, HasDerivAt y (y1 x) x)
    (hy1 : ∀ x ≤ β, HasDerivAt y1 (y2 x) x) (hlow : ∀ x ≤ β, -F ≤ y2 x + p * y1 x)
    (hM : ∀ x ≤ β, |y x| ≤ M) : ∀ x ≤ β, -(F / p) ≤ y1 x := by
  intro x₀ hx₀
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = -(y1 x₀ + F / p) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  have hFp : 0 ≤ F / p := div_nonneg hF hp.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM β le_rfl)
  -- `k = e^{px} (y' + F/p)` is nondecreasing
  have hk : ∀ x ≤ β, HasDerivAt (fun x => Real.exp (p * x) * (y1 x + F / p))
      (Real.exp (p * x) * (y2 x + p * y1 x + F)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => Real.exp (p * x)) (Real.exp (p * x) * p) x := by
      simpa using ((hasDerivAt_id x).const_mul p).exp
    convert h1.mul ((hy1 x hx).add_const (F / p)) using 1
    field_simp
    ring
  have hmono : MonotoneOn (fun x => Real.exp (p * x) * (y1 x + F / p)) (Iic β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic β)
      (fun x hx => (hk x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Iic] at hx
      exact (hk x hx.le).differentiableAt.differentiableWithinAt
    · rw [interior_Iic] at hx
      rw [(hk x hx.le).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hlow x hx.le])
  -- hence `y' ≤ −η` to the left of `x₀`
  have hle : ∀ x ≤ x₀, y1 x ≤ -η := by
    intro x hx
    have h1 := hmono (mem_Iic.2 (hx.trans hx₀)) (mem_Iic.2 hx₀) hx
    simp only at h1
    have h2 : Real.exp (p * x) ≤ Real.exp (p * x₀) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hp.le)
    have h3 : y1 x₀ + F / p = -η := by rw [hη]; ring
    rw [h3] at h1
    have h4 : Real.exp (p * x) * (y1 x + F / p) ≤ Real.exp (p * x) * -η :=
      h1.trans (by nlinarith [Real.exp_pos (p * x)])
    have h5 := le_of_mul_le_mul_left h4 (Real.exp_pos _)
    linarith
  have hpt : x₀ - (2 * M + 1) / η ≤ x₀ := by
    have : 0 ≤ (2 * M + 1) / η := by positivity
    linarith
  have key := le_sub_of_le_deriv_Iic (g := fun x => -y x) (g' := fun x => -y1 x) (m := η)
    (fun x hx => (hy x (hx.trans hx₀)).neg) (fun x hx => by linarith [hle x hx])
    (x₀ - (2 * M + 1) / η) hpt
  have e : η * (x₀ - (x₀ - (2 * M + 1) / η)) = 2 * M + 1 := by
    field_simp
    ring
  rw [e] at key
  have h3 := abs_le.1 (hM x₀ hx₀)
  have h4 := abs_le.1 (hM (x₀ - (2 * M + 1) / η) (hpt.trans hx₀))
  linarith [h3.1, h4.2]

/-- **A priori bound for the derivative.** If `y` is bounded on `(−∞, β]` and
`|y'' + p y'| ≤ F` there, with `p > 0`, then `|y'| ≤ F / p` on `(−∞, β]`. -/
theorem abs_le_div_of_bounded_Iic {p F M β : ℝ} (hp : 0 < p) {y y1 y2 : ℝ → ℝ}
    (hy : ∀ x ≤ β, HasDerivAt y (y1 x) x) (hy1 : ∀ x ≤ β, HasDerivAt y1 (y2 x) x)
    (hF : ∀ x ≤ β, |y2 x + p * y1 x| ≤ F) (hM : ∀ x ≤ β, |y x| ≤ M) :
    ∀ x ≤ β, |y1 x| ≤ F / p := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF β le_rfl)
  intro x hx
  have h1 := neg_div_le_of_bounded_Iic hp hF0 hy hy1 (fun x hx => (abs_le.1 (hF x hx)).1) hM x hx
  have h2 := neg_div_le_of_bounded_Iic (y := fun x => -y x) (y1 := fun x => -y1 x)
    (y2 := fun x => -y2 x) hp hF0 (fun x hx => (hy x hx).neg) (fun x hx => (hy1 x hx).neg)
    (fun x hx => by linarith [(abs_le.1 (hF x hx)).2])
    (fun x hx => by rw [abs_neg]; exact hM x hx) x hx
  rw [abs_le]
  constructor <;> linarith

end ReactionDiffusionLib.Competition.Internal.Wave

end
