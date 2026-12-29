/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# A maximum principle on a half-line, with concave kinks

For `L φ = d φ'' + c φ' − K φ` with `d, K > 0`: a function `φ` on `(−∞, β]` which is continuous,
bounded below, satisfies `L φ ≤ 0` and `φ β ≥ 0`, is nonnegative. The differential inequality is
understood in a sense which allows concave kinks (points where the right derivative is smaller
than the left derivative), as they occur for upper functions of the form `min {φ₁, φ₂}`.

## Main definitions

* `ReactionDiffusionLib.Competition.Internal.Wave.IsKinkSuperAt`: the inequality
  `d φ'' + c φ' + g ≤ 0` at a point, in the sense allowing concave kinks.

## Main statements

* `ReactionDiffusionLib.Competition.Internal.Wave.nonneg_of_isKinkSuperAt`: the maximum principle.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- The inequality `d φ'' + c φ' + g ≤ 0` at the point `x`, in a sense allowing concave kinks:
either `φ` is differentiable near `x` with derivative `φ1`, the function `φ1` has the right
derivative `φ2` at `x`, and `d φ2 + c φ1 x + g ≤ 0`; or `φ` has a left derivative `l` and a right
derivative `r` at `x` with `r < l`. -/
@[expose] def IsKinkSuperAt (d c : ℝ) (φ : ℝ → ℝ) (g x : ℝ) : Prop :=
  (∃ (φ1 : ℝ → ℝ) (φ2 : ℝ), (∀ᶠ y in 𝓝 x, HasDerivAt φ (φ1 y) y) ∧
      HasDerivWithinAt φ1 φ2 (Ici x) x ∧ d * φ2 + c * φ1 x + g ≤ 0) ∨
    ∃ l r : ℝ, HasDerivWithinAt φ l (Iic x) x ∧ HasDerivWithinAt φ r (Ici x) x ∧ r < l

/-- A point where `φ` is twice differentiable and `d φ'' + c φ' + g ≤ 0`. -/
theorem isKinkSuperAt_of_hasDerivAt {d c g x : ℝ} {φ φ1 : ℝ → ℝ} {φ2 : ℝ}
    (h1 : ∀ᶠ y in 𝓝 x, HasDerivAt φ (φ1 y) y) (h2 : HasDerivAt φ1 φ2 x)
    (h : d * φ2 + c * φ1 x + g ≤ 0) : IsKinkSuperAt d c φ g x :=
  Or.inl ⟨φ1, φ2, h1, h2.hasDerivWithinAt, h⟩

/-- The inequality is preserved when the zeroth-order term decreases. -/
theorem IsKinkSuperAt.mono {d c g g' x : ℝ} {φ : ℝ → ℝ} (h : IsKinkSuperAt d c φ g x)
    (hg : g' ≤ g) : IsKinkSuperAt d c φ g' x := by
  rcases h with ⟨φ1, φ2, h1, h2, h3⟩ | h
  · exact Or.inl ⟨φ1, φ2, h1, h2, by linarith⟩
  · exact Or.inr h

/-- Subtracting a twice differentiable function `y` with `d y'' + c y' + f = 0`. -/
theorem IsKinkSuperAt.sub_solution {d c g f x : ℝ} {φ y y1 : ℝ → ℝ} {y2 : ℝ}
    (h : IsKinkSuperAt d c φ g x) (hy1 : ∀ᶠ z in 𝓝 x, HasDerivAt y (y1 z) z)
    (hy2 : HasDerivAt y1 y2 x) (hy : d * y2 + c * y1 x + f = 0) :
    IsKinkSuperAt d c (fun z => φ z - y z) (g - f) x := by
  rcases h with ⟨φ1, φ2, h1, h2, h3⟩ | ⟨l, r, hl, hr, hlr⟩
  · refine Or.inl ⟨fun z => φ1 z - y1 z, φ2 - y2, ?_, h2.sub hy2.hasDerivWithinAt, ?_⟩
    · filter_upwards [h1, hy1] with z hz hz' using hz.sub hz'
    · linarith
  · have hyx : HasDerivAt y (y1 x) x := hy1.self_of_nhds
    exact Or.inr ⟨l - y1 x, r - y1 x, hl.sub hyx.hasDerivWithinAt, hr.sub hyx.hasDerivWithinAt,
      by linarith⟩

/-- Adding a twice differentiable function `y`, with `d y'' + c y' = f`. -/
theorem IsKinkSuperAt.add_smooth {d c g f x : ℝ} {φ y y1 : ℝ → ℝ} {y2 : ℝ}
    (h : IsKinkSuperAt d c φ g x) (hy1 : ∀ᶠ z in 𝓝 x, HasDerivAt y (y1 z) z)
    (hy2 : HasDerivAt y1 y2 x) (hy : d * y2 + c * y1 x = f) :
    IsKinkSuperAt d c (fun z => φ z + y z) (g - f) x := by
  rcases h with ⟨φ1, φ2, h1, h2, h3⟩ | ⟨l, r, hl, hr, hlr⟩
  · refine Or.inl ⟨fun z => φ1 z + y1 z, φ2 + y2, ?_, h2.add hy2.hasDerivWithinAt, ?_⟩
    · filter_upwards [h1, hy1] with z hz hz' using hz.add hz'
    · linarith
  · have hyx : HasDerivAt y (y1 x) x := hy1.self_of_nhds
    exact Or.inr ⟨l + y1 x, r + y1 x, hl.add hyx.hasDerivWithinAt, hr.add hyx.hasDerivWithinAt,
      by linarith⟩

/-- **Second-derivative test, from the right.** At a local minimum of `ψ`, if `ψ` is
differentiable near the point with derivative `ψ1`, then a right derivative of `ψ1` at the point
is nonnegative. -/
theorem nonneg_of_isLocalMin_of_hasDerivWithinAt_Ici {ψ ψ1 : ℝ → ℝ} {ψ2 x : ℝ}
    (hmin : IsLocalMin ψ x) (h1 : ∀ᶠ y in 𝓝 x, HasDerivAt ψ (ψ1 y) y)
    (h2 : HasDerivWithinAt ψ1 ψ2 (Ici x) x) : 0 ≤ ψ2 := by
  by_contra hneg
  push Not at hneg
  have hx0 : ψ1 x = 0 := hmin.hasDerivAt_eq_zero h1.self_of_nhds
  -- the slope of `ψ1` is negative just to the right of `x`
  have hslope : ∀ᶠ y in 𝓝[>] x, slope ψ1 x y < 0 :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (h2.mono Ioi_subset_Ici_self)
      |>.eventually (eventually_lt_nhds hneg)
  have hev : ∀ᶠ y in 𝓝[>] x, ψ1 y < 0 ∧ HasDerivAt ψ (ψ1 y) y ∧ ψ x ≤ ψ y := by
    filter_upwards [hslope, h1.filter_mono nhdsWithin_le_nhds,
      hmin.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy1 hy2 hy3
    refine ⟨?_, hy1, hy2⟩
    have hpos : 0 < y - x := sub_pos.2 hy3
    rw [slope_def_field, hx0, sub_zero] at hy
    by_contra hcon
    push Not at hcon
    exact absurd hy (not_lt.2 (div_nonneg hcon hpos.le))
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hb' : x < b := hb
  set m := (x + b) / 2 with hm
  have hxm : x < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hanti : StrictAntiOn ψ (Icc x m) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun z hz => ?_) fun z hz => ?_
    · rcases hz.1.eq_or_lt with rfl | hlt
      · exact h1.self_of_nhds.continuousAt.continuousWithinAt
      · exact (hsub ⟨hlt, hz.2.trans_lt hmb⟩).2.1.continuousAt.continuousWithinAt
    · rw [interior_Icc] at hz
      have := hsub ⟨hz.1, hz.2.trans hmb⟩
      rw [this.2.1.deriv]
      exact this.1
  have h1' := hanti (left_mem_Icc.2 hxm.le) (right_mem_Icc.2 hxm.le) hxm
  exact absurd (hsub ⟨hxm, hmb⟩).2.2 (not_le.2 h1')

/-- **Maximum principle on a half-line with concave kinks.** Let `d, K > 0`. If `φ` is continuous
and bounded below on `(−∞, β]`, satisfies `d φ'' + c φ' − K φ ≤ 0` on `(−∞, β)` in the sense of
`IsKinkSuperAt`, and `φ β ≥ 0`, then `φ ≥ 0` on `(−∞, β]`. -/
theorem nonneg_of_isKinkSuperAt {d c K β : ℝ} (hd : 0 < d) (hK : 0 < K) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Iic β)) (hbdd : ∃ m : ℝ, ∀ x ≤ β, m ≤ φ x)
    (hsuper : ∀ x < β, IsKinkSuperAt d c φ (-(K * φ x)) x) (hβ : 0 ≤ φ β) :
    ∀ x ≤ β, 0 ≤ φ x := by
  intro x₀ hx₀
  by_contra hneg
  push Not at hneg
  obtain ⟨m, hm⟩ := hbdd
  -- an exponent `γ > 0` with `d γ² − c γ − K < 0`
  obtain ⟨γ, hγ0, hq⟩ : ∃ γ : ℝ, 0 < γ ∧ d * γ ^ 2 - c * γ - K < 0 := by
    have hden : 0 < d + |c| + K := by positivity
    have hγ0 : 0 < K / (d + |c| + K) := div_pos hK hden
    have hγ1 : K / (d + |c| + K) < 1 := (div_lt_one hden).2 (by linarith [abs_nonneg c])
    have hmul : K / (d + |c| + K) * (d + |c| + K) = K := div_mul_cancel₀ _ hden.ne'
    refine ⟨K / (d + |c| + K), hγ0, ?_⟩
    generalize K / (d + |c| + K) = γ at *
    have h0 : γ ^ 2 ≤ γ := by nlinarith
    have h1 : d * γ ^ 2 ≤ d * γ := mul_le_mul_of_nonneg_left h0 hd.le
    have h2 : -c * γ ≤ |c| * γ := mul_le_mul_of_nonneg_right (neg_le_abs c) hγ0.le
    nlinarith [mul_pos hγ0 hK]
  -- the perturbation `ψ = φ + θ e^{−γ x}`
  set θ : ℝ := -φ x₀ * Real.exp (γ * x₀) / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; have := Real.exp_pos (γ * x₀); nlinarith
  set E : ℝ → ℝ := fun x => θ * Real.exp (-(γ * x)) with hE
  have hE0 : ∀ x, 0 < E x := fun x => mul_pos hθ0 (Real.exp_pos _)
  have hEd : ∀ x, HasDerivAt E (-(γ * E x)) x := by
    intro x
    have : HasDerivAt (fun x => θ * Real.exp (-(γ * x)))
        (θ * (Real.exp (-(γ * x)) * -(γ * 1))) x :=
      (((hasDerivAt_id' x).const_mul γ).neg.exp).const_mul θ
    convert this using 1
    simp only [hE]; ring
  have hEd2 : ∀ x, HasDerivAt (fun z => -(γ * E z)) (γ ^ 2 * E x) x := by
    intro x
    convert ((hEd x).const_mul γ).neg using 1
    ring
  set ψ : ℝ → ℝ := fun x => φ x + E x with hψ
  have hψx₀ : ψ x₀ < 0 := by
    have : E x₀ = -φ x₀ / 2 := by
      simp only [hE, hθ]
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
      simp
    simp only [hψ, this]; linarith
  have hψβ : 0 < ψ β := by simp only [hψ]; linarith [hE0 β]
  have hx₀β : x₀ < β := by
    rcases hx₀.eq_or_lt with rfl | h
    · exact absurd hβ (not_le.2 hneg)
    · exact h
  -- far to the left `ψ` is positive
  set x₁ : ℝ := min (x₀ - 1) (-(Real.log ((|m| + 1) / θ) / γ)) with hx₁
  have hpos_left : ∀ x ≤ x₁, x ≤ β → 0 < ψ x := by
    intro x hx hxβ
    have hx' : x ≤ -(Real.log ((|m| + 1) / θ) / γ) := hx.trans (min_le_right _ _)
    have h1 : Real.log ((|m| + 1) / θ) ≤ -(γ * x) := by
      have := mul_le_mul_of_nonneg_left hx' hγ0.le
      rw [mul_neg, mul_div_cancel₀ _ hγ0.ne'] at this
      linarith
    have h2 : (|m| + 1) / θ ≤ Real.exp (-(γ * x)) := by
      have hpos : 0 < (|m| + 1) / θ := div_pos (by positivity) hθ0
      calc (|m| + 1) / θ = Real.exp (Real.log ((|m| + 1) / θ)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (-(γ * x)) := Real.exp_le_exp.2 h1
    have h3 : |m| + 1 ≤ E x := by
      rw [div_le_iff₀ hθ0] at h2
      simp only [hE]; linarith
    have := hm x hxβ
    simp only [hψ]
    linarith [neg_abs_le m]
  have hx₁x₀ : x₁ < x₀ := (min_le_left _ _).trans_lt (by linarith)
  -- minimum of `ψ` on `[x₁, β]`
  have hψcont : ContinuousOn ψ (Icc x₁ β) := by
    refine ContinuousOn.add (hcont.mono fun x hx => hx.2) ?_
    exact fun x _ => (hEd x).continuousAt.continuousWithinAt
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨x₀, hx₁x₀.le, hx₀⟩ hψcont
  have hψxm : ψ xm < 0 := (hmin ⟨hx₁x₀.le, hx₀⟩).trans_lt hψx₀
  have hxm1 : x₁ < xm := by
    rcases hxm.1.eq_or_lt with h | h
    · exact absurd (hpos_left xm h.symm.le hxm.2) (not_lt.2 hψxm.le)
    · exact h
  have hxm2 : xm < β := by
    rcases hxm.2.eq_or_lt with h | h
    · rw [h] at hψxm; exact absurd hψβ (not_lt.2 hψxm.le)
    · exact h
  have hloc : IsLocalMin ψ xm := hmin.isLocalMin (Icc_mem_nhds hxm1 hxm2)
  have hsup : IsKinkSuperAt d c ψ (-(K * φ xm) - (d * (γ ^ 2 * E xm) + c * (-(γ * E xm)))) xm :=
    (hsuper xm hxm2).add_smooth (Eventually.of_forall hEd) (hEd2 xm) rfl
  rcases hsup with ⟨ψ1, ψ2, h1, h2, h3⟩ | ⟨l, r, hl, hr, hlr⟩
  · have hψ1 : ψ1 xm = 0 := hloc.hasDerivAt_eq_zero h1.self_of_nhds
    have hψ2 : 0 ≤ ψ2 := nonneg_of_isLocalMin_of_hasDerivWithinAt_Ici hloc h1 h2
    rw [hψ1] at h3
    have hEx := hE0 xm
    have h4 : 0 < -(K * ψ xm) := by nlinarith
    have h5 : -(K * φ xm) = -(K * ψ xm) + K * E xm := by simp only [hψ]; ring
    have h6 : (d * γ ^ 2 - c * γ - K) * E xm < 0 := mul_neg_of_neg_of_pos hq hEx
    nlinarith [mul_nonneg hd.le hψ2]
  · have hl' : l ≤ 0 := (hloc.isLocalMinOn _).hasDerivWithinAt_Iic_nonpos hl
    have hr' : 0 ≤ r := (hloc.isLocalMinOn _).hasDerivWithinAt_Ici_nonneg hr
    linarith

end ReactionDiffusionLib.Competition.Internal.Wave

end
