/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds

/-!
# A minimum principle on `ℝ` for functions with downward kinks

Let `y` be continuous and bounded below on `ℝ`, with a right derivative `y'` everywhere that is
right-continuous, `C²` off a finite set `S`, and with downward kinks on `S` (the left derivative
is `≥ y'`). If `D y'' + c y' − σ y ≤ 0` off `S`, with `D, σ > 0`, then `y ≥ 0`
(`kink_min_principle`).

Applied to `y = Φ̄ − T(H(Φ̄))`, with `T` the Green operator of `D y'' + c y' − σ y`, it gives
`T Φ̄ ≤ Φ̄` for an upper solution `Φ̄` with kinks (used in the monotone iteration).

Proof: add `ε(e^{μξ} + e^{−μξ})` so that the minimum is attained; at a negative minimum the
right derivative vanishes (kinks point down), and just to the right the second derivative is
negative, so the function decreases: a contradiction.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- At a global minimum, a right derivative is `≥ 0`. -/
theorem rightDeriv_nonneg_of_min {f : ℝ → ℝ} {fR a : ℝ} (hf : HasDerivWithinAt f fR (Ici a) a)
    (hmin : ∀ x, f a ≤ f x) : 0 ≤ fR := by
  by_contra hneg
  rw [not_le] at hneg
  have ht := (hasDerivWithinAt_iff_tendsto_slope.1 hf.Ioi_of_Ici)
  have hev : ∀ᶠ x in 𝓝[Ioi a \ {a}] a, slope f a x < 0 := ht.eventually (gt_mem_nhds hneg)
  rw [show Ioi a \ {a} = Ioi a by ext x; simp] at hev
  obtain ⟨x, hx, hxa⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [slope_def_field] at hx
  have : f x - f a < 0 := by
    have hpos : 0 < x - a := sub_pos.2 hxa
    by_contra h
    rw [not_lt] at h
    have := div_nonneg h hpos.le
    linarith
  linarith [hmin x]

/-- At a global minimum, a left derivative is `≤ 0`. -/
theorem leftDeriv_nonpos_of_min {f : ℝ → ℝ} {fL a : ℝ} (hf : HasDerivWithinAt f fL (Iic a) a)
    (hmin : ∀ x, f a ≤ f x) : fL ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have ht := (hasDerivWithinAt_iff_tendsto_slope.1 hf.Iio_of_Iic)
  have hev : ∀ᶠ x in 𝓝[Iio a \ {a}] a, 0 < slope f a x := ht.eventually (lt_mem_nhds hpos)
  rw [show Iio a \ {a} = Iio a by ext x; simp] at hev
  obtain ⟨x, hx, hxa⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [slope_def_field] at hx
  have hneg : x - a < 0 := sub_neg.2 hxa
  have : f x - f a < 0 := by
    by_contra h
    rw [not_lt] at h
    have := div_nonpos_of_nonneg_of_nonpos h hneg.le
    linarith
  linarith [hmin x]

/-- **Minimum principle with downward kinks.** -/
theorem kink_min_principle {y y' y'' : ℝ → ℝ} {S : Set ℝ} {D c σ B : ℝ} (hS : S.Finite)
    (hD : 0 < D) (hσ : 0 < σ) (hcont : Continuous y) (hbdd : ∀ x, -B ≤ y x)
    (hR : ∀ x, HasDerivWithinAt y (y' x) (Ici x) x)
    (hRc : ∀ x, ContinuousWithinAt y' (Ici x) x)
    (hsm : ∀ x ∉ S, HasDerivAt y (y' x) x ∧ HasDerivAt y' (y'' x) x)
    (hkink : ∀ x ∈ S, ∃ yL, HasDerivWithinAt y yL (Iic x) x ∧ y' x ≤ yL)
    (hL : ∀ x ∉ S, D * y'' x + c * y' x - σ * y x ≤ 0) : ∀ x, 0 ≤ y x := by
  intro x₀
  by_contra hneg
  rw [not_le] at hneg
  -- the barrier `φ = e^{μξ} + e^{−μξ}`
  set μ := min 1 (σ / (2 * (D + |c|))) with hμ
  have hDc : 0 < D + |c| := by positivity
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμσ : D * μ ^ 2 + |c| * μ ≤ σ / 2 := by
    have h := min_le_right 1 (σ / (2 * (D + |c|)))
    rw [← hμ] at h
    calc D * μ ^ 2 + |c| * μ ≤ μ * (D + |c|) := by
          nlinarith [mul_le_mul_of_nonneg_left hμ1 (mul_nonneg hD.le hμ0.le)]
      _ ≤ σ / (2 * (D + |c|)) * (D + |c|) := mul_le_mul_of_nonneg_right h hDc.le
      _ = σ / 2 := by field_simp
  set φ : ℝ → ℝ := fun x => Real.exp (μ * x) + Real.exp (-(μ * x)) with hφ
  set φ' : ℝ → ℝ := fun x => μ * Real.exp (μ * x) - μ * Real.exp (-(μ * x)) with hφ'
  have hφd : ∀ x, HasDerivAt φ (φ' x) x := by
    intro x
    have h1 := ((hasDerivAt_id x).const_mul μ).exp
    have h2 := (((hasDerivAt_id x).const_mul μ).neg).exp
    exact (h1.add h2).congr_deriv (by simp [hφ']; ring)
  have hφd' : ∀ x, HasDerivAt φ' (μ ^ 2 * φ x) x := by
    intro x
    have h1 := (((hasDerivAt_id x).const_mul μ).exp).const_mul μ
    have h2 := ((((hasDerivAt_id x).const_mul μ).neg).exp).const_mul μ
    exact (h1.sub h2).congr_deriv (by simp [hφ]; ring)
  have hφpos : ∀ x, 0 < φ x := fun x => by simp only [hφ]; positivity
  have hLφ : ∀ x, D * (μ ^ 2 * φ x) + c * φ' x - σ * φ x ≤ -(σ / 2) * φ x := by
    intro x
    simp only [hφ, hφ']
    have e1 := Real.exp_pos (μ * x)
    have e2 := Real.exp_pos (-(μ * x))
    have hc1 : c * μ ≤ |c| * μ := mul_le_mul_of_nonneg_right (le_abs_self c) hμ0.le
    have hc2 : -(c * μ) ≤ |c| * μ := by
      have := neg_abs_le c
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show D * μ ^ 2 + c * μ ≤ σ / 2 by linarith) e1.le,
      mul_le_mul_of_nonneg_right (show D * μ ^ 2 - c * μ ≤ σ / 2 by linarith) e2.le]
  have hφabs : ∀ x, μ * |x| ≤ φ x := by
    intro x
    have h1 := Real.add_one_le_exp (μ * |x|)
    simp only [hφ]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h1
      have := Real.exp_pos (-(μ * x))
      rw [abs_of_nonneg hx]
      linarith
    · rw [abs_of_nonpos hx, show μ * -x = -(μ * x) by ring] at h1
      have := Real.exp_pos (μ * x)
      rw [abs_of_nonpos hx]
      linarith
  -- `z = y + εφ`
  set ε := -y x₀ / (2 * φ x₀) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith [hφpos x₀])
  set z : ℝ → ℝ := fun x => y x + ε * φ x with hz
  set z' : ℝ → ℝ := fun x => y' x + ε * φ' x with hz'
  have hzx₀ : z x₀ = y x₀ / 2 := by
    simp only [hz, hε]
    field_simp [(hφpos x₀).ne']
    ring
  have hzc : Continuous z := hcont.add (continuous_const.mul
    (continuous_iff_continuousAt.2 fun x => (hφd x).continuousAt))
  -- coercivity: `z > 0` outside `[−R, R]`
  set R := max |x₀| ((B + 1) / (ε * μ)) with hRdef
  have hout : ∀ x, R < |x| → 0 < z x := by
    intro x hx
    have h1 : (B + 1) / (ε * μ) < |x| := lt_of_le_of_lt (le_max_right _ _) hx
    have h2 : B + 1 < ε * μ * |x| := by
      rwa [div_lt_iff₀ (by positivity), mul_comm] at h1
    have h3 := hφabs x
    have h4 : ε * (μ * |x|) ≤ ε * φ x := mul_le_mul_of_nonneg_left h3 hε0.le
    simp only [hz]
    nlinarith [hbdd x]
  -- the minimum of `z`
  obtain ⟨xs, hxs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show -R ≤ R by
      have h1 : |x₀| ≤ R := le_max_left _ _
      linarith [abs_nonneg x₀])) hzc.continuousOn
  have hx₀R : x₀ ∈ Icc (-R) R := by
    have : |x₀| ≤ R := le_max_left _ _
    exact ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
  have hzs : z xs ≤ y x₀ / 2 := hzx₀ ▸ hmin hx₀R
  have hglob : ∀ x, z xs ≤ z x := by
    intro x
    by_cases hx : |x| ≤ R
    · exact hmin ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    · have := hout x (not_le.1 hx)
      linarith
  have hzneg : z xs < 0 := by linarith
  -- the right derivative of `z` at `xs` vanishes
  have hzR : ∀ x, HasDerivWithinAt z (z' x) (Ici x) x := fun x =>
    (hR x).add ((hφd x).hasDerivWithinAt.const_mul ε)
  have hR0 : 0 ≤ z' xs := rightDeriv_nonneg_of_min (hzR xs) hglob
  have hR1 : z' xs ≤ 0 := by
    by_cases hS' : xs ∈ S
    · obtain ⟨yL, hyL, hle⟩ := hkink xs hS'
      have hzL : HasDerivWithinAt z (yL + ε * φ' xs) (Iic xs) xs :=
        hyL.add ((hφd xs).hasDerivWithinAt.const_mul ε)
      have := leftDeriv_nonpos_of_min hzL hglob
      simp only [hz']
      linarith
    · have hzd : HasDerivAt z (z' xs) xs := ((hsm xs hS').1).add ((hφd xs).const_mul ε)
      exact leftDeriv_nonpos_of_min hzd.hasDerivWithinAt hglob
  have hz'0 : z' xs = 0 := le_antisymm hR1 hR0
  -- a right neighbourhood free of kinks, where `z < z(xs)/2` and `|z'|` is small
  set η := σ * (-z xs) / (4 * (|c| + 1)) with hη
  have hη0 : 0 < η := by
    have : 0 < -z xs := by linarith
    rw [hη]; positivity
  have hev1 : ∀ᶠ x in 𝓝[>] xs, x ∉ S := by
    have hcl : IsClosed (S \ {xs}) := (hS.sdiff).isClosed
    have : (S \ {xs})ᶜ ∈ 𝓝 xs := hcl.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with x hx hxs'
    intro hxS
    exact hx ⟨hxS, (ne_of_gt (mem_Ioi.1 hxs'))⟩
  have hev2 : ∀ᶠ x in 𝓝[>] xs, z x < z xs / 2 :=
    nhdsWithin_le_nhds ((hzc.tendsto xs).eventually (gt_mem_nhds (by linarith)))
  have hz'c : ContinuousWithinAt z' (Ici xs) xs :=
    (hRc xs).add (continuousWithinAt_const.mul (hφd' xs).continuousAt.continuousWithinAt)
  have hev3 : ∀ᶠ x in 𝓝[>] xs, |z' x| < η := by
    have ht : Tendsto z' (𝓝[≥] xs) (𝓝 0) := by
      have := hz'c.tendsto
      rwa [hz'0] at this
    have := (ht.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually
      (Metric.ball_mem_nhds (0 : ℝ) hη0)
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hev1.and hev2).and hev3)
  -- on `(xs, u)`: `z'' < 0`
  set z'' : ℝ → ℝ := fun x => y'' x + ε * (μ ^ 2 * φ x) with hz''
  have hzd : ∀ x ∈ Ioo xs u, HasDerivAt z (z' x) x := fun x hx =>
    ((hsm x (hsub hx).1.1).1).add ((hφd x).const_mul ε)
  have hzd' : ∀ x ∈ Ioo xs u, HasDerivAt z' (z'' x) x := fun x hx =>
    ((hsm x (hsub hx).1.1).2).add ((hφd' x).const_mul ε)
  have hz''neg : ∀ x ∈ Ioo xs u, z'' x < 0 := by
    intro x hx
    obtain ⟨⟨hxS, hzx⟩, hz'x⟩ := hsub hx
    have hLx := hL x hxS
    have hLφx := hLφ x
    have hφx := hφpos x
    have hcz : c * z' x ≥ -(|c| * η) := by
      have := abs_le.1 (le_of_lt hz'x)
      have h1 := neg_abs_le c
      have h2 : |c * z' x| ≤ |c| * η := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt hz'x) (abs_nonneg c)
      linarith [neg_abs_le (c * z' x)]
    have hcη : |c| * η ≤ σ * (-z xs) / 4 := by
      rw [hη]
      have : |c| / (|c| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc |c| * (σ * -z xs / (4 * (|c| + 1))) = σ * -z xs / 4 * (|c| / (|c| + 1)) := by
            field_simp
        _ ≤ σ * -z xs / 4 * 1 := mul_le_mul_of_nonneg_left this (by
            have : 0 < -z xs := by linarith
            positivity)
        _ = σ * -z xs / 4 := by ring
    -- `D z'' + c z' − σ z = (D y'' + c y' − σ y) + ε (D μ² φ + c φ' − σ φ) < 0`
    have hsum : D * z'' x + c * z' x - σ * z x ≤ ε * (-(σ / 2) * φ x) := by
      simp only [hz'', hz', hz]
      nlinarith [mul_le_mul_of_nonneg_left hLφx hε0.le]
    have hneg2 : ε * (-(σ / 2) * φ x) < 0 := by
      have : 0 < ε * (σ / 2 * φ x) := by positivity
      linarith
    have : D * z'' x < 0 := by nlinarith
    by_contra h
    rw [not_lt] at h
    nlinarith
  -- `z' < 0` on `(xs, u)`
  have hz'neg : ∀ x ∈ Ioo xs u, z' x < 0 := by
    intro x hx
    obtain ⟨w, hw, hws⟩ := exists_hasDerivAt_eq_slope z' z'' hx.1
      (by
        intro t ht
        rcases ht.1.lt_or_eq with h | h
        · exact (hzd' t ⟨h, lt_of_le_of_lt ht.2 hx.2⟩).continuousAt.continuousWithinAt
        · rw [← h]
          exact hz'c.mono (Icc_subset_Ici_self))
      (fun t ht => hzd' t ⟨ht.1, ht.2.trans hx.2⟩)
    have := hz''neg w ⟨hw.1, hw.2.trans hx.2⟩
    rw [hws, hz'0, sub_zero] at this
    have hpos : 0 < x - xs := sub_pos.2 hx.1
    by_contra h
    rw [not_lt] at h
    have := div_nonneg h hpos.le
    linarith
  -- so `z` decreases right of `xs`: contradiction with the minimum
  have hu' : xs < u := hu
  set b := (xs + u) / 2 with hb
  have hxb : xs < b := by rw [hb]; linarith
  have hbu : b < u := by rw [hb]; linarith
  obtain ⟨w, hw, hws⟩ := exists_hasDerivAt_eq_slope z z' hxb hzc.continuousOn
    (fun t ht => hzd t ⟨ht.1, ht.2.trans hbu⟩)
  have := hz'neg w ⟨hw.1, hw.2.trans hbu⟩
  rw [hws] at this
  have hpos : 0 < b - xs := sub_pos.2 hxb
  have : z b - z xs < 0 := by
    by_contra h
    rw [not_lt] at h
    have := div_nonneg h hpos.le
    linarith
  linarith [hglob b]

end ReactionDiffusionLib.ODE

end
