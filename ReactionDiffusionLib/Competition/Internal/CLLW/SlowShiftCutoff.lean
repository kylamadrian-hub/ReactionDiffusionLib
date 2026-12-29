/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The cut-off and the stretching rate of the slow-tail proposition

Note "`c_LLW < 2`", proof of Proposition 3.9, Step 1 (iii) and Step 2.

* The cut-off `χ(ξ) = smoothTransition(−R₀ − ξ)`: `χ = 1` on `(−∞, −R₀ − 1]`, `χ = 0` on
  `[−R₀, ∞)`, `0 ≤ χ ≤ 1`, `χ' ≤ 0`, and `|χ'|, |χ''| ≤ C_χ` with `C_χ` independent of `R₀`.
* The stretching rate `σ₂`: `0` on `(−∞, −R₀ − 1]`, `e(e^{K₁(ξ + R₀ + 1)} − 1)` on
  `[−R₀ − 1, ξ_c + 1]` (with `e = ε + ρ`), affine from `σ₁` to `−τ` on `[ξ_c + 1, ξ_c + 2]` and
  `−τ` on `[ξ_c + 2, ∞)`. It is continuous, and has an explicit right derivative everywhere.
* The reparametrisation `y₂(ξ) = ξ + ∫_{−R₀−1}^{ξ} σ₂`, with `y₂' = 1 + σ₂`.

## Main definitions

* `ReactionDiffusionLib.Competition.Internal.slowShiftCutoff`
* `ReactionDiffusionLib.Competition.Internal.slowShiftRate`,
  `ReactionDiffusionLib.Competition.Internal.slowShiftRateDeriv`
* `ReactionDiffusionLib.Competition.Internal.slowShiftReparam`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Set Filter Topology Real

/-! ### The cut-off -/

/-- The cut-off `χ(ξ) = smoothTransition(−R₀ − ξ)` of Step 1 (iii). -/
@[expose] noncomputable def slowShiftCutoff (R₀ ξ : ℝ) : ℝ := smoothTransition (-R₀ - ξ)

/-- The derivative of the cut-off, `χ'(ξ) = −smoothTransition'(−R₀ − ξ)`. -/
@[expose] noncomputable def slowShiftCutoffDeriv (R₀ ξ : ℝ) : ℝ := -deriv smoothTransition (-R₀ - ξ)

/-- The second derivative of the cut-off, `χ''(ξ) = smoothTransition''(−R₀ − ξ)`. -/
@[expose] noncomputable def slowShiftCutoffDeriv2 (R₀ ξ : ℝ) : ℝ :=
  deriv (deriv smoothTransition) (-R₀ - ξ)

private theorem contDiff_two_smoothTransition : ContDiff ℝ 2 smoothTransition :=
  smoothTransition.contDiff

private theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition x) x :=
  ((contDiff_two_smoothTransition.differentiable (by norm_num)) x).hasDerivAt

private theorem contDiff_one_deriv_smoothTransition : ContDiff ℝ 1 (deriv smoothTransition) :=
  (show ContDiff ℝ (1 + 1) smoothTransition from contDiff_two_smoothTransition).deriv'

private theorem hasDerivAt_deriv_smoothTransition (x : ℝ) :
    HasDerivAt (deriv smoothTransition) (deriv (deriv smoothTransition) x) x :=
  ((contDiff_one_deriv_smoothTransition.differentiable one_ne_zero) x).hasDerivAt

/-- Outside `[0, 1]` the first two derivatives of `smoothTransition` vanish. -/
private theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    deriv smoothTransition x = 0 ∧ deriv (deriv smoothTransition) x = 0 := by
  have hloc : ∀ z, z < 0 ∨ 1 < z → deriv smoothTransition z = 0 := by
    intro z hz
    rcases hz with hz | hz
    · have he : smoothTransition =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hz] with t ht
        exact smoothTransition.zero_of_nonpos (le_of_lt ht)
      rw [he.deriv_eq]; simp
    · have he : smoothTransition =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hz] with t ht
        exact smoothTransition.one_of_one_le (le_of_lt ht)
      rw [he.deriv_eq]; simp
  refine ⟨hloc x hx, ?_⟩
  have he : deriv smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with t ht using hloc t (Or.inl ht)
    · filter_upwards [Ioi_mem_nhds hx] with t ht using hloc t (Or.inr ht)
  rw [he.deriv_eq]; simp

/-- A common bound for the first two derivatives of `smoothTransition`. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C ∧
      |deriv (deriv smoothTransition) x| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    contDiff_one_deriv_smoothTransition.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (contDiff_one_deriv_smoothTransition.continuous_deriv le_rfl).continuousOn
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have h1 := hC₁ x hx
    have h2 := hC₂ x hx
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      h2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have hx' : x < 0 ∨ 1 < x := by
      simp only [mem_Icc, not_and_or, not_le] at hx; exact hx
    obtain ⟨h1, h2⟩ := deriv_smoothTransition_eq_zero hx'
    rw [h1, h2, abs_zero]
    exact ⟨le_max_left _ _, le_max_left _ _⟩

theorem hasDerivAt_slowShiftCutoff (R₀ x : ℝ) :
    HasDerivAt (slowShiftCutoff R₀) (slowShiftCutoffDeriv R₀ x) x := by
  have h : HasDerivAt (fun t ↦ smoothTransition (-R₀ - t))
      (deriv smoothTransition (-R₀ - x) * (-1)) x :=
    (hasDerivAt_smoothTransition (-R₀ - x)).comp x ((hasDerivAt_id x).const_sub (-R₀))
  unfold slowShiftCutoffDeriv
  exact h.congr_deriv (by ring)

theorem hasDerivAt_slowShiftCutoffDeriv (R₀ x : ℝ) :
    HasDerivAt (slowShiftCutoffDeriv R₀) (slowShiftCutoffDeriv2 R₀ x) x := by
  have h : HasDerivAt (fun t ↦ -deriv smoothTransition (-R₀ - t))
      (-(deriv (deriv smoothTransition) (-R₀ - x) * (-1))) x :=
    ((hasDerivAt_deriv_smoothTransition (-R₀ - x)).comp x
      ((hasDerivAt_id x).const_sub (-R₀))).neg
  unfold slowShiftCutoffDeriv2
  exact h.congr_deriv (by ring)

theorem slowShiftCutoff_eq_one {R₀ ξ : ℝ} (h : ξ ≤ -R₀ - 1) : slowShiftCutoff R₀ ξ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem slowShiftCutoff_eq_zero {R₀ ξ : ℝ} (h : -R₀ ≤ ξ) : slowShiftCutoff R₀ ξ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem slowShiftCutoff_nonneg (R₀ ξ : ℝ) : 0 ≤ slowShiftCutoff R₀ ξ :=
  smoothTransition.nonneg _

theorem slowShiftCutoff_le_one (R₀ ξ : ℝ) : slowShiftCutoff R₀ ξ ≤ 1 :=
  smoothTransition.le_one _

theorem slowShiftCutoff_antitone (R₀ : ℝ) : Antitone (slowShiftCutoff R₀) :=
  fun _ _ h ↦ smoothTransition.monotone (by linarith)

theorem slowShiftCutoffDeriv_nonpos (R₀ ξ : ℝ) : slowShiftCutoffDeriv R₀ ξ ≤ 0 := by
  have := smoothTransition.monotone.deriv_nonneg (x := -R₀ - ξ)
  unfold slowShiftCutoffDeriv; linarith

/-- Where `χ` is locally constant (`ξ < −R₀ − 1` or `ξ > −R₀`), `χ' = χ'' = 0`. -/
theorem slowShiftCutoffDeriv_eq_zero {R₀ ξ : ℝ} (h : ξ < -R₀ - 1 ∨ -R₀ < ξ) :
    slowShiftCutoffDeriv R₀ ξ = 0 ∧ slowShiftCutoffDeriv2 R₀ ξ = 0 := by
  have h' : -R₀ - ξ < 0 ∨ 1 < -R₀ - ξ := by
    rcases h with h | h
    · right; linarith
    · left; linarith
  obtain ⟨h1, h2⟩ := deriv_smoothTransition_eq_zero h'
  exact ⟨by simp [slowShiftCutoffDeriv, h1], by simp [slowShiftCutoffDeriv2, h2]⟩

theorem continuous_slowShiftCutoff (R₀ : ℝ) : Continuous (slowShiftCutoff R₀) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_slowShiftCutoff R₀ x).continuousAt

/-! ### The stretching rate -/

/-- The value `σ₁ = e(e^{K₁(ξ_c + R₀ + 2)} − 1)` of the stretching rate at `ξ_c + 1`. -/
@[expose] noncomputable def slowShiftPeak (R₀ ξc K₁ e : ℝ) : ℝ := e * (exp (K₁ * (ξc + R₀ + 2)) - 1)

/-- The stretching rate `σ₂` of Step 2 (with `e = ε + ρ`). -/
@[expose] noncomputable def slowShiftRate (R₀ ξc K₁ e τ ξ : ℝ) : ℝ :=
  if ξ ≤ -R₀ - 1 then 0
  else if ξ ≤ ξc + 1 then e * (exp (K₁ * (ξ + R₀ + 1)) - 1)
  else if ξ ≤ ξc + 2 then
    slowShiftPeak R₀ ξc K₁ e + (-τ - slowShiftPeak R₀ ξc K₁ e) * (ξ - ξc - 1)
  else -τ

/-- The right derivative of the stretching rate. -/
@[expose] noncomputable def slowShiftRateDeriv (R₀ ξc K₁ e τ ξ : ℝ) : ℝ :=
  if ξ < -R₀ - 1 then 0
  else if ξ < ξc + 1 then K₁ * (e + slowShiftRate R₀ ξc K₁ e τ ξ)
  else if ξ < ξc + 2 then -τ - slowShiftPeak R₀ ξc K₁ e
  else 0

variable {R₀ ξc K₁ e τ : ℝ}

theorem slowShiftRate_of_le {ξ : ℝ} (h : ξ ≤ -R₀ - 1) : slowShiftRate R₀ ξc K₁ e τ ξ = 0 := by
  simp [slowShiftRate, h]

theorem slowShiftRate_of_mem₁ {ξ : ℝ} (h₁ : -R₀ - 1 ≤ ξ)
    (h₂ : ξ ≤ ξc + 1) : slowShiftRate R₀ ξc K₁ e τ ξ = e * (exp (K₁ * (ξ + R₀ + 1)) - 1) := by
  unfold slowShiftRate
  split_ifs with h
  · have : ξ + R₀ + 1 = 0 := by linarith
    simp [this]
  · rfl

theorem slowShiftRate_of_mem₂ (hR : -R₀ - 1 < ξc + 1) {ξ : ℝ} (h₁ : ξc + 1 ≤ ξ)
    (h₂ : ξ ≤ ξc + 2) : slowShiftRate R₀ ξc K₁ e τ ξ =
      slowShiftPeak R₀ ξc K₁ e + (-τ - slowShiftPeak R₀ ξc K₁ e) * (ξ - ξc - 1) := by
  have h0 : ¬ ξ ≤ -R₀ - 1 := by linarith
  unfold slowShiftRate
  simp only [h0, ↓reduceIte]
  split_ifs with h
  · have : ξ = ξc + 1 := le_antisymm h h₁
    subst this
    simp only [slowShiftPeak]; ring_nf
  · rfl

theorem slowShiftRate_of_ge (hR : -R₀ - 1 < ξc + 1) {ξ : ℝ} (h : ξc + 2 ≤ ξ) :
    slowShiftRate R₀ ξc K₁ e τ ξ = -τ := by
  have h0 : ¬ ξ ≤ -R₀ - 1 := by linarith
  have h1 : ¬ ξ ≤ ξc + 1 := by linarith
  unfold slowShiftRate
  simp only [h0, h1, ↓reduceIte]
  split_ifs with h'
  · have : ξ = ξc + 2 := le_antisymm h' h
    subst this; ring
  · rfl

theorem continuous_slowShiftRate (hR : -R₀ - 1 < ξc + 1) :
    Continuous (slowShiftRate R₀ ξc K₁ e τ) := by
  unfold slowShiftRate
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
      intro x hx; rw [hx]; ring
    · intro x hx
      have h1 : ξc + 1 ≤ ξc + 2 := by linarith
      rw [hx]
      simp only [h1, ↓reduceIte, slowShiftPeak]; ring_nf
  · intro x hx
    have h1 : -R₀ - 1 ≤ ξc + 1 := hR.le
    have : -R₀ - 1 + R₀ + 1 = 0 := by ring
    rw [hx]
    simp [h1, this]

/-- Bounds: `−τ ≤ σ₂ ≤ σ₁`, and `σ₂ ≥ 0` on `(−∞, ξ_c + 1]`. -/
theorem slowShiftRate_bounds (hR : -R₀ - 1 < ξc + 1) (he : 0 ≤ e) (hK : 0 ≤ K₁)
    (hτ : 0 ≤ τ) (ξ : ℝ) :
    -τ ≤ slowShiftRate R₀ ξc K₁ e τ ξ ∧ slowShiftRate R₀ ξc K₁ e τ ξ ≤ slowShiftPeak R₀ ξc K₁ e ∧
      (ξ ≤ ξc + 1 → 0 ≤ slowShiftRate R₀ ξc K₁ e τ ξ) := by
  have hpk : 0 ≤ slowShiftPeak R₀ ξc K₁ e := by
    unfold slowShiftPeak
    have : 1 ≤ exp (K₁ * (ξc + R₀ + 2)) := one_le_exp (mul_nonneg hK (by linarith))
    nlinarith
  rcases le_or_gt ξ (-R₀ - 1) with h₁ | h₁
  · rw [slowShiftRate_of_le h₁]; exact ⟨by linarith, hpk, fun _ ↦ le_rfl⟩
  rcases le_or_gt ξ (ξc + 1) with h₂ | h₂
  · rw [slowShiftRate_of_mem₁ h₁.le h₂]
    have h0 : 1 ≤ exp (K₁ * (ξ + R₀ + 1)) := one_le_exp (mul_nonneg hK (by linarith))
    have h3 : exp (K₁ * (ξ + R₀ + 1)) ≤ exp (K₁ * (ξc + R₀ + 2)) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hK)
    refine ⟨by nlinarith, ?_, fun _ ↦ by nlinarith⟩
    unfold slowShiftPeak; nlinarith
  rcases le_or_gt ξ (ξc + 2) with h₃ | h₃
  · rw [slowShiftRate_of_mem₂ hR h₂.le h₃]
    refine ⟨by nlinarith, by nlinarith, fun h ↦ absurd h (not_le.2 h₂)⟩
  · rw [slowShiftRate_of_ge hR h₃.le]
    exact ⟨le_rfl, by linarith, fun h ↦ absurd h (by linarith)⟩

/-- The right derivative of the stretching rate. -/
theorem hasDerivWithinAt_slowShiftRate (hR : -R₀ - 1 < ξc + 1) (x : ℝ) :
    HasDerivWithinAt (slowShiftRate R₀ ξc K₁ e τ) (slowShiftRateDeriv R₀ ξc K₁ e τ x)
      (Ici x) x := by
  rcases lt_or_ge x (-R₀ - 1) with h₁ | h₁
  · have he : slowShiftRate R₀ ξc K₁ e τ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h₁] with t ht using slowShiftRate_of_le (le_of_lt ht)
    have := ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he).hasDerivWithinAt
      (s := Ici x)
    simpa [slowShiftRateDeriv, h₁] using this
  rcases lt_or_ge x (ξc + 1) with h₂ | h₂
  · have hd : HasDerivAt (fun t ↦ e * (exp (K₁ * (t + R₀ + 1)) - 1))
        (e * (exp (K₁ * (x + R₀ + 1)) * K₁)) x := by
      have h0 : HasDerivAt (fun t ↦ K₁ * (t + R₀ + 1)) K₁ x := by
        simpa using (((hasDerivAt_id x).add_const R₀).add_const 1).const_mul K₁
      exact (h0.exp.sub_const 1).const_mul e
    have he : slowShiftRate R₀ ξc K₁ e τ =ᶠ[𝓝[≥] x]
        fun t ↦ e * (exp (K₁ * (t + R₀ + 1)) - 1) := by
      filter_upwards [Ico_mem_nhdsGE h₂] with t ht
      exact slowShiftRate_of_mem₁ (h₁.trans ht.1) ht.2.le
    have := hd.hasDerivWithinAt.congr_of_eventuallyEq he
      (slowShiftRate_of_mem₁ h₁ h₂.le)
    convert this using 1
    simp only [slowShiftRateDeriv, not_lt.2 h₁, h₂, ↓reduceIte,
      slowShiftRate_of_mem₁ h₁ h₂.le]
    ring
  rcases lt_or_ge x (ξc + 2) with h₃ | h₃
  · set p := slowShiftPeak R₀ ξc K₁ e
    have hd : HasDerivAt (fun t ↦ p + (-τ - p) * (t - ξc - 1)) (-τ - p) x := by
      simpa using (((hasDerivAt_id x).sub_const ξc).sub_const 1).const_mul (-τ - p)
        |>.const_add p
    have he : slowShiftRate R₀ ξc K₁ e τ =ᶠ[𝓝[≥] x] fun t ↦ p + (-τ - p) * (t - ξc - 1) := by
      filter_upwards [Ico_mem_nhdsGE h₃] with t ht
      exact slowShiftRate_of_mem₂ hR (h₂.trans ht.1) ht.2.le
    have := hd.hasDerivWithinAt.congr_of_eventuallyEq he (slowShiftRate_of_mem₂ hR h₂ h₃.le)
    convert this using 1
    simp [slowShiftRateDeriv, not_lt.2 h₁, not_lt.2 h₂, h₃, p]
  · have he : slowShiftRate R₀ ξc K₁ e τ =ᶠ[𝓝[≥] x] fun _ ↦ -τ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact slowShiftRate_of_ge hR (h₃.trans ht)
    have := (hasDerivAt_const x (-τ)).hasDerivWithinAt.congr_of_eventuallyEq he
      (slowShiftRate_of_ge hR h₃)
    simpa [slowShiftRateDeriv, not_lt.2 h₁, not_lt.2 h₂, not_lt.2 h₃] using this

/-- The right derivative on `[−R₀ − 1, ξ_c + 1)`: `σ₂' = K₁(e + σ₂)`. -/
theorem slowShiftRateDeriv_of_mem₁ {ξ : ℝ} (h₁ : -R₀ - 1 ≤ ξ) (h₂ : ξ < ξc + 1) :
    slowShiftRateDeriv R₀ ξc K₁ e τ ξ = K₁ * (e + slowShiftRate R₀ ξc K₁ e τ ξ) := by
  simp [slowShiftRateDeriv, not_lt.2 h₁, h₂]

theorem slowShiftRateDeriv_of_lt {ξ : ℝ} (h : ξ < -R₀ - 1) :
    slowShiftRateDeriv R₀ ξc K₁ e τ ξ = 0 := by
  simp [slowShiftRateDeriv, h]

theorem slowShiftRateDeriv_of_mem₂ (hR : -R₀ - 1 < ξc + 1) {ξ : ℝ} (h₁ : ξc + 1 ≤ ξ)
    (h₂ : ξ < ξc + 2) :
    slowShiftRateDeriv R₀ ξc K₁ e τ ξ = -τ - slowShiftPeak R₀ ξc K₁ e := by
  simp [slowShiftRateDeriv, not_lt.2 (hR.le.trans h₁), not_lt.2 h₁, h₂]

theorem slowShiftRateDeriv_of_ge (hR : -R₀ - 1 < ξc + 1) {ξ : ℝ} (h : ξc + 2 ≤ ξ) :
    slowShiftRateDeriv R₀ ξc K₁ e τ ξ = 0 := by
  have h1 : ¬ ξ < -R₀ - 1 := by linarith
  have h2 : ¬ ξ < ξc + 1 := by linarith
  simp [slowShiftRateDeriv, h1, h2, not_lt.2 h]

/-! ### The reparametrisation -/

/-- The reparametrisation `y₂(ξ) = ξ + ∫_{−R₀−1}^{ξ} σ₂`. -/
@[expose] noncomputable def slowShiftReparam (R₀ ξc K₁ e τ ξ : ℝ) : ℝ :=
  ξ + ∫ t in (-R₀ - 1)..ξ, slowShiftRate R₀ ξc K₁ e τ t

theorem hasDerivAt_slowShiftReparam (hR : -R₀ - 1 < ξc + 1) (x : ℝ) :
    HasDerivAt (slowShiftReparam R₀ ξc K₁ e τ) (1 + slowShiftRate R₀ ξc K₁ e τ x) x :=
  (hasDerivAt_id x).add
    ((continuous_slowShiftRate hR).integral_hasStrictDerivAt (-R₀ - 1) x).hasDerivAt

/-- Comparison of two functions through their derivatives on `[a, b]`. -/
private theorem sub_le_sub_of_hasDerivAt {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc a b, f' x ≤ g' x) : f b - f a ≤ g b - g a := by
  have hm : MonotoneOn (fun x ↦ g x - f x) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x _ ↦ ((hg x).sub (hf x)).continuousAt.continuousWithinAt)
      (fun x _ ↦ ((hg x).sub (hf x)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hd : HasDerivAt (fun x ↦ g x - f x) (g' x - f' x) x := (hg x).sub (hf x)
        rw [hd.deriv]; linarith [h x (interior_subset hx)])
  have := hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

theorem slowShiftReparam_of_le {ξ : ℝ} (h : ξ ≤ -R₀ - 1) :
    slowShiftReparam R₀ ξc K₁ e τ ξ = ξ := by
  unfold slowShiftReparam
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ ?_)]
  · simp
  · rw [uIcc_of_ge h] at ht
    exact slowShiftRate_of_le ht.2

/-- With `τ ≤ 1/2`, `y₂` is strictly increasing. -/
theorem strictMono_slowShiftReparam (hR : -R₀ - 1 < ξc + 1) (he : 0 ≤ e) (hK : 0 ≤ K₁)
    (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 1 / 2) : StrictMono (slowShiftReparam R₀ ξc K₁ e τ) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_slowShiftReparam hR x).deriv]
    linarith [(slowShiftRate_bounds hR he hK hτ₀ x).1]

/-- The upper bound `y₂(ξ) ≤ ξ + (ξ + R₀ + 1)σ₁` for `ξ ≥ −R₀ − 1`. -/
theorem slowShiftReparam_le (hR : -R₀ - 1 < ξc + 1) (he : 0 ≤ e) (hK : 0 ≤ K₁)
    (hτ₀ : 0 ≤ τ) {ξ : ℝ} (hξ : -R₀ - 1 ≤ ξ) :
    slowShiftReparam R₀ ξc K₁ e τ ξ ≤ ξ + (ξ + R₀ + 1) * slowShiftPeak R₀ ξc K₁ e := by
  have h := sub_le_sub_of_hasDerivAt (f := slowShiftReparam R₀ ξc K₁ e τ)
    (g := fun t ↦ t * (1 + slowShiftPeak R₀ ξc K₁ e))
    (g' := fun _ ↦ 1 + slowShiftPeak R₀ ξc K₁ e) hξ (hasDerivAt_slowShiftReparam hR)
    (fun x ↦ by simpa using (hasDerivAt_id x).mul_const (1 + slowShiftPeak R₀ ξc K₁ e))
    (fun x _ ↦ by linarith [(slowShiftRate_bounds hR he hK hτ₀ x).2.1])
  rw [slowShiftReparam_of_le le_rfl] at h
  linarith

/-- The lower bound `y₂(ξ) ≥ ξ` for `ξ ≤ ξ_c + 1`. -/
theorem le_slowShiftReparam (hR : -R₀ - 1 < ξc + 1) (he : 0 ≤ e) (hK : 0 ≤ K₁)
    (hτ₀ : 0 ≤ τ) {ξ : ℝ} (hξ : ξ ≤ ξc + 1) : ξ ≤ slowShiftReparam R₀ ξc K₁ e τ ξ := by
  rcases le_or_gt ξ (-R₀ - 1) with h | h
  · rw [slowShiftReparam_of_le h]
  have h := sub_le_sub_of_hasDerivAt (f := fun t ↦ t) (f' := fun _ ↦ 1)
    (g := slowShiftReparam R₀ ξc K₁ e τ) h.le (hasDerivAt_id) (hasDerivAt_slowShiftReparam hR)
    (fun x hx ↦ by linarith [(slowShiftRate_bounds hR he hK hτ₀ x).2.2 (hx.2.trans hξ)])
  rw [slowShiftReparam_of_le le_rfl] at h
  linarith

/-- With `τ ≤ 1/2`, `y₂ → ∞` at `+∞`. -/
theorem tendsto_slowShiftReparam (hR : -R₀ - 1 < ξc + 1) (he : 0 ≤ e) (hK : 0 ≤ K₁)
    (hτ₀ : 0 ≤ τ) (hτ : τ ≤ 1 / 2) :
    Tendsto (slowShiftReparam R₀ ξc K₁ e τ) atTop atTop := by
  have hb : ∀ ξ, 0 ≤ ξ → slowShiftReparam R₀ ξc K₁ e τ 0 + ξ / 2 ≤
      slowShiftReparam R₀ ξc K₁ e τ ξ := fun ξ hξ ↦ by
    have h := sub_le_sub_of_hasDerivAt (f := fun t ↦ t / 2) (f' := fun _ ↦ 1 / 2)
      (g := slowShiftReparam R₀ ξc K₁ e τ) hξ
      (fun x ↦ by simpa using (hasDerivAt_id x).div_const 2) (hasDerivAt_slowShiftReparam hR)
      (fun x _ ↦ by linarith [(slowShiftRate_bounds hR he hK hτ₀ x).1])
    linarith
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono hb) ?_
  exact tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const two_pos)

end ReactionDiffusionLib.Competition.Internal

end
