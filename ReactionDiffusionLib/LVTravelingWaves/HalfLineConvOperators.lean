/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Two convolution operators on a half-line

For a continuous `h` we use

* `halfLineConv m ξ₀ h ξ = ∫_{ξ₀}^{ξ} e^{−m(ξ−s)} h(s) ds`, the solution of `y' + m y = h`,
  `y(ξ₀) = 0`;
* `tailConv ρ h ξ = ∫_{ξ}^{∞} e^{ρ(ξ−s)} h(s) ds`, the bounded solution of `y' − ρ y = −h`.

This file proves their derivatives, linearity, and the comparison `|I h| ≤ I B`, `|T h| ≤ T B`
when `|h| ≤ B`. They are the building blocks of the corrector construction for Lotka–Volterra
waves (`CorrectorWithoutSpeedDeriv`).
-/

public section

namespace ReactionDiffusionLib.LV

open Set MeasureTheory intervalIntegral Real

/-- `halfLineConv m ξ₀ h ξ = ∫_{ξ₀}^{ξ} e^{−m(ξ−s)} h(s) ds`. -/
@[expose] noncomputable def halfLineConv (m ξ₀ : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in ξ₀..ξ, exp (-(m * (ξ - s))) * h s

/-- `tailConv ρ h ξ = ∫_{ξ}^{∞} e^{ρ(ξ−s)} h(s) ds`. -/
@[expose] noncomputable def tailConv (ρ : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in Ioi ξ, exp (ρ * (ξ - s)) * h s

private theorem Iop_eq (m ξ₀ : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    halfLineConv m ξ₀ h ξ = exp (-(m * ξ)) * ∫ s in ξ₀..ξ, exp (m * s) * h s := by
  unfold halfLineConv
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [← mul_assoc, ← exp_add]
  ring_nf

/-- `I' = −m I + h`. -/
theorem hasDerivAt_halfLineConv {m ξ₀ : ℝ} {h : ℝ → ℝ} (hh : Continuous h) (ξ : ℝ) :
    HasDerivAt (halfLineConv m ξ₀ h) (-m * halfLineConv m ξ₀ h ξ + h ξ) ξ := by
  have hf : halfLineConv m ξ₀ h = fun x => exp (-(m * x)) * ∫ s in ξ₀..x, exp (m * s) * h s :=
    funext (Iop_eq m ξ₀ h)
  rw [hf]
  have hc : Continuous fun s => exp (m * s) * h s := by fun_prop
  have h1 : HasDerivAt (fun x => exp (-(m * x))) (exp (-(m * ξ)) * -m) ξ := by
    have := ((hasDerivAt_id' ξ).const_mul m).neg.exp
    simpa using this
  have h2 := (hc.integral_hasStrictDerivAt ξ₀ ξ).hasDerivAt
  have e : exp (-(m * ξ)) * exp (m * ξ) = 1 := by rw [← exp_add]; simp
  convert h1.mul h2 using 1
  beta_reduce
  linear_combination (-(h ξ)) * e

/-- Continuous on `ℝ`. -/
theorem continuous_halfLineConv {m ξ₀ : ℝ} {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (halfLineConv m ξ₀ h) :=
  continuous_iff_continuousAt.2 fun ξ => (hasDerivAt_halfLineConv hh ξ).continuousAt

/-- A continuous function integrable on one right half-line is integrable on every one. -/
private theorem integrableOn_Ioi_of {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (hi : IntegrableOn g (Ioi a)) (x : ℝ) : IntegrableOn g (Ioi x) := by
  rcases le_total a x with hax | hxa
  · exact hi.mono_set (Ioi_subset_Ioi hax)
  · have hsub : Ioi x ⊆ Ioc x a ∪ Ioi a := by
      intro s hs
      rcases le_or_gt s a with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr h
    refine (IntegrableOn.union ?_ hi).mono_set hsub
    exact (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- The integrand of `tailConv` and `e^{−ρ s} h(s)` are integrable on the same half-lines. -/
theorem integrableOn_tail_iff {ρ ξ x : ℝ} {h : ℝ → ℝ} :
    IntegrableOn (fun s => exp (ρ * (ξ - s)) * h s) (Ioi x) ↔
      IntegrableOn (fun s => exp (-(ρ * s)) * h s) (Ioi x) := by
  have he : ∀ s, exp (ρ * (ξ - s)) * h s = exp (ρ * ξ) * (exp (-(ρ * s)) * h s) := by
    intro s; rw [← mul_assoc, ← exp_add]; ring_nf
  simp_rw [he]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.2 (exp_pos _).ne') _

private theorem Top_eq {ρ a : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hi : IntegrableOn (fun s => exp (-(ρ * s)) * h s) (Ioi a)) (ξ : ℝ) :
    tailConv ρ h ξ = exp (ρ * ξ) *
      ((∫ s in Ioi a, exp (-(ρ * s)) * h s) - ∫ s in a..ξ, exp (-(ρ * s)) * h s) := by
  have hc : Continuous fun s => exp (-(ρ * s)) * h s := by fun_prop
  rw [← integral_Ioi_sub_Ioi' hi (integrableOn_Ioi_of hc hi ξ), sub_sub_cancel]
  unfold tailConv
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext s
  rw [← mul_assoc, ← exp_add]
  ring_nf

/-- `T' = ρ T − h`. -/
theorem hasDerivAt_tailConv {ρ a : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hi : IntegrableOn (fun s => exp (-(ρ * s)) * h s) (Ioi a)) (ξ : ℝ) :
    HasDerivAt (tailConv ρ h) (ρ * tailConv ρ h ξ - h ξ) ξ := by
  have hc : Continuous fun s => exp (-(ρ * s)) * h s := by fun_prop
  set J := ∫ s in Ioi a, exp (-(ρ * s)) * h s
  have hf : tailConv ρ h = fun x => exp (ρ * x) * (J - ∫ s in a..x, exp (-(ρ * s)) * h s) :=
    funext (Top_eq hh hi)
  rw [hf]
  have h1 : HasDerivAt (fun x => exp (ρ * x)) (exp (ρ * ξ) * ρ) ξ := by
    have := ((hasDerivAt_id' ξ).const_mul ρ).exp
    simpa using this
  have h2 := ((hc.integral_hasStrictDerivAt a ξ).hasDerivAt).const_sub J
  have e : exp (ρ * ξ) * exp (-(ρ * ξ)) = 1 := by rw [← exp_add]; simp
  convert h1.mul h2 using 1
  beta_reduce
  linear_combination (h ξ) * e

/-- Continuous on `ℝ`. -/
theorem continuous_tailConv {ρ a : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hi : IntegrableOn (fun s => exp (-(ρ * s)) * h s) (Ioi a)) : Continuous (tailConv ρ h) :=
  continuous_iff_continuousAt.2 fun ξ => (hasDerivAt_tailConv hh hi ξ).continuousAt

/-! ### Linearity -/

theorem halfLineConv_add {m ξ₀ : ℝ} {h₁ h₂ : ℝ → ℝ} (h1 : Continuous h₁)
    (h2 : Continuous h₂) (ξ : ℝ) :
    halfLineConv m ξ₀
    (fun s => h₁ s + h₂ s) ξ = halfLineConv m ξ₀ h₁ ξ + halfLineConv m ξ₀ h₂ ξ := by
  unfold halfLineConv
  rw [← integral_add ((by fun_prop : Continuous fun s => exp (-(m * (ξ - s))) * h₁ s)
    |>.intervalIntegrable _ _) ((by fun_prop : Continuous fun s => exp (-(m * (ξ - s))) * h₂ s)
    |>.intervalIntegrable _ _)]
  congr 1; funext s; ring

theorem halfLineConv_sub {m ξ₀ : ℝ} {h₁ h₂ : ℝ → ℝ} (h1 : Continuous h₁)
    (h2 : Continuous h₂) (ξ : ℝ) :
    halfLineConv m ξ₀
    (fun s => h₁ s - h₂ s) ξ = halfLineConv m ξ₀ h₁ ξ - halfLineConv m ξ₀ h₂ ξ := by
  unfold halfLineConv
  rw [← integral_sub ((by fun_prop : Continuous fun s => exp (-(m * (ξ - s))) * h₁ s)
    |>.intervalIntegrable _ _) ((by fun_prop : Continuous fun s => exp (-(m * (ξ - s))) * h₂ s)
    |>.intervalIntegrable _ _)]
  congr 1; funext s; ring

theorem halfLineConv_const_mul {m ξ₀ : ℝ} (c : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    halfLineConv m ξ₀ (fun s => c * h s) ξ = c * halfLineConv m ξ₀ h ξ := by
  unfold halfLineConv
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext s; ring

theorem tailConv_add {ρ ξ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (h1 : IntegrableOn (fun s => exp (ρ * (ξ - s)) * h₁ s) (Ioi ξ))
    (h2 : IntegrableOn (fun s => exp (ρ * (ξ - s)) * h₂ s) (Ioi ξ)) :
    tailConv ρ (fun s => h₁ s + h₂ s) ξ = tailConv ρ h₁ ξ + tailConv ρ h₂ ξ := by
  unfold tailConv
  rw [← integral_add h1 h2]
  congr 1; funext s; ring

theorem tailConv_sub {ρ ξ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (h1 : IntegrableOn (fun s => exp (ρ * (ξ - s)) * h₁ s) (Ioi ξ))
    (h2 : IntegrableOn (fun s => exp (ρ * (ξ - s)) * h₂ s) (Ioi ξ)) :
    tailConv ρ (fun s => h₁ s - h₂ s) ξ = tailConv ρ h₁ ξ - tailConv ρ h₂ ξ := by
  unfold tailConv
  rw [← integral_sub h1 h2]
  congr 1; funext s; ring

theorem tailConv_const_mul {ρ : ℝ} (c : ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    tailConv ρ (fun s => c * h s) ξ = c * tailConv ρ h ξ := by
  unfold tailConv
  rw [← MeasureTheory.integral_const_mul]
  congr 1; funext s; ring

/-! ### Comparison -/

/-- `|I h| ≤ I B` when `|h| ≤ B` on `[ξ₀, ξ]`. -/
theorem abs_halfLineConv_le {m ξ₀ ξ : ℝ} {h B : ℝ → ℝ} (hξ : ξ₀ ≤ ξ) (hB : Continuous B)
    (hb : ∀ s, ξ₀ ≤ s → s ≤ ξ → |h s| ≤ B s) : |halfLineConv m ξ₀ h ξ| ≤ halfLineConv m ξ₀ B ξ := by
  unfold halfLineConv
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hξ (Filter.Eventually.of_forall fun s hs => ?_)
    ((by fun_prop : Continuous fun s => exp (-(m * (ξ - s))) * B s).intervalIntegrable _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb s hs.1.le hs.2) (exp_pos _).le

/-- `|T h| ≤ T B` when `|h| ≤ B` on `[ξ, ∞)` and the `B`-integrand is integrable. -/
theorem abs_tailConv_le {ρ ξ : ℝ} {h B : ℝ → ℝ}
    (hBi : IntegrableOn (fun s => exp (ρ * (ξ - s)) * B s) (Ioi ξ))
    (hb : ∀ s, ξ ≤ s → |h s| ≤ B s) : |tailConv ρ h ξ| ≤ tailConv ρ B ξ := by
  unfold tailConv
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hBi ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb s (le_of_lt hs)) (exp_pos _).le

/-- Integrability of the `T`-integrand of `h` from a bound `|h| ≤ B`. -/
theorem integrableOn_tail_of_le {ρ ξ : ℝ} {h B : ℝ → ℝ} (hh : Continuous h)
    (hBi : IntegrableOn (fun s => exp (ρ * (ξ - s)) * B s) (Ioi ξ))
    (hb : ∀ s, ξ ≤ s → |h s| ≤ B s) :
    IntegrableOn (fun s => exp (ρ * (ξ - s)) * h s) (Ioi ξ) := by
  refine Integrable.mono' hBi ((by fun_prop : Continuous fun s => exp (ρ * (ξ - s)) * h s)
    |>.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb s (le_of_lt hs)) (exp_pos _).le

end ReactionDiffusionLib.LV
