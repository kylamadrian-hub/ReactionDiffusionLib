/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variation of constants for constant-coefficient second-order equations

If `D y'' + c y' + κ y = f` on `ℝ`, `f` is continuous, and `m₁ ≠ m₂` are roots of
`D ρ² + c ρ + κ = 0`, then for every base point `ξ₀` there are constants `A₁, A₂` with
`y ξ = A₁ e^{m₁ ξ} + A₂ e^{m₂ ξ} + (D (m₂ − m₁))⁻¹ ∫_{ξ₀}^{ξ} (e^{m₂(ξ−s)} − e^{m₁(ξ−s)}) f s ds`
(`variation_of_constants`).

The proof uses only integrating factors and the fundamental theorem of calculus.
-/

public section

namespace ReactionDiffusionLib.ODE

open intervalIntegral

/-- `ξ ↦ e^{mξ} ∫_{ξ₀}^{ξ} e^{−ms} f(s) ds`, the building block of the particular solution. -/
@[expose] noncomputable def expConv (m ξ₀ : ℝ) (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (m * ξ) * ∫ s in ξ₀..ξ, Real.exp (-(m * s)) * f s

theorem hasDerivAt_expConv {m ξ₀ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (ξ : ℝ) :
    HasDerivAt (expConv m ξ₀ f) (m * expConv m ξ₀ f ξ + f ξ) ξ := by
  have h1 : HasDerivAt (fun ξ => Real.exp (m * ξ)) (Real.exp (m * ξ) * m) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul m).exp
  have hcont : Continuous fun s => Real.exp (-(m * s)) * f s := by fun_prop
  have h2 := (hcont.integral_hasStrictDerivAt ξ₀ ξ).hasDerivAt
  have h3 := h1.mul h2
  have hcancel : Real.exp (m * ξ) * (Real.exp (-(m * ξ)) * f ξ) = f ξ := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have h4 : HasDerivAt (expConv m ξ₀ f) _ ξ := h3
  convert h4 using 1
  rw [hcancel, expConv]; ring

/-- `expConv` in kernel form: `e^{mξ} ∫ e^{−ms} f = ∫ e^{m(ξ−s)} f`. -/
theorem expConv_eq_integral (m ξ₀ : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    expConv m ξ₀ f ξ = ∫ s in ξ₀..ξ, Real.exp (m * (ξ - s)) * f s := by
  rw [expConv, ← intervalIntegral.integral_const_mul]
  congr 1; ext s
  rw [← mul_assoc, ← Real.exp_add]; ring_nf

/-- The relations between the coefficients and two distinct roots. -/
theorem coeffs_of_roots {D c κ m₁ m₂ : ℝ} (hm : m₁ ≠ m₂)
    (hr₁ : D * m₁ ^ 2 + c * m₁ + κ = 0) (hr₂ : D * m₂ ^ 2 + c * m₂ + κ = 0) :
    c = -(D * (m₁ + m₂)) ∧ κ = D * m₁ * m₂ := by
  have hsub : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
  have hc : c = -(D * (m₁ + m₂)) := by
    have : (m₁ - m₂) * (D * (m₁ + m₂) + c) = 0 := by linear_combination hr₁ - hr₂
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hsub
    · linarith
  refine ⟨hc, ?_⟩
  subst hc
  linear_combination hr₁

/-- A function whose derivative vanishes everywhere is constant. -/
theorem eq_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ∀ x, HasDerivAt g 0 x) (x : ℝ) :
    g x = g 0 :=
  is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
    (fun x => (hg x).deriv) x 0

/-- Homogeneous case: solutions of `D w'' + c w' + κ w = 0` are combinations of the two
exponentials. -/
theorem homogeneous_eq {D c κ m₁ m₂ : ℝ} {w w' w'' : ℝ → ℝ}
    (hD : D ≠ 0) (hm : m₁ ≠ m₂) (hr₁ : D * m₁ ^ 2 + c * m₁ + κ = 0)
    (hr₂ : D * m₂ ^ 2 + c * m₂ + κ = 0)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : ∀ x, HasDerivAt w' (w'' x) x)
    (heq : ∀ x, D * w'' x + c * w' x + κ * w x = 0) :
    ∃ A₁ A₂ : ℝ, ∀ ξ, w ξ = A₁ * Real.exp (m₁ * ξ) + A₂ * Real.exp (m₂ * ξ) := by
  obtain ⟨hc, hκ⟩ := coeffs_of_roots hm hr₁ hr₂
  have hsub : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm.symm
  have hexp : ∀ (k x : ℝ), HasDerivAt (fun x => Real.exp (k * x)) (Real.exp (k * x) * k) x := by
    intro k x; simpa using ((hasDerivAt_id x).const_mul k).exp
  -- `z = w' − m₁ w` satisfies `z' = m₂ z`.
  set z : ℝ → ℝ := fun x => w' x - m₁ * w x with hz
  have hz' : ∀ x, HasDerivAt z (w'' x - m₁ * w' x) x := fun x =>
    (hw' x).sub ((hw x).const_mul m₁)
  have hzeq : ∀ x, w'' x - m₁ * w' x = m₂ * z x := by
    intro x
    have h := heq x
    rw [hc, hκ] at h
    have : D * (w'' x - m₁ * w' x - m₂ * (w' x - m₁ * w x)) = 0 := by linear_combination h
    have := (mul_eq_zero.mp this).resolve_left hD
    simp only [hz]; linarith
  -- `e^{−m₂ x} z x` is constant.
  have hC : ∀ x, HasDerivAt (fun x => Real.exp (-m₂ * x) * z x) 0 x := by
    intro x
    convert (hexp (-m₂) x).mul (hz' x) using 1
    rw [hzeq x]; ring
  set C := Real.exp (-m₂ * 0) * z 0
  have hzC : ∀ x, z x = C * Real.exp (m₂ * x) := by
    intro x
    have h := eq_of_hasDerivAt_zero hC x
    have he : Real.exp (-m₂ * x) * Real.exp (m₂ * x) = 1 := by
      rw [← Real.exp_add]; simp
    calc z x = (Real.exp (-m₂ * x) * z x) * Real.exp (m₂ * x) := by
            rw [mul_comm (Real.exp _) (z x), mul_assoc, he, mul_one]
      _ = C * Real.exp (m₂ * x) := by rw [h]
  -- `e^{−m₁ x} w x − C (m₂ − m₁)⁻¹ e^{(m₂−m₁) x}` is constant.
  have hK : ∀ x, HasDerivAt
      (fun x => Real.exp (-m₁ * x) * w x - C * (m₂ - m₁)⁻¹ * Real.exp ((m₂ - m₁) * x)) 0 x := by
    intro x
    convert ((hexp (-m₁) x).mul (hw x)).sub ((hexp (m₂ - m₁) x).const_mul (C * (m₂ - m₁)⁻¹))
      using 1
    have h1 : w' x = z x + m₁ * w x := by simp only [hz]; ring
    have h2 : Real.exp ((m₂ - m₁) * x) = Real.exp (-m₁ * x) * Real.exp (m₂ * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1, hzC x, h2]; field_simp; ring
  set K := Real.exp (-m₁ * 0) * w 0 - C * (m₂ - m₁)⁻¹ * Real.exp ((m₂ - m₁) * 0)
  refine ⟨K, C * (m₂ - m₁)⁻¹, fun ξ => ?_⟩
  have h := eq_of_hasDerivAt_zero hK ξ
  have he : Real.exp (m₁ * ξ) * Real.exp (-m₁ * ξ) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : Real.exp (m₁ * ξ) * Real.exp ((m₂ - m₁) * ξ) = Real.exp (m₂ * ξ) := by
    rw [← Real.exp_add]; ring_nf
  calc w ξ = Real.exp (m₁ * ξ) * (Real.exp (-m₁ * ξ) * w ξ
          - C * (m₂ - m₁)⁻¹ * Real.exp ((m₂ - m₁) * ξ))
          + C * (m₂ - m₁)⁻¹ * (Real.exp (m₁ * ξ) * Real.exp ((m₂ - m₁) * ξ)) := by
        rw [mul_sub, ← mul_assoc, he]; ring
    _ = K * Real.exp (m₁ * ξ) + C * (m₂ - m₁)⁻¹ * Real.exp (m₂ * ξ) := by
        rw [h, h2]; ring

/-- **Variation of constants.** -/
theorem variation_of_constants {D c κ m₁ m₂ ξ₀ : ℝ} {y y' y'' f : ℝ → ℝ}
    (hD : D ≠ 0) (hm : m₁ ≠ m₂) (hr₁ : D * m₁ ^ 2 + c * m₁ + κ = 0)
    (hr₂ : D * m₂ ^ 2 + c * m₂ + κ = 0) (hf : Continuous f)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (y'' x) x)
    (heq : ∀ x, D * y'' x + c * y' x + κ * y x = f x) :
    ∃ A₁ A₂ : ℝ, ∀ ξ, y ξ = A₁ * Real.exp (m₁ * ξ) + A₂ * Real.exp (m₂ * ξ) +
      (D * (m₂ - m₁))⁻¹ *
        ∫ s in ξ₀..ξ, (Real.exp (m₂ * (ξ - s)) - Real.exp (m₁ * (ξ - s))) * f s := by
  have hsub : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm.symm
  set N := D * (m₂ - m₁) with hN
  have hN0 : N ≠ 0 := mul_ne_zero hD hsub
  -- the particular solution and its derivatives
  set E₁ := expConv m₁ ξ₀ f
  set E₂ := expConv m₂ ξ₀ f
  have hE₁ : ∀ x, HasDerivAt E₁ (m₁ * E₁ x + f x) x := hasDerivAt_expConv hf
  have hE₂ : ∀ x, HasDerivAt E₂ (m₂ * E₂ x + f x) x := hasDerivAt_expConv hf
  set g : ℝ → ℝ := fun x => (E₂ x - E₁ x) / N
  set g' : ℝ → ℝ := fun x => (m₂ * E₂ x - m₁ * E₁ x) / N
  set g'' : ℝ → ℝ := fun x => (m₂ * (m₂ * E₂ x + f x) - m₁ * (m₁ * E₁ x + f x)) / N
  have hg : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    convert ((hE₂ x).sub (hE₁ x)).div_const N using 1
    simp only [g']; ring
  have hg' : ∀ x, HasDerivAt g' (g'' x) x := fun x =>
    (((hE₂ x).const_mul m₂).sub ((hE₁ x).const_mul m₁)).div_const N
  have hgeq : ∀ x, D * g'' x + c * g' x + κ * g x = f x := by
    intro x
    simp only [g, g', g'']
    field_simp
    linear_combination (E₂ x) * hr₂ - (E₁ x) * hr₁
  -- the difference solves the homogeneous equation
  obtain ⟨A₁, A₂, hA⟩ := homogeneous_eq (w := fun x => y x - g x) (w' := fun x => y' x - g' x)
    (w'' := fun x => y'' x - g'' x) hD hm hr₁ hr₂ (fun x => (hy x).sub (hg x))
    (fun x => (hy' x).sub (hg' x)) (fun x => by linear_combination heq x - hgeq x)
  refine ⟨A₁, A₂, fun ξ => ?_⟩
  have hint : ∫ s in ξ₀..ξ, (Real.exp (m₂ * (ξ - s)) - Real.exp (m₁ * (ξ - s))) * f s =
      E₂ ξ - E₁ ξ := by
    simp only [E₁, E₂, expConv_eq_integral, sub_mul]
    apply intervalIntegral.integral_sub <;>
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have := hA ξ
  rw [hint]
  simp only [g, div_eq_inv_mul] at this
  linear_combination this

end ReactionDiffusionLib.ODE

end
