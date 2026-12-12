/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.HalfLineConvOperators

/-!
# The solution operators `S_P` and `S_Q`

With `λ < Λ` the roots of `m² − c m + λΛ = 0` and `−γ < 0 < ρ` those of `d m² + c m − dγρ = 0`
(`c = λ + Λ = d(γ − ρ)`), put

* `S_P h = (I_λ h − I_Λ h)/(Λ − λ)`, so that `y'' + (λ+Λ) y' + λΛ y = h`;
* `S_Q h = −(I_γ h + T_ρ h)/(d(ρ+γ))`, so that `d y'' + d(γ−ρ) y' − dγρ y = h`.

We give both derivatives and the two identities, and bound `|y| + |y'|` by the operator values.
-/

public section

namespace ReactionDiffusionLib.LV

open Set MeasureTheory Real

/-- `S_P h`. -/
@[expose] noncomputable def correctorSolP (lam Lam X : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (halfLineConv lam X h ξ - halfLineConv Lam X h ξ) / (Lam - lam)

/-- `(S_P h)'`. -/
@[expose] noncomputable def correctorSolP' (lam Lam X : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (-lam * halfLineConv lam X h ξ + Lam * halfLineConv Lam X h ξ) / (Lam - lam)

/-- `(S_P h)''`. -/
@[expose] noncomputable def correctorSolP'' (lam Lam X : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (lam ^ 2 * halfLineConv lam X h ξ - Lam ^ 2 * halfLineConv Lam X h ξ) / (Lam - lam) + h ξ

/-- `S_Q h`. -/
@[expose] noncomputable def correctorSolQ (γ ρ d X : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(halfLineConv γ X h ξ + tailConv ρ h ξ) / (d * (ρ + γ))

/-- `(S_Q h)'`. -/
@[expose] noncomputable def correctorSolQ' (γ ρ d X : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(-γ * halfLineConv γ X h ξ + ρ * tailConv ρ h ξ) / (d * (ρ + γ))

/-- `(S_Q h)''`. -/
@[expose] noncomputable def correctorSolQ'' (γ ρ d X : ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -(γ ^ 2 * halfLineConv γ X h ξ + ρ ^ 2 * tailConv ρ h ξ - (γ + ρ) * h ξ) / (d * (ρ + γ))

variable {lam Lam γ ρ d X : ℝ} {h : ℝ → ℝ}

theorem hasDerivAt_correctorSolP (hh : Continuous h) (ξ : ℝ) :
    HasDerivAt (correctorSolP lam Lam X h) (correctorSolP' lam Lam X h ξ) ξ := by
  have h1 := hasDerivAt_halfLineConv (m := lam) (ξ₀ := X) hh ξ
  have h2 := hasDerivAt_halfLineConv (m := Lam) (ξ₀ := X) hh ξ
  have := (h1.sub h2).div_const (Lam - lam)
  convert this using 1
  · funext x; simp only [Pi.sub_apply]; rfl
  · unfold correctorSolP'; ring

theorem hasDerivAt_correctorSolP' (hLam : lam < Lam) (hh : Continuous h) (ξ : ℝ) :
    HasDerivAt (correctorSolP' lam Lam X h) (correctorSolP'' lam Lam X h ξ) ξ := by
  have h1 := (hasDerivAt_halfLineConv (m := lam) (ξ₀ := X) hh ξ).const_mul (-lam)
  have h2 := (hasDerivAt_halfLineConv (m := Lam) (ξ₀ := X) hh ξ).const_mul Lam
  have := (h1.add h2).div_const (Lam - lam)
  convert this using 1
  · funext x; simp only [Pi.add_apply]; unfold correctorSolP'; ring
  · have hne : Lam - lam ≠ 0 := by linarith
    unfold correctorSolP''; field_simp; ring

theorem continuous_correctorSolP'' (hh : Continuous h) : Continuous
    (correctorSolP'' lam Lam X h) := by
  unfold correctorSolP''
  exact (((continuous_halfLineConv hh).const_smul (lam ^ 2)).sub
    ((continuous_halfLineConv hh).const_smul (Lam ^ 2))).div_const _ |>.add hh

/-- `y'' + (λ+Λ) y' + λΛ y = h` for `y = S_P h`. -/
theorem correctorSolP_ode (hLam : lam < Lam) (ξ : ℝ) :
    correctorSolP'' lam Lam X h ξ +
    (lam + Lam) * correctorSolP' lam Lam X h ξ + lam * Lam * correctorSolP lam Lam X h ξ = h ξ := by
  have hne : Lam - lam ≠ 0 := by linarith
  unfold correctorSolP'' correctorSolP' correctorSolP
  field_simp
  ring

theorem hasDerivAt_correctorSolQ (hh : Continuous h)
    (hi : IntegrableOn (fun s => exp (-(ρ * s)) * h s) (Ioi X)) (ξ : ℝ) :
    HasDerivAt (correctorSolQ γ ρ d X h) (correctorSolQ' γ ρ d X h ξ) ξ := by
  have h1 := hasDerivAt_halfLineConv (m := γ) (ξ₀ := X) hh ξ
  have h2 := hasDerivAt_tailConv hh hi ξ
  have := ((h1.add h2).neg).div_const (d * (ρ + γ))
  convert this using 1
  · funext x; simp only [Pi.add_apply, Pi.neg_apply]; unfold correctorSolQ; ring
  · unfold correctorSolQ'; ring

theorem hasDerivAt_correctorSolQ' (hh : Continuous h)
    (hi : IntegrableOn (fun s => exp (-(ρ * s)) * h s) (Ioi X)) (ξ : ℝ) :
    HasDerivAt (correctorSolQ' γ ρ d X h) (correctorSolQ'' γ ρ d X h ξ) ξ := by
  have h1 := (hasDerivAt_halfLineConv (m := γ) (ξ₀ := X) hh ξ).const_mul (-γ)
  have h2 := (hasDerivAt_tailConv hh hi ξ).const_mul ρ
  have := ((h1.add h2).neg).div_const (d * (ρ + γ))
  convert this using 1
  · funext x; simp only [Pi.add_apply, Pi.neg_apply]; unfold correctorSolQ'; ring
  · unfold correctorSolQ''; ring

theorem continuous_correctorSolQ'' (hh : Continuous h)
    (hi : IntegrableOn (fun s => exp (-(ρ * s)) * h s) (Ioi X)) :
    Continuous (correctorSolQ'' γ ρ d X h) := by
  unfold correctorSolQ''
  have h1 : Continuous (halfLineConv γ X h) := continuous_halfLineConv hh
  have h2 : Continuous (tailConv ρ h) := continuous_tailConv hh hi
  fun_prop

/-- `d y'' + d(γ−ρ) y' − dγρ y = h` for `y = S_Q h`. -/
theorem correctorSolQ_ode (hd : 0 < d) (hγ : 0 < γ) (hρ : 0 < ρ) (ξ : ℝ) :
    d * correctorSolQ'' γ ρ d X h ξ + d *
    (γ - ρ) * correctorSolQ' γ ρ d X h ξ - d * γ * ρ * correctorSolQ γ ρ d X h ξ = h ξ := by
  have hne : d * (ρ + γ) ≠ 0 := by positivity
  unfold correctorSolQ'' correctorSolQ' correctorSolQ
  field_simp
  ring

/-- `|S_P h| + |(S_P h)'| ≤ (1+Λ)/(Λ−λ) (|I_λ h| + |I_Λ h|)`. -/
theorem abs_correctorSolP_add_le (hlam : 0 < lam) (hLam : lam < Lam) (ξ : ℝ) :
    |correctorSolP lam Lam X h ξ| + |correctorSolP' lam Lam X h ξ| ≤
      (1 + Lam) / (Lam - lam) * (|halfLineConv lam X h ξ| + |halfLineConv Lam X h ξ|) := by
  have hk : 0 < Lam - lam := by linarith
  unfold correctorSolP correctorSolP'
  rw [abs_div, abs_div, abs_of_pos hk, ← add_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hk]
  have e1 := abs_sub (halfLineConv lam X h ξ) (halfLineConv Lam X h ξ)
  have e2 : |-lam * halfLineConv lam X h ξ + Lam * halfLineConv Lam X h ξ| ≤
      lam * |halfLineConv lam X h ξ| + Lam * |halfLineConv Lam X h ξ| := by
    calc _ ≤ |-lam * halfLineConv lam X h ξ| + |Lam * halfLineConv Lam X h ξ| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos (show (0:ℝ) < Lam by linarith)]
  have a1 := abs_nonneg (halfLineConv lam X h ξ)
  have a2 := abs_nonneg (halfLineConv Lam X h ξ)
  nlinarith

/-- `|S_Q h| + |(S_Q h)'| ≤ (1+γ+ρ)/(d(ρ+γ)) (|I_γ h| + |T_ρ h|)`. -/
theorem abs_correctorSolQ_add_le (hd : 0 < d) (hγ : 0 < γ) (hρ : 0 < ρ) (ξ : ℝ) :
    |correctorSolQ γ ρ d X h ξ| + |correctorSolQ' γ ρ d X h ξ| ≤
      (1 + γ + ρ) / (d * (ρ + γ)) * (|halfLineConv γ X h ξ| + |tailConv ρ h ξ|) := by
  have hk : 0 < d * (ρ + γ) := by positivity
  unfold correctorSolQ correctorSolQ'
  rw [abs_div, abs_div, abs_of_pos hk, ← add_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hk, abs_neg, abs_neg]
  have e1 := abs_add_le (halfLineConv γ X h ξ) (tailConv ρ h ξ)
  have e2 : |-γ * halfLineConv γ X h ξ + ρ * tailConv ρ h ξ| ≤ γ * |halfLineConv γ X h ξ| + ρ *
      |tailConv ρ h ξ| := by
    calc _ ≤ |-γ * halfLineConv γ X h ξ| + |ρ * tailConv ρ h ξ| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ, abs_of_pos hρ]
  have a1 := abs_nonneg (halfLineConv γ X h ξ)
  have a2 := abs_nonneg (tailConv ρ h ξ)
  nlinarith

/-! ### Linearity -/

theorem correctorSolP_sub {h₁ h₂ : ℝ → ℝ} (h1 : Continuous h₁) (h2 : Continuous h₂) (ξ : ℝ) :
    correctorSolP lam Lam X
    (fun s => h₁ s - h₂ s) ξ = correctorSolP lam Lam X h₁ ξ - correctorSolP lam Lam X h₂ ξ := by
  unfold correctorSolP
  rw [halfLineConv_sub h1 h2, halfLineConv_sub h1 h2]
  ring

theorem correctorSolQ_sub {h₁ h₂ : ℝ → ℝ} {ξ : ℝ}
    (h1 : Continuous h₁) (h2 : Continuous h₂)
    (i1 : IntegrableOn (fun s => exp (ρ * (ξ - s)) * h₁ s) (Ioi ξ))
    (i2 : IntegrableOn (fun s => exp (ρ * (ξ - s)) * h₂ s) (Ioi ξ)) :
    correctorSolQ γ ρ d X
    (fun s => h₁ s - h₂ s) ξ = correctorSolQ γ ρ d X h₁ ξ - correctorSolQ γ ρ d X h₂ ξ := by
  unfold correctorSolQ
  rw [halfLineConv_sub h1 h2, tailConv_sub i1 i2]
  ring

theorem correctorSolP_add {h₁ h₂ : ℝ → ℝ} (h1 : Continuous h₁) (h2 : Continuous h₂) (ξ : ℝ) :
    correctorSolP lam Lam X
    (fun s => h₁ s + h₂ s) ξ = correctorSolP lam Lam X h₁ ξ + correctorSolP lam Lam X h₂ ξ := by
  unfold correctorSolP
  rw [halfLineConv_add h1 h2, halfLineConv_add h1 h2]
  ring

end ReactionDiffusionLib.LV
