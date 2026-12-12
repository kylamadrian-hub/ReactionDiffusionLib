/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.GlueKinkSuperSub
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# A subsolution for the construction of faster waves

In the cooperative variables `(U, W) = (U, 1 − V)` the Lotka–Volterra wave system with
competition coefficient `β` is `U'' + c U' + F₁(U, W) = 0`, `d W'' + c W' + F₂(U, W) = 0` with
`F₁(U, W) = U(1 − a − U + aW)` and `F₂(U, W) = r(1 − W)(βU − W)` (`lvF₁`, `lvF₂`).

Let `0 < λ < Λ` be the roots of `s² − cs + (1 − a)`, `ε₁ = min(λ, Λ − λ)/2`,
`M_s = max(1, 1/(−p_c(λ + ε₁)))`, `φ = e^{−λξ} − M_s e^{−(λ+ε₁)ξ}` and `ξ_s = ln(M_s)/ε₁` (the
zero of `φ`). For `0 < η ≤ 1`, `(η max(φ, 0), 0) = (η · glue ξ_s 0 φ, 0)` is a subsolution with
one kink (`fasterWave_lowerU_isKinkSub`, `fasterWave_lowerW_isKinkSub`).
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- `F₁(U, W) = U(1 − a − U + aW)`. -/
@[expose] def lvF₁ (a U W : ℝ) : ℝ := U * (1 - a - U + a * W)

/-- `F₂(U, W) = r(1 − W)(βU − W)`. -/
@[expose] def lvF₂ (r β U W : ℝ) : ℝ := r * (1 - W) * (β * U - W)

/-- The profile `φ = e^{−λξ} − M e^{−(λ+ε)ξ}`. -/
@[expose] noncomputable def lowerProfile (lam ε M ξ : ℝ) : ℝ :=
  Real.exp (-(lam * ξ)) - M * Real.exp (-((lam + ε) * ξ))

@[expose] noncomputable def lowerProfile' (lam ε M ξ : ℝ) : ℝ :=
  -lam * Real.exp (-(lam * ξ)) + M * (lam + ε) * Real.exp (-((lam + ε) * ξ))

@[expose] noncomputable def lowerProfile'' (lam ε M ξ : ℝ) : ℝ :=
  lam ^ 2 * Real.exp (-(lam * ξ)) - M * (lam + ε) ^ 2 * Real.exp (-((lam + ε) * ξ))

private theorem hasDerivAt_phiLow (lam ε M ξ : ℝ) :
    HasDerivAt (lowerProfile lam ε M) (lowerProfile' lam ε M ξ) ξ := by
  have h := (hasDerivAt_expNeg lam ξ).sub ((hasDerivAt_expNeg (lam + ε) ξ).const_mul M)
  exact h.congr_deriv (by unfold lowerProfile'; ring)

private theorem hasDerivAt_phiLow' (lam ε M ξ : ℝ) :
    HasDerivAt (lowerProfile' lam ε M) (lowerProfile'' lam ε M ξ) ξ := by
  have h := ((hasDerivAt_expNeg lam ξ).const_mul (-lam)).add
    ((hasDerivAt_expNeg (lam + ε) ξ).const_mul (M * (lam + ε)))
  exact h.congr_deriv (by unfold lowerProfile''; ring)

/-- The zero `ξ_s = ln M / ε` of `φ`. -/
@[expose] noncomputable def lowerProfileZero (ε M : ℝ) : ℝ := Real.log M / ε

private theorem phiLow_xiLow {lam ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    M * Real.exp (-((lam + ε) * lowerProfileZero ε M)) = Real.exp
    (-(lam * lowerProfileZero ε M)) := by
  unfold lowerProfileZero
  rw [show -((lam + ε) * (Real.log M / ε)) = -(lam * (Real.log M / ε)) + -Real.log M by
    field_simp; ring, Real.exp_add, Real.exp_neg (Real.log M), Real.exp_log hM]
  field_simp

/-- The lower `U`-profile `η max(φ, 0)`, written as a glued function. -/
@[expose] noncomputable def lowerU (eta lam ε M : ℝ) : ℝ → ℝ :=
  glue (lowerProfileZero ε M) (fun _ => 0) (fun ξ => eta * lowerProfile lam ε M ξ)

/-- **The lower solution, `U`-component.** -/
theorem fasterWave_lowerU_isKinkSub {a c lam Lam η : ℝ} (hsum : lam + Lam = c)
    (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    IsKinkSub 1 c (fun ξ => lvF₁ a (lowerU η lam (min lam (Lam - lam) / 2)
      (max 1 (1 / (-((lam + min lam (Lam - lam) / 2 - lam) *
        (lam + min lam (Lam - lam) / 2 - Lam))))) ξ) 0)
      (lowerU η lam (min lam (Lam - lam) / 2)
        (max 1 (1 / (-((lam + min lam (Lam - lam) / 2 - lam) *
          (lam + min lam (Lam - lam) / 2 - Lam)))))) := by
  set ε := min lam (Lam - lam) / 2 with hεdef
  set p := (lam + ε - lam) * (lam + ε - Lam) with hp
  set M := max 1 (1 / -p) with hMdef
  have hε : 0 < ε := by rw [hεdef]; exact div_pos (lt_min hlam (by linarith)) two_pos
  have hεl : ε ≤ lam / 2 := by rw [hεdef]; linarith [min_le_left lam (Lam - lam)]
  have hεL : ε ≤ (Lam - lam) / 2 := by rw [hεdef]; linarith [min_le_right lam (Lam - lam)]
  have hpneg : p < 0 := by rw [hp]; nlinarith
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hMp : 1 ≤ M * -p := by
    have := le_max_right 1 (1 / -p)
    rw [← hMdef, div_le_iff₀ (by linarith)] at this
    linarith
  -- `p_c(s) = s² − cs + (1 − a) = (s − λ)(s − Λ)`
  have hpc : ∀ s, s ^ 2 - c * s + (1 - a) = (s - lam) * (s - Lam) := fun s => by
    rw [← hsum, ← hprod]; ring
  unfold lowerU
  refine isKinkSub_glue (f' := fun _ => 0) (f'' := fun _ => 0)
    (g' := fun ξ => η * lowerProfile' lam ε M ξ) (g'' := fun ξ => η * lowerProfile'' lam ε M ξ)
    (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
    (fun ξ => (hasDerivAt_phiLow lam ε M ξ).const_mul η)
    (fun ξ => (hasDerivAt_phiLow' lam ε M ξ).const_mul η) ?_ ?_ ?_ ?_
  · -- `φ(ξ_s) = 0`
    simp only [lowerProfile, phiLow_xiLow hε hM0, sub_self, mul_zero]
  · -- the jump `0 ≤ η φ'(ξ_s) = η ε e^{−λξ_s}`
    simp only [lowerProfile']
    rw [mul_assoc M, mul_comm (lam + ε), ← mul_assoc M, phiLow_xiLow hε hM0]
    have := Real.exp_pos (-(lam * lowerProfileZero ε M))
    nlinarith [mul_pos hη (mul_pos hε this)]
  · intro ξ hξ
    rw [glue_of_lt _ _ hξ]
    simp [lvF₁]
  · intro ξ hξ
    rw [glue_of_ge _ _ hξ.le]
    have hξ0 : 0 ≤ ξ := by
      have : 0 ≤ lowerProfileZero ε M := div_nonneg (Real.log_nonneg hM1) hε.le
      linarith
    set e1 := Real.exp (-(lam * ξ)) with he1
    set e2 := Real.exp (-((lam + ε) * ξ)) with he2
    have he1p : 0 < e1 := Real.exp_pos _
    have he2p : 0 < e2 := Real.exp_pos _
    -- `e^{−2λξ} ≤ e^{−(λ+ε)ξ}`
    have hsq : e1 ^ 2 ≤ e2 := by
      rw [he1, he2, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by push_cast; nlinarith)
    have hφ : lowerProfile lam ε M ξ ≤ e1 := by
      simp only [lowerProfile, ← he1, ← he2]; nlinarith
    have hφ0 : 0 ≤ lowerProfile lam ε M ξ := by
      simp only [lowerProfile, ← he1, ← he2]
      -- `M e^{−(λ+ε)ξ} ≤ e^{−λξ}` for `ξ ≥ ξ_s`
      have h1 : M * e2 = e1 * (M * Real.exp (-(ε * ξ))) := by
        rw [he1, he2, mul_left_comm, ← Real.exp_add]; ring_nf
      have h2 : M * Real.exp (-(ε * ξ)) ≤ 1 := by
        have hl : Real.log M ≤ ε * ξ := by
          have := (div_le_iff₀ hε).1 (le_of_lt hξ)
          linarith [mul_comm ξ ε]
        calc M * Real.exp (-(ε * ξ)) = Real.exp (Real.log M - ε * ξ) := by
              rw [Real.exp_sub, Real.exp_log hM0, div_eq_mul_inv, ← Real.exp_neg]
          _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
          _ = 1 := Real.exp_zero
      nlinarith
    -- the equation
    have key : lowerProfile'' lam ε M ξ + c * lowerProfile' lam ε M ξ + (1 - a) *
        lowerProfile lam ε M ξ =
        -(M * p) * e2 := by
      simp only [lowerProfile, lowerProfile', lowerProfile'', ← he1, ← he2]
      have h1 := hpc lam
      have h2 := hpc (lam + ε)
      rw [hp]
      linear_combination e1 * h1 - M * e2 * h2
    simp only [lvF₁]
    have : η * lowerProfile lam ε M ξ * (η * lowerProfile lam ε M ξ) ≤ η * e2 := by
      have h1 : lowerProfile lam ε M ξ * lowerProfile lam ε M ξ ≤ e2 := by nlinarith
      have h2 : η * η ≤ η := by nlinarith
      nlinarith [mul_nonneg hφ0 hφ0]
    nlinarith [mul_le_mul_of_nonneg_left hMp (le_of_lt he2p)]

/-- **The lower solution, `W`-component:** `W̲ = 0`, since `F₂(U̲, 0) = rβU̲ ≥ 0`. -/
theorem fasterWave_lowerW_isKinkSub {d c r β : ℝ} {U : ℝ → ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hU : ∀ ξ, 0 ≤ U ξ) : IsKinkSub d c (fun ξ => lvF₂ r β (U ξ) 0) (fun _ => 0) :=
  isKinkSub_smooth (g' := fun _ => 0) (g'' := fun _ => 0) (fun _ => hasDerivAt_const _ _)
    (fun _ => hasDerivAt_const _ _) (fun ξ => by
      simp only [lvF₂, mul_zero, add_zero, sub_zero, mul_one, zero_add]
      exact mul_nonneg hr (mul_nonneg hβ (hU ξ)))

end ReactionDiffusionLib.LV

end
