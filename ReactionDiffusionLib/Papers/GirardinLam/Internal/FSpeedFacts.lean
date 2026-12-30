/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Data.Set.Function
public import ReactionDiffusionLib.Papers.GirardinLam.CNlp
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LambdaU

/-!
# Properties of the function `f` of (1.3) and of `c_nlp`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), p. 5, after (1.3): "This function is decreasing and bijective and satisfies
in particular `f(2) = 2`, `f⁻¹ : c̃ ↦ c̃/2 − √a + 2(1 − a)/(c̃ − 2√a)`", and Theorem 1.1(2), p. 6:
"define `c_nlp = f⁻¹(2√(rd)) = √(rd) − √a + (1 − a)/(√(rd) − √a) ∈ (c_LLW, 2)`".

## Main statements

* `fSpeed_strictAntiOn`, `fSpeed_bijOn`, `fSpeed_two`, `fSpeedInv_fSpeed`, `fSpeed_fSpeedInv`,
  collected in `fSpeed_props`.
* `cNlp_eq`: the printed closed form of `c_nlp`; `cNlp_lt_two`; `fSpeed_cNlp`.
* `cNlp_le_of_fSpeed_le`, `fSpeed_lt_of_cNlp_lt`: comparison of speeds through `f`.
* `cNlp_of_mul_eq_one`: `c_nlp = 2` when `rd = 1`.
-/

public section

namespace GirardinLam.Internal

open Real

variable {a c y d r : ℝ}

/-! ### The function `f` -/

/-- `f(2) = 2`. -/
theorem fSpeed_two (ha₀ : 0 ≤ a) : fSpeed a 2 = 2 := by
  have h : (2 : ℝ) ^ 2 - 4 * (1 - a) = (2 * Real.sqrt a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha₀]
    ring
  unfold fSpeed
  rw [h, Real.sqrt_sq (by positivity)]
  ring

/-- `f(2√(1 − a)) = 2(√(1 − a) + √a)`. -/
theorem fSpeed_critical (ha₁ : a ≤ 1) :
    fSpeed a (2 * Real.sqrt (1 - a)) = 2 * (Real.sqrt (1 - a) + Real.sqrt a) := by
  rw [fSpeed_eq_lambdaU, lambdaU_critical ha₁]
  ring

/-- `f` is strictly decreasing on `[2√(1 − a), +∞)`. -/
theorem fSpeed_strictAntiOn (ha₁ : a < 1) :
    StrictAntiOn (fSpeed a) (Set.Ici (2 * Real.sqrt (1 - a))) := by
  intro c hc c' hc' hlt
  have h := lambdaU_strictAntiOn ha₁ hc hc' hlt
  rw [fSpeed_eq_lambdaU, fSpeed_eq_lambdaU]
  linarith

/-- `2√a < f(c)` for `c > 0`. -/
theorem two_mul_sqrt_lt_fSpeed (ha₁ : a < 1) (hc : 0 < c) : 2 * Real.sqrt a < fSpeed a c := by
  have h := lambdaU_pos ha₁ hc
  rw [fSpeed_eq_lambdaU]
  linarith

/-- `f(c) ≤ 2(√(1 − a) + √a)` for `c ≥ 2√(1 − a)`. -/
theorem fSpeed_le (ha₁ : a ≤ 1) (hc : 2 * Real.sqrt (1 - a) ≤ c) :
    fSpeed a c ≤ 2 * (Real.sqrt (1 - a) + Real.sqrt a) := by
  have h := lambdaU_le_sqrt ha₁ hc
  rw [fSpeed_eq_lambdaU]
  linarith

/-- `f⁻¹(f(c)) = c` for `c ≥ 2√(1 − a)`. -/
theorem fSpeedInv_fSpeed (ha₁ : a < 1) (hc : 2 * Real.sqrt (1 - a) ≤ c) :
    fSpeedInv a (fSpeed a c) = c := by
  have h0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hl : 0 < lambdaU a c := lambdaU_pos ha₁ (by linarith)
  have hchar := lambdaU_char (four_mul_le_sq_of_two_mul_sqrt_le hc)
  have h1 : 2 * lambdaU a c + 2 * Real.sqrt a - 2 * Real.sqrt a = 2 * lambdaU a c := by ring
  have h2 : 2 * (1 - a) / (2 * lambdaU a c) = c - lambdaU a c := by
    rw [div_eq_iff (by positivity)]
    linear_combination 2 * hchar
  rw [fSpeed_eq_lambdaU]
  unfold fSpeedInv
  rw [h1, h2]
  ring

/-- `f⁻¹(y) = μ + (1 − a)/μ` with `μ = (y − 2√a)/2`. -/
theorem fSpeedInv_eq (a y : ℝ) :
    fSpeedInv a y = (y - 2 * Real.sqrt a) / 2 + (1 - a) / ((y - 2 * Real.sqrt a) / 2) := by
  have h : (1 - a) / ((y - 2 * Real.sqrt a) / 2) = 2 * (1 - a) / (y - 2 * Real.sqrt a) := by
    rw [div_div_eq_mul_div]
    ring
  unfold fSpeedInv
  rw [h]
  ring

/-- `2√(1 − a) ≤ f⁻¹(y)` for `y > 2√a`. -/
theorem two_mul_sqrt_le_fSpeedInv (ha₁ : a ≤ 1) (hy : 2 * Real.sqrt a < y) :
    2 * Real.sqrt (1 - a) ≤ fSpeedInv a y := by
  have hμ : 0 < (y - 2 * Real.sqrt a) / 2 := by linarith
  rw [fSpeedInv_eq]
  set μ := (y - 2 * Real.sqrt a) / 2
  have hq : (1 - a) / μ * μ = 1 - a := div_mul_cancel₀ _ hμ.ne'
  have hq0 : 0 ≤ (1 - a) / μ := div_nonneg (by linarith) hμ.le
  set q := (1 - a) / μ
  have h : Real.sqrt (1 - a) ≤ (μ + q) / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_nonneg (q - μ)]⟩
  linarith

/-- `λ(f⁻¹(y)) = (y − 2√a)/2` for `y ∈ (2√a, 2(√(1 − a) + √a)]`. -/
theorem lambdaU_fSpeedInv (ha₁ : a ≤ 1) (hy₀ : 2 * Real.sqrt a < y)
    (hy₁ : y ≤ 2 * (Real.sqrt (1 - a) + Real.sqrt a)) :
    lambdaU a (fSpeedInv a y) = (y - 2 * Real.sqrt a) / 2 := by
  have hμ : 0 < (y - 2 * Real.sqrt a) / 2 := by linarith
  have hμ1 : (y - 2 * Real.sqrt a) / 2 ≤ Real.sqrt (1 - a) := by linarith
  rw [fSpeedInv_eq]
  set μ := (y - 2 * Real.sqrt a) / 2
  have hμ2 : μ ^ 2 ≤ 1 - a := by
    have h1 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
    nlinarith
  have hq : (1 - a) / μ * μ = 1 - a := div_mul_cancel₀ _ hμ.ne'
  set q := (1 - a) / μ
  have hqμ : μ ≤ q := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have hrad : (μ + q) ^ 2 - 4 * (1 - a) = (q - μ) ^ 2 := by linear_combination 4 * hq
  unfold lambdaU
  rw [hrad, Real.sqrt_sq (by linarith)]
  ring

/-- `f(f⁻¹(y)) = y` for `y ∈ (2√a, 2(√(1 − a) + √a)]`. -/
theorem fSpeed_fSpeedInv (ha₁ : a ≤ 1) (hy₀ : 2 * Real.sqrt a < y)
    (hy₁ : y ≤ 2 * (Real.sqrt (1 - a) + Real.sqrt a)) :
    fSpeed a (fSpeedInv a y) = y := by
  rw [fSpeed_eq_lambdaU, lambdaU_fSpeedInv ha₁ hy₀ hy₁]
  ring

/-- `f` maps `[2√(1 − a), +∞)` bijectively onto `(2√a, 2(√(1 − a) + √a)]`. -/
theorem fSpeed_bijOn (ha₁ : a < 1) :
    Set.BijOn (fSpeed a) (Set.Ici (2 * Real.sqrt (1 - a)))
      (Set.Ioc (2 * Real.sqrt a) (2 * (Real.sqrt (1 - a) + Real.sqrt a))) := by
  have h0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  refine ⟨fun c hc => ?_, (fSpeed_strictAntiOn ha₁).injOn, fun y hy => ?_⟩
  · rw [Set.mem_Ici] at hc
    exact ⟨two_mul_sqrt_lt_fSpeed ha₁ (by linarith), fSpeed_le ha₁.le hc⟩
  · exact ⟨fSpeedInv a y, two_mul_sqrt_le_fSpeedInv ha₁.le hy.1,
      fSpeed_fSpeedInv ha₁.le hy.1 hy.2⟩

/-- **Properties of `f`** (p. 5): for `a ∈ (0,1)`, `f` is (strictly) decreasing on
`[2√(1−a), +∞)`, maps it bijectively onto `(2√a, 2(√(1−a) + √a)]`, `f(2) = 2`, and the printed
formula `f⁻¹` is its inverse. -/
theorem fSpeed_props (ha₀ : 0 < a) (ha₁ : a < 1) :
    StrictAntiOn (fSpeed a) (Set.Ici (2 * Real.sqrt (1 - a))) ∧
      Set.BijOn (fSpeed a) (Set.Ici (2 * Real.sqrt (1 - a)))
        (Set.Ioc (2 * Real.sqrt a) (2 * (Real.sqrt (1 - a) + Real.sqrt a))) ∧
      fSpeed a 2 = 2 ∧
      (∀ c ∈ Set.Ici (2 * Real.sqrt (1 - a)), fSpeedInv a (fSpeed a c) = c) ∧
      (∀ c ∈ Set.Ioc (2 * Real.sqrt a) (2 * (Real.sqrt (1 - a) + Real.sqrt a)),
        fSpeedInv a c ∈ Set.Ici (2 * Real.sqrt (1 - a)) ∧ fSpeed a (fSpeedInv a c) = c) :=
  ⟨fSpeed_strictAntiOn ha₁, fSpeed_bijOn ha₁, fSpeed_two ha₀.le,
    fun _ hc => fSpeedInv_fSpeed ha₁ hc,
    fun _ hc => ⟨two_mul_sqrt_le_fSpeedInv ha₁.le hc.1, fSpeed_fSpeedInv ha₁.le hc.1 hc.2⟩⟩

/-- `1 < √(1 − a) + √a` for `a ∈ (0, 1)`. -/
theorem one_lt_sqrt_add_sqrt (ha₀ : 0 < a) (ha₁ : a < 1) :
    1 < Real.sqrt (1 - a) + Real.sqrt a := by
  have h1 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀.le
  have h3 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have h4 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha₀
  nlinarith [mul_pos h3 h4]

/-- `f⁻¹(y) < 2` for `y ∈ (2, 2(√(1 − a) + √a))`. -/
theorem fSpeedInv_lt_two (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hy₀ : 2 < y)
    (hy₁ : y < 2 * (Real.sqrt (1 - a) + Real.sqrt a)) : fSpeedInv a y < 2 := by
  have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀
  have h4 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have h5 : Real.sqrt a < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact ha₁
  have h6 : Real.sqrt (1 - a) ≤ 1 := by
    rw [Real.sqrt_le_iff, one_pow]
    exact ⟨zero_le_one, by linarith⟩
  have hμ : 0 < (y - 2 * Real.sqrt a) / 2 := by linarith
  have hμ0 : 1 - Real.sqrt a < (y - 2 * Real.sqrt a) / 2 := by linarith
  have hμ1 : (y - 2 * Real.sqrt a) / 2 < 1 + Real.sqrt a := by linarith
  rw [fSpeedInv_eq]
  set μ := (y - 2 * Real.sqrt a) / 2
  have hq : (1 - a) / μ * μ = 1 - a := div_mul_cancel₀ _ hμ.ne'
  set q := (1 - a) / μ
  have hprod : 0 < (μ - (1 - Real.sqrt a)) * (1 + Real.sqrt a - μ) :=
    mul_pos (by linarith) (by linarith)
  have hlt : (μ + q) * μ < 2 * μ := by nlinarith
  exact lt_of_mul_lt_mul_right hlt hμ.le

/-! ### The speed `c_nlp` -/

/-- The printed closed form `c_nlp = √(rd) − √a + (1 − a)/(√(rd) − √a)`. -/
theorem cNlp_eq (d r a : ℝ) :
    cNlp d r a =
      Real.sqrt (r * d) - Real.sqrt a + (1 - a) / (Real.sqrt (r * d) - Real.sqrt a) := by
  have h : 2 * Real.sqrt (r * d) - 2 * Real.sqrt a =
      2 * (Real.sqrt (r * d) - Real.sqrt a) := by ring
  unfold cNlp fSpeedInv
  rw [h, mul_div_mul_left _ _ two_ne_zero]
  ring

/-- `c_nlp < 2` for `2 < 2√(rd) < 2(√(1 − a) + √a)`. -/
theorem cNlp_lt_two (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hrd₁ : 2 < 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) < 2 * (Real.sqrt (1 - a) + Real.sqrt a)) : cNlp d r a < 2 :=
  fSpeedInv_lt_two ha₀ ha₁ hrd₁ hrd₂

/-- `2√a < 2√(rd)` when `a < 1` and `2 ≤ 2√(rd)`. -/
theorem two_mul_sqrt_lt_two_mul_sqrt (ha₁ : a < 1) (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d)) :
    2 * Real.sqrt a < 2 * Real.sqrt (r * d) := by
  have h5 : Real.sqrt a < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact ha₁
  linarith

/-- `2√(1 − a) ≤ c_nlp` when `2 ≤ 2√(rd)`. -/
theorem two_mul_sqrt_le_cNlp (ha₁ : a < 1) (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d)) :
    2 * Real.sqrt (1 - a) ≤ cNlp d r a :=
  two_mul_sqrt_le_fSpeedInv ha₁.le (two_mul_sqrt_lt_two_mul_sqrt ha₁ hrd₁)

/-- `f(c_nlp) = 2√(rd)` for `2 ≤ 2√(rd) ≤ 2(√(1 − a) + √a)`. -/
theorem fSpeed_cNlp (ha₁ : a < 1) (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) ≤ 2 * (Real.sqrt (1 - a) + Real.sqrt a)) :
    fSpeed a (cNlp d r a) = 2 * Real.sqrt (r * d) :=
  fSpeed_fSpeedInv ha₁.le (two_mul_sqrt_lt_two_mul_sqrt ha₁ hrd₁) hrd₂

/-- `c_nlp = 2` when `rd = 1`. -/
theorem cNlp_of_mul_eq_one (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hrd : r * d = 1) : cNlp d r a = 2 := by
  have h := fSpeedInv_fSpeed ha₁ (c := 2) (by
    have h6 : Real.sqrt (1 - a) ≤ 1 := by
      rw [Real.sqrt_le_iff, one_pow]
      exact ⟨zero_le_one, by linarith⟩
    linarith)
  rw [fSpeed_two ha₀] at h
  unfold cNlp
  rw [hrd, Real.sqrt_one, mul_one]
  exact h

/-- If `c ≥ 2√(1 − a)` and `f(c) ≤ 2√(rd)`, then `c ≥ c_nlp`. -/
theorem cNlp_le_of_fSpeed_le (ha₁ : a < 1) (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) ≤ 2 * (Real.sqrt (1 - a) + Real.sqrt a))
    (hc : 2 * Real.sqrt (1 - a) ≤ c) (hf : fSpeed a c ≤ 2 * Real.sqrt (r * d)) :
    cNlp d r a ≤ c := by
  by_contra hcon
  rw [not_le] at hcon
  have h := fSpeed_strictAntiOn ha₁ hc (two_mul_sqrt_le_cNlp ha₁ hrd₁) hcon
  rw [fSpeed_cNlp ha₁ hrd₁ hrd₂] at h
  linarith

/-- If `c > c_nlp`, then `f(c) < 2√(rd)`. -/
theorem fSpeed_lt_of_cNlp_lt (ha₁ : a < 1) (hrd₁ : 2 ≤ 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) ≤ 2 * (Real.sqrt (1 - a) + Real.sqrt a))
    (hc : cNlp d r a < c) : fSpeed a c < 2 * Real.sqrt (r * d) := by
  have h0 := two_mul_sqrt_le_cNlp (d := d) ha₁ hrd₁
  have h := fSpeed_strictAntiOn ha₁ h0 (Set.mem_Ici.2 (h0.trans hc.le)) hc
  rwa [fSpeed_cNlp ha₁ hrd₁ hrd₂] at h

/-- If `2(√(1 − a) + √a) ≤ 2√(rd)`, then `f(c) ≤ 2√(rd)` for every `c ≥ 2√(1 − a)`. -/
theorem fSpeed_le_of_sqrt_add_sqrt_le (ha₁ : a ≤ 1)
    (hrd : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d))
    (hc : 2 * Real.sqrt (1 - a) ≤ c) : fSpeed a c ≤ 2 * Real.sqrt (r * d) :=
  (fSpeed_le ha₁ hc).trans hrd

end GirardinLam.Internal

end
