/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ReactionDiffusionLib.Papers.GirardinLam.FSpeed
public import ReactionDiffusionLib.Papers.GirardinLam.LambdaV

/-!
# The auxiliary functions `λ` and `Λ` of §1.1.3

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §1.1.3, p. 9: "`λ : [2√(1−a), +∞) → (0, √(1−a)]`,
`c ↦ (1/2)(c − √(c² − 4(1 − a)))`", "`Λ : (c, c̃) ↦ (1/2)(c̃ − √(c̃² − 4(λ(c)(c̃ − c) + 1)))`. The
domain of `Λ` is the set of all `(c, c̃)` such that `c ≥ 2√(1−a)` and `c̃ ≥ max(c, f(c))`", and
"`w̄_{c,c̃} : (t, x) ↦ e^{−λ(c)(c̃−c)t} e^{−Λ(c,c̃)(x−c̃t)}`"; §4.1.12: "provided
`c̃ − f_δ(c) > −4√a_δ`, `c̃ − f_δ(c)` has exactly the sign of `c̃² − 4(λ_δ(c)(c̃ − c) + 1)`";
Lemma 3.2: "Let `c₂ ≥ 2√(1−a)` and `c₁ > c₂` such that `c₁ ≥ f(c₂)`. Then
`(Λ(c₂,c₁)² + 1)/Λ(c₂,c₁) < c₁`."

The functions `λ_δ`, `f_δ`, `Λ_δ` of §§4.1.3, 4.1.12 are `lambdaU a_δ`, `fSpeed a_δ`,
`capLambda a_δ` with `a_δ = (1 − 2δ)a/(1 + δ)`; every statement here holds for a general
parameter `a`, so it covers them.

## Main definitions

* `GirardinLam.Internal.lambdaU`: the function `λ`.
* `GirardinLam.Internal.capLambda`: the function `Λ`.
* `GirardinLam.Internal.capRadicand`: the radicand `c̃² − 4(λ(c)(c̃ − c) + 1)`.
* `GirardinLam.Internal.wBar`: the function `w̄_{c,c̃}`.

## Main statements

* `lambdaU_char`, `lambdaU_pos`, `lambdaU_le_sqrt`, `lambdaU_strictAntiOn`.
* `capRadicand_eq`: the factorization of §4.1.12, with its sign consequences.
* `capLambda_char`: equation (4.1) of the paper, `Λ² − c̃Λ + λ(c)(c̃ − c) + 1 = 0`.
* `capLambda_sq_add_one_div_lt`: Lemma 3.2.
* `lambdaV_eq_lambdaU_div`: `λ_v(c) = λ(c)/d` with `1 − a` replaced by `rd`.
-/

@[expose] public section

namespace GirardinLam.Internal

open Real

/-- **`λ(c) = (c − √(c² − 4(1 − a)))/2`** (p. 9). Total in `c`; the paper's domain is
`c ≥ 2√(1 − a)`. -/
noncomputable def lambdaU (a c : ℝ) : ℝ :=
  (c - Real.sqrt (c ^ 2 - 4 * (1 - a))) / 2

/-- The radicand `c̃² − 4(λ(c)(c̃ − c) + 1)` of `Λ(c, c̃)`. -/
noncomputable def capRadicand (a c ct : ℝ) : ℝ :=
  ct ^ 2 - 4 * (lambdaU a c * (ct - c) + 1)

/-- **`Λ(c, c̃) = (c̃ − √(c̃² − 4(λ(c)(c̃ − c) + 1)))/2`** (p. 9). Total; the paper's domain is
`c ≥ 2√(1 − a)`, `c̃ ≥ max(c, f(c))`. -/
noncomputable def capLambda (a c ct : ℝ) : ℝ :=
  (ct - Real.sqrt (capRadicand a c ct)) / 2

/-- **`w̄_{c,c̃}(t, x) = e^{−λ(c)(c̃−c)t} e^{−Λ(c,c̃)(x−c̃t)}`** (p. 9). -/
noncomputable def wBar (a c ct t x : ℝ) : ℝ :=
  Real.exp (-(lambdaU a c * (ct - c) * t)) * Real.exp (-(capLambda a c ct * (x - ct * t)))

variable {a c ct : ℝ}

/-! ### The function `λ` -/

/-- `f(c) = 2λ(c) + 2√a`. -/
theorem fSpeed_eq_lambdaU (a c : ℝ) : fSpeed a c = 2 * lambdaU a c + 2 * Real.sqrt a := by
  unfold fSpeed lambdaU
  ring

/-- `λ(c)` is a root of `λ² − cλ + (1 − a) = 0` for `c ≥ 2√(1 − a)` (here: `4(1 − a) ≤ c²`). -/
theorem lambdaU_char (hc : 4 * (1 - a) ≤ c ^ 2) :
    lambdaU a c ^ 2 - c * lambdaU a c + (1 - a) = 0 := by
  have hs : Real.sqrt (c ^ 2 - 4 * (1 - a)) ^ 2 = c ^ 2 - 4 * (1 - a) :=
    Real.sq_sqrt (by linarith)
  unfold lambdaU
  linear_combination hs / 4

/-- `2√(1 − a) ≤ c` gives `4(1 − a) ≤ c²`. -/
theorem four_mul_le_sq_of_two_mul_sqrt_le (hc : 2 * Real.sqrt (1 - a) ≤ c) :
    4 * (1 - a) ≤ c ^ 2 := by
  rcases le_total (1 - a) 0 with h | h
  · nlinarith [sq_nonneg c]
  · have h1 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt h
    have h2 : 0 ≤ Real.sqrt (1 - a) := Real.sqrt_nonneg _
    nlinarith

/-- `0 < λ(c)` for `a < 1` and `c > 0`. -/
theorem lambdaU_pos (ha₁ : a < 1) (hc : 0 < c) : 0 < lambdaU a c := by
  have h : Real.sqrt (c ^ 2 - 4 * (1 - a)) < c := by
    rw [Real.sqrt_lt' hc]
    linarith
  unfold lambdaU
  linarith

/-- `0 ≤ λ(c)` for `a ≤ 1` and `c ≥ 0`. -/
theorem lambdaU_nonneg (ha₁ : a ≤ 1) (hc : 0 ≤ c) : 0 ≤ lambdaU a c := by
  have h : Real.sqrt (c ^ 2 - 4 * (1 - a)) ≤ c := by
    rw [Real.sqrt_le_left hc]
    linarith
  unfold lambdaU
  linarith

/-- `λ(c) ≤ c/2`. -/
theorem lambdaU_le_half (a c : ℝ) : lambdaU a c ≤ c / 2 := by
  have h : 0 ≤ Real.sqrt (c ^ 2 - 4 * (1 - a)) := Real.sqrt_nonneg _
  unfold lambdaU
  linarith

/-- `λ(c) ≤ √(1 − a)` for `c ≥ 2√(1 − a)`. -/
theorem lambdaU_le_sqrt (ha₁ : a ≤ 1) (hc : 2 * Real.sqrt (1 - a) ≤ c) :
    lambdaU a c ≤ Real.sqrt (1 - a) := by
  have hchar := lambdaU_char (four_mul_le_sq_of_two_mul_sqrt_le hc)
  have hhalf := lambdaU_le_half a c
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  have hl : 0 ≤ lambdaU a c := lambdaU_nonneg ha₁ hc0
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_nonneg hl (by linarith : 0 ≤ c - 2 * lambdaU a c)]

/-- `λ(2√(1 − a)) = √(1 − a)`. -/
theorem lambdaU_critical (ha₁ : a ≤ 1) : lambdaU a (2 * Real.sqrt (1 - a)) = Real.sqrt (1 - a) := by
  have h1 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have h0 : (2 * Real.sqrt (1 - a)) ^ 2 - 4 * (1 - a) = 0 := by
    rw [mul_pow, h1]
    ring
  unfold lambdaU
  rw [h0, Real.sqrt_zero]
  ring

/-- `λ` is strictly decreasing on `[2√(1 − a), +∞)`. -/
theorem lambdaU_strictAntiOn (ha₁ : a < 1) :
    StrictAntiOn (lambdaU a) (Set.Ici (2 * Real.sqrt (1 - a))) := by
  intro c hc c' hc' hlt
  rw [Set.mem_Ici] at hc hc'
  have h0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt (c ^ 2 - 4 * (1 - a)) ^ 2 = c ^ 2 - 4 * (1 - a) :=
    Real.sq_sqrt (by linarith [four_mul_le_sq_of_two_mul_sqrt_le hc])
  have hs' : Real.sqrt (c' ^ 2 - 4 * (1 - a)) ^ 2 = c' ^ 2 - 4 * (1 - a) :=
    Real.sq_sqrt (by linarith [four_mul_le_sq_of_two_mul_sqrt_le hc'])
  have hsc : Real.sqrt (c ^ 2 - 4 * (1 - a)) < c := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hsc' : Real.sqrt (c' ^ 2 - 4 * (1 - a)) < c' := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hn : 0 ≤ Real.sqrt (c ^ 2 - 4 * (1 - a)) := Real.sqrt_nonneg _
  have hn' : 0 ≤ Real.sqrt (c' ^ 2 - 4 * (1 - a)) := Real.sqrt_nonneg _
  unfold lambdaU
  set s := Real.sqrt (c ^ 2 - 4 * (1 - a))
  set s' := Real.sqrt (c' ^ 2 - 4 * (1 - a))
  by_contra hcon
  have hle : s' - s ≤ c' - c := by linarith
  have hkey : (s' - s) * (s' + s) = (c' - c) * (c' + c) := by linear_combination hs' - hs
  have h1 : (s' - s) * (s' + s) ≤ (c' - c) * (s' + s) :=
    mul_le_mul_of_nonneg_right hle (by linarith)
  have h2 : (c' - c) * (s' + s) < (c' - c) * (c' + c) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  linarith

/-- `λ(c)` is nonincreasing in the parameter `a`. -/
theorem lambdaU_anti_param {a a' : ℝ} (h : a ≤ a') (c : ℝ) : lambdaU a' c ≤ lambdaU a c := by
  have hs : Real.sqrt (c ^ 2 - 4 * (1 - a)) ≤ Real.sqrt (c ^ 2 - 4 * (1 - a')) :=
    Real.sqrt_le_sqrt (by linarith)
  unfold lambdaU
  linarith

/-! ### The radicand of `Λ` and the function `f` -/

/-- §4.1.12: `c̃² − 4(λ(c)(c̃ − c) + 1) = (c̃ − f(c))(c̃ − f(c) + 4√a)`. -/
theorem capRadicand_eq (ha₀ : 0 ≤ a) (hc : 4 * (1 - a) ≤ c ^ 2) (ct : ℝ) :
    capRadicand a c ct = (ct - fSpeed a c) * (ct - fSpeed a c + 4 * Real.sqrt a) := by
  have hchar := lambdaU_char hc
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀
  rw [fSpeed_eq_lambdaU]
  unfold capRadicand
  linear_combination -4 * hchar + 4 * hsa

/-- The radicand of `Λ(c, c̃)` is nonnegative for `c̃ ≥ f(c)`. -/
theorem capRadicand_nonneg (ha₀ : 0 ≤ a) (hc : 4 * (1 - a) ≤ c ^ 2) (hct : fSpeed a c ≤ ct) :
    0 ≤ capRadicand a c ct := by
  rw [capRadicand_eq ha₀ hc]
  exact mul_nonneg (by linarith) (by linarith [Real.sqrt_nonneg a])

/-- §4.1.12: for `c̃ − f(c) > −4√a`, the radicand is nonnegative iff `c̃ ≥ f(c)`. -/
theorem capRadicand_nonneg_iff (ha₀ : 0 ≤ a) (hc : 4 * (1 - a) ≤ c ^ 2)
    (hct : -(4 * Real.sqrt a) < ct - fSpeed a c) :
    0 ≤ capRadicand a c ct ↔ fSpeed a c ≤ ct := by
  rw [capRadicand_eq ha₀ hc, mul_nonneg_iff_of_pos_right (by linarith)]
  exact sub_nonneg

/-- §4.1.12: for `c̃ − f(c) > −4√a`, the radicand is positive iff `c̃ > f(c)`. -/
theorem capRadicand_pos_iff (ha₀ : 0 ≤ a) (hc : 4 * (1 - a) ≤ c ^ 2)
    (hct : -(4 * Real.sqrt a) < ct - fSpeed a c) :
    0 < capRadicand a c ct ↔ fSpeed a c < ct := by
  rw [capRadicand_eq ha₀ hc, mul_pos_iff_of_pos_right (by linarith)]
  exact sub_pos

/-- §4.1.12: for `c̃ − f(c) > −4√a`, the radicand is negative iff `c̃ < f(c)`. -/
theorem capRadicand_neg_iff (ha₀ : 0 ≤ a) (hc : 4 * (1 - a) ≤ c ^ 2)
    (hct : -(4 * Real.sqrt a) < ct - fSpeed a c) :
    capRadicand a c ct < 0 ↔ ct < fSpeed a c := by
  rw [← not_le, capRadicand_nonneg_iff ha₀ hc hct, not_le]

/-! ### The function `Λ` -/

/-- Equation (4.1): `Λ² − c̃Λ + λ(c)(c̃ − c) + 1 = 0` when the radicand is nonnegative. -/
theorem capLambda_char (h : 0 ≤ capRadicand a c ct) :
    capLambda a c ct ^ 2 - ct * capLambda a c ct + lambdaU a c * (ct - c) + 1 = 0 := by
  have hs : Real.sqrt (capRadicand a c ct) ^ 2 = capRadicand a c ct := Real.sq_sqrt h
  have hdef : capRadicand a c ct = ct ^ 2 - 4 * (lambdaU a c * (ct - c) + 1) := rfl
  unfold capLambda
  linear_combination hs / 4 + hdef / 4

/-- Equation (4.1) on the paper's domain `c ≥ 2√(1 − a)`, `c̃ ≥ f(c)`. -/
theorem capLambda_char_of_le (ha₀ : 0 ≤ a) (hc : 2 * Real.sqrt (1 - a) ≤ c)
    (hct : fSpeed a c ≤ ct) :
    capLambda a c ct ^ 2 - ct * capLambda a c ct + lambdaU a c * (ct - c) + 1 = 0 :=
  capLambda_char (capRadicand_nonneg ha₀ (four_mul_le_sq_of_two_mul_sqrt_le hc) hct)

/-- `Λ(c, c̃) ≤ c̃/2`. -/
theorem capLambda_le_half (a c ct : ℝ) : capLambda a c ct ≤ ct / 2 := by
  have h : 0 ≤ Real.sqrt (capRadicand a c ct) := Real.sqrt_nonneg _
  unfold capLambda
  linarith

/-- `0 < Λ(c, c̃)` for `c > 0`, `c̃ ≥ c`. -/
theorem capLambda_pos (ha₁ : a < 1) (hc : 0 < c) (hct : c ≤ ct) : 0 < capLambda a c ct := by
  have hl := lambdaU_pos ha₁ hc
  have hp : 0 ≤ lambdaU a c * (ct - c) := mul_nonneg hl.le (by linarith)
  have h : Real.sqrt (capRadicand a c ct) < ct := by
    rw [Real.sqrt_lt' (by linarith)]
    unfold capRadicand
    linarith
  unfold capLambda
  linarith

/-- **Lemma 3.2.** For `c₂ ≥ 2√(1 − a)`, `c₁ > c₂`, `c₁ ≥ f(c₂)`:
`(Λ(c₂, c₁)² + 1)/Λ(c₂, c₁) < c₁`. -/
theorem capLambda_sq_add_one_div_lt {c₁ c₂ : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hc₂ : 2 * Real.sqrt (1 - a) ≤ c₂) (hc₁₂ : c₂ < c₁) (hc₁ : fSpeed a c₂ ≤ c₁) :
    (capLambda a c₂ c₁ ^ 2 + 1) / capLambda a c₂ c₁ < c₁ := by
  have h0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hc₂0 : 0 < c₂ := by linarith
  have hΛ := capLambda_pos ha₁ hc₂0 hc₁₂.le
  have hchar := capLambda_char_of_le ha₀ hc₂ hc₁
  have hl : 0 < lambdaU a c₂ * (c₁ - c₂) := mul_pos (lambdaU_pos ha₁ hc₂0) (by linarith)
  rw [div_lt_iff₀ hΛ]
  linarith

/-- §4.1.13: `w̄_{c,c̃}(t, x) = e^{(Λ² + 1)t} e^{−Λx}` when the radicand is nonnegative. -/
theorem wBar_eq (h : 0 ≤ capRadicand a c ct) (t x : ℝ) :
    wBar a c ct t x =
      Real.exp ((capLambda a c ct ^ 2 + 1) * t) * Real.exp (-(capLambda a c ct * x)) := by
  have hchar := capLambda_char h
  unfold wBar
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination -t * hchar

/-- `Λ(c, c̃)` is nonincreasing in the parameter `a` (for `c ≤ c̃`). -/
theorem capLambda_anti_param {a a' : ℝ} (h : a ≤ a') (hct : c ≤ ct) :
    capLambda a' c ct ≤ capLambda a c ct := by
  have hl := lambdaU_anti_param h c
  have hs : Real.sqrt (capRadicand a c ct) ≤ Real.sqrt (capRadicand a' c ct) := by
    refine Real.sqrt_le_sqrt ?_
    unfold capRadicand
    nlinarith
  unfold capLambda
  linarith

/-- `Λ(c, c̃)` is nonincreasing in `c` on `2√(1 − a) ≤ c ≤ c̃`. -/
theorem capLambda_anti_left {c c' : ℝ} (ha₁ : a < 1) (hc : 2 * Real.sqrt (1 - a) ≤ c)
    (hcc' : c ≤ c') (hct : c' ≤ ct) : capLambda a c' ct ≤ capLambda a c ct := by
  have h0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hl' : 0 < lambdaU a c' := lambdaU_pos ha₁ (by linarith)
  have hanti : lambdaU a c' ≤ lambdaU a c :=
    (lambdaU_strictAntiOn ha₁).antitoneOn hc (hc.trans hcc') hcc'
  have hs : Real.sqrt (capRadicand a c ct) ≤ Real.sqrt (capRadicand a c' ct) := by
    refine Real.sqrt_le_sqrt ?_
    unfold capRadicand
    nlinarith
  unfold capLambda
  linarith

/-- `Λ(c, c̃)` is nonincreasing in `c̃` on `c̃ ≥ f(c)`. -/
theorem capLambda_anti_right {ct' : ℝ} (ha₀ : 0 < a) (hc : 4 * (1 - a) ≤ c ^ 2)
    (hct : fSpeed a c ≤ ct) (hctt : ct ≤ ct') : capLambda a c ct' ≤ capLambda a c ct := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha₀
  have hf := fSpeed_eq_lambdaU a c
  have hr := capRadicand_nonneg ha₀.le hc hct
  have hr' := capRadicand_nonneg ha₀.le hc (hct.trans hctt)
  have hs : Real.sqrt (capRadicand a c ct) ^ 2 = capRadicand a c ct := Real.sq_sqrt hr
  have hs' : Real.sqrt (capRadicand a c ct') ^ 2 = capRadicand a c ct' := Real.sq_sqrt hr'
  have hn : 0 ≤ Real.sqrt (capRadicand a c ct) := Real.sqrt_nonneg _
  have hn' : 0 ≤ Real.sqrt (capRadicand a c ct') := Real.sqrt_nonneg _
  have hd : capRadicand a c ct = ct ^ 2 - 4 * (lambdaU a c * (ct - c) + 1) := rfl
  have hd' : capRadicand a c ct' = ct' ^ 2 - 4 * (lambdaU a c * (ct' - c) + 1) := rfl
  have he := capRadicand_eq ha₀.le hc ct
  have he' := capRadicand_eq ha₀.le hc ct'
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀.le
  unfold capLambda
  set s := Real.sqrt (capRadicand a c ct)
  set s' := Real.sqrt (capRadicand a c ct')
  set l := lambdaU a c
  -- `s ≤ c̃ − 2λ` and `s' ≤ c̃' − 2λ`
  have hb : s ≤ ct - 2 * l := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith
  have hb' : s' ≤ ct' - 2 * l := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith
  by_contra hcon
  have hlt : s' - s < ct' - ct := by linarith
  have hkey : (s' - s) * (s' + s) = (ct' - ct) * (ct' + ct - 4 * l) := by
    linear_combination hs' - hs + hd' - hd
  rcases (add_nonneg hn' hn).eq_or_lt with hz | hpos
  · have hzz : (ct' - ct) * (ct' + ct - 4 * l) = 0 := by
      rw [← hkey, ← hz, mul_zero]
    nlinarith
  · have h1 : (s' - s) * (s' + s) < (ct' - ct) * (s' + s) := mul_lt_mul_of_pos_right hlt hpos
    have h2 : (ct' - ct) * (s' + s) ≤ (ct' - ct) * (ct' + ct - 4 * l) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-! ### The function `λ_v` -/

/-- `λ_v(c) = λ(c)/d`, where `λ` is taken with `1 − a` replaced by `rd`. -/
theorem lambdaV_eq_lambdaU_div (d r c : ℝ) : lambdaV d r c = lambdaU (1 - r * d) c / d := by
  have h : c ^ 2 - 4 * (1 - (1 - r * d)) = c ^ 2 - 4 * r * d := by ring
  unfold lambdaV lambdaU
  rw [h]
  ring

/-- `λ_v(c) ≤ √(r/d)` for `c ≥ 2√(rd)`. -/
theorem lambdaV_le_sqrt {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hc : 2 * Real.sqrt (r * d) ≤ c) :
    lambdaV d r c ≤ Real.sqrt (r / d) := by
  have hrd : 0 ≤ r * d := mul_nonneg hr hd.le
  have h1 : 1 - (1 - r * d) = r * d := by ring
  have h := lambdaU_le_sqrt (a := 1 - r * d) (c := c) (by linarith) (by rwa [h1])
  rw [h1] at h
  rw [lambdaV_eq_lambdaU_div, div_le_iff₀ hd]
  refine h.trans (le_of_eq ?_)
  have h2 : r * d = r / d * d ^ 2 := by
    field_simp
  rw [h2, Real.sqrt_mul' _ (sq_nonneg d), Real.sqrt_sq hd.le]

/-- `λ_v(2√(rd)) = √(r/d)`. -/
theorem lambdaV_critical {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    lambdaV d r (2 * Real.sqrt (r * d)) = Real.sqrt (r / d) := by
  have hrd : 0 ≤ r * d := mul_nonneg hr hd.le
  have h1 : 1 - (1 - r * d) = r * d := by ring
  have h := lambdaU_critical (a := 1 - r * d) (by linarith)
  rw [h1] at h
  rw [lambdaV_eq_lambdaU_div, h, div_eq_iff hd.ne']
  have h2 : r * d = r / d * d ^ 2 := by
    field_simp
  rw [h2, Real.sqrt_mul' _ (sq_nonneg d), Real.sqrt_sq hd.le]

/-- `λ_v` is strictly decreasing on `[2√(rd), +∞)`. -/
theorem lambdaV_strictAntiOn {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    StrictAntiOn (lambdaV d r) (Set.Ici (2 * Real.sqrt (r * d))) := by
  have h1 : 1 - (1 - r * d) = r * d := by ring
  have h := lambdaU_strictAntiOn (a := 1 - r * d) (by nlinarith)
  rw [h1] at h
  intro c hc c' hc' hlt
  rw [lambdaV_eq_lambdaU_div, lambdaV_eq_lambdaU_div]
  exact div_lt_div_of_pos_right (h hc hc' hlt) hd

end GirardinLam.Internal

end
