/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ReactionDiffusionLib.Papers.GirardinLam.LambdaV

/-!
# The function `β_{c,B,η}` of §4.1.9

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.1.9: "For all `c > 2√(rd)`, `η ∈ (0, √(c² − 4rd)/d)` and `B > 0`,
`β_{c,B,η}` denotes
`ξ ↦ max(0, e^{−λ_v(c)(ξ + ξ_β)} − K_β e^{−(λ_v(c) + η)(ξ + ξ_β)})`, where the constants
`K_β = r(1 + bB)/(η(√(c² − 4rd) − dη))` and `ξ_β = ln K_β / η` are fixed so that `β_{c,B,η}` is
positive in `(0, +∞)` and null elsewhere", and Lemma 4.8: "For all `c > 2√(rd)`,
`η ∈ (0, min(λ_v(c), √(c² − 4rd)/d))` and `B > 0`, `β_{c,B,η}` satisfies, for all `σ ≥ η`,
`−dβ'' − cβ' ≤ rβ(1 − β − bB e^{−σ(ξ + ξ_β)})` in `ℝ ∖ {0}`."

## Main definitions

* `GirardinLam.Internal.betaExp`: the smooth function inside the `max`.
* `GirardinLam.Internal.betaSub`: the function `β_{c,B,η}`.

## Main statements

* `betaExp_eq`: `betaExp ξ = e^{−λ_v(c)(ξ + ξ_β)}(1 − e^{−ηξ})`.
* `betaExp_pos_iff`, `betaSub_of_nonneg`, `betaSub_of_nonpos`.
* `betaExp_sub`: Lemma 4.8 on `(0, +∞)` (on `(−∞, 0)` the function is `0`).
-/

@[expose] public section

namespace GirardinLam.Internal

open Real

/-- The constant `K_β = r(1 + bB)/(η(√(c² − 4rd) − dη))`. -/
noncomputable def betaK (d r b c B η : ℝ) : ℝ :=
  r * (1 + b * B) / (η * (Real.sqrt (c ^ 2 - 4 * r * d) - d * η))

/-- The shift `ξ_β = ln K_β / η`. -/
noncomputable def betaShift (d r b c B η : ℝ) : ℝ :=
  Real.log (betaK d r b c B η) / η

/-- The function `e^{−λ_v(c)(ξ + ξ_β)} − K_β e^{−(λ_v(c) + η)(ξ + ξ_β)}`. -/
noncomputable def betaExp (d r b c B η ξ : ℝ) : ℝ :=
  Real.exp (-(lambdaV d r c * (ξ + betaShift d r b c B η))) -
    betaK d r b c B η * Real.exp (-((lambdaV d r c + η) * (ξ + betaShift d r b c B η)))

/-- The derivative of `betaExp`. -/
noncomputable def betaExpDeriv (d r b c B η ξ : ℝ) : ℝ :=
  -(lambdaV d r c * Real.exp (-(lambdaV d r c * (ξ + betaShift d r b c B η)))) +
    betaK d r b c B η * (lambdaV d r c + η) *
      Real.exp (-((lambdaV d r c + η) * (ξ + betaShift d r b c B η)))

/-- The second derivative of `betaExp`. -/
noncomputable def betaExpDeriv2 (d r b c B η ξ : ℝ) : ℝ :=
  lambdaV d r c ^ 2 * Real.exp (-(lambdaV d r c * (ξ + betaShift d r b c B η))) -
    betaK d r b c B η * (lambdaV d r c + η) ^ 2 *
      Real.exp (-((lambdaV d r c + η) * (ξ + betaShift d r b c B η)))

/-- **The function `β_{c,B,η}`** of §4.1.9. -/
noncomputable def betaSub (d r b c B η ξ : ℝ) : ℝ :=
  max 0 (betaExp d r b c B η ξ)

variable {d r b c B η : ℝ}

/-- `2dλ_v(c) = c − √(c² − 4rd)`. -/
theorem two_mul_lambdaV (hd : 0 < d) :
    2 * d * lambdaV d r c = c - Real.sqrt (c ^ 2 - 4 * r * d) := by
  unfold lambdaV
  field_simp

/-- `λ_v(c)` is a root of `dλ² − cλ + r = 0` for `c ≥ 2√(rd)` (here: `4rd ≤ c²`). -/
theorem lambdaV_char (hd : 0 < d) (hc : 4 * r * d ≤ c ^ 2) :
    d * lambdaV d r c ^ 2 - c * lambdaV d r c + r = 0 := by
  have hs : Real.sqrt (c ^ 2 - 4 * r * d) ^ 2 = c ^ 2 - 4 * r * d :=
    Real.sq_sqrt (by linarith)
  unfold lambdaV
  set s := Real.sqrt (c ^ 2 - 4 * r * d)
  field_simp
  linear_combination hs

theorem sqrt_lt_of_pos (hd : 0 < d) (hr : 0 < r) (hc0 : 0 < c) :
    Real.sqrt (c ^ 2 - 4 * r * d) < c := by
  have h : 0 < r * d := by positivity
  rw [Real.sqrt_lt' hc0]
  linarith

theorem lambdaV_pos (hd : 0 < d) (hr : 0 < r) (hc0 : 0 < c) : 0 < lambdaV d r c := by
  have := sqrt_lt_of_pos (r := r) hd hr hc0
  exact div_pos (by linarith) (by positivity)

/-- `λ_v(c) √(c² − 4rd) < r`. -/
theorem lambdaV_mul_sqrt_lt (hd : 0 < d) (hr : 0 < r) (hc0 : 0 < c)
    (hc : 4 * r * d ≤ c ^ 2) : lambdaV d r c * Real.sqrt (c ^ 2 - 4 * r * d) < r := by
  have hs : Real.sqrt (c ^ 2 - 4 * r * d) ^ 2 = c ^ 2 - 4 * r * d :=
    Real.sq_sqrt (by linarith)
  have hlt := sqrt_lt_of_pos (r := r) hd hr hc0
  have h0 : 0 ≤ Real.sqrt (c ^ 2 - 4 * r * d) := Real.sqrt_nonneg _
  have h2 := two_mul_lambdaV (r := r) (c := c) hd
  have : 2 * d * (lambdaV d r c * Real.sqrt (c ^ 2 - 4 * r * d)) < 2 * d * r := by
    have e : 2 * d * (lambdaV d r c * Real.sqrt (c ^ 2 - 4 * r * d)) =
        (c - Real.sqrt (c ^ 2 - 4 * r * d)) * Real.sqrt (c ^ 2 - 4 * r * d) := by
      rw [← h2]; ring
    rw [e]
    nlinarith
  exact lt_of_mul_lt_mul_left this (by positivity)

/-- `K_β > 1` when `0 < η < min(λ_v(c), √(c² − 4rd)/d)`. -/
theorem one_lt_betaK (hd : 0 < d) (hr : 0 < r) (hb : 0 ≤ b) (hB : 0 ≤ B) (hc0 : 0 < c)
    (hc : 4 * r * d ≤ c ^ 2) (hη : 0 < η) (hηl : η ≤ lambdaV d r c)
    (hηs : d * η < Real.sqrt (c ^ 2 - 4 * r * d)) : 1 < betaK d r b c B η := by
  have hden : 0 < η * (Real.sqrt (c ^ 2 - 4 * r * d) - d * η) :=
    mul_pos hη (by linarith)
  unfold betaK
  rw [one_lt_div hden]
  have h1 := lambdaV_mul_sqrt_lt hd hr hc0 hc
  have h0 : 0 ≤ Real.sqrt (c ^ 2 - 4 * r * d) := Real.sqrt_nonneg _
  have hbB : 0 ≤ b * B := mul_nonneg hb hB
  nlinarith [mul_pos hd hη, mul_pos hη hη]

theorem betaShift_pos (hη : 0 < η) (hK : 1 < betaK d r b c B η) :
    0 < betaShift d r b c B η :=
  div_pos (Real.log_pos hK) hη

/-- `betaExp ξ = e^{−λ_v(c)(ξ + ξ_β)}(1 − e^{−ηξ})`. -/
theorem betaExp_eq (hη : 0 < η) (hK : 0 < betaK d r b c B η) (ξ : ℝ) :
    betaExp d r b c B η ξ =
      Real.exp (-(lambdaV d r c * (ξ + betaShift d r b c B η))) *
        (1 - Real.exp (-(η * ξ))) := by
  have e : -((lambdaV d r c + η) * (ξ + betaShift d r b c B η)) =
      -(lambdaV d r c * (ξ + betaShift d r b c B η)) + -(η * ξ) +
        -Real.log (betaK d r b c B η) := by
    unfold betaShift
    field_simp
    ring
  unfold betaExp
  rw [e, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hK]
  field_simp

theorem betaExp_pos_iff (hη : 0 < η) (hK : 0 < betaK d r b c B η) {ξ : ℝ} :
    0 < betaExp d r b c B η ξ ↔ 0 < ξ := by
  rw [betaExp_eq hη hK, mul_pos_iff_of_pos_left (Real.exp_pos _), sub_pos,
    ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero, mul_pos_iff_of_pos_left hη]

theorem betaExp_le (hη : 0 < η) (hK : 0 < betaK d r b c B η) (ξ : ℝ) :
    betaExp d r b c B η ξ ≤ Real.exp (-(lambdaV d r c * (ξ + betaShift d r b c B η))) := by
  rw [betaExp_eq hη hK]
  have h1 := Real.exp_pos (-(lambdaV d r c * (ξ + betaShift d r b c B η)))
  have h2 := Real.exp_pos (-(η * ξ))
  nlinarith

theorem betaSub_of_nonneg (hη : 0 < η) (hK : 0 < betaK d r b c B η) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    betaSub d r b c B η ξ = betaExp d r b c B η ξ := by
  rcases hξ.eq_or_lt with rfl | h
  · have : betaExp d r b c B η 0 = 0 := by rw [betaExp_eq hη hK]; simp
    simp [betaSub, this]
  · exact max_eq_right ((betaExp_pos_iff hη hK).mpr h).le

theorem betaSub_of_nonpos (hη : 0 < η) (hK : 0 < betaK d r b c B η) {ξ : ℝ} (hξ : ξ ≤ 0) :
    betaSub d r b c B η ξ = 0 := by
  refine max_eq_left ?_
  by_contra h
  exact absurd ((betaExp_pos_iff hη hK).mp (not_le.mp h)) (not_lt.mpr hξ)

/-- "`β_{c,B,η}` is positive in `(0, +∞)` and null elsewhere" (§4.1.9). -/
theorem betaSub_pos_iff (hη : 0 < η) (hK : 0 < betaK d r b c B η) {ξ : ℝ} :
    0 < betaSub d r b c B η ξ ↔ 0 < ξ := by
  rcases le_or_gt ξ 0 with h | h
  · rw [betaSub_of_nonpos hη hK h]
    exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (not_lt.mpr h)⟩
  · rw [betaSub_of_nonneg hη hK h.le, betaExp_pos_iff hη hK]

theorem betaSub_le (hη : 0 < η) (hK : 0 < betaK d r b c B η) (ξ : ℝ) :
    betaSub d r b c B η ξ ≤ Real.exp (-(lambdaV d r c * (ξ + betaShift d r b c B η))) :=
  max_le (Real.exp_pos _).le (betaExp_le hη hK ξ)

theorem hasDerivAt_betaExp (ξ : ℝ) :
    HasDerivAt (betaExp d r b c B η) (betaExpDeriv d r b c B η ξ) ξ := by
  have h1 : HasDerivAt (fun ξ : ℝ => ξ + betaShift d r b c B η) 1 ξ :=
    (hasDerivAt_id ξ).add_const _
  have hp := ((h1.const_mul (lambdaV d r c)).neg).exp
  have hn := (((h1.const_mul (lambdaV d r c + η)).neg).exp).const_mul (betaK d r b c B η)
  exact (hp.sub hn).congr_deriv (by unfold betaExpDeriv; simp only [Pi.neg_apply]; ring)

theorem hasDerivAt_betaExpDeriv (ξ : ℝ) :
    HasDerivAt (betaExpDeriv d r b c B η) (betaExpDeriv2 d r b c B η ξ) ξ := by
  have h1 : HasDerivAt (fun ξ : ℝ => ξ + betaShift d r b c B η) 1 ξ :=
    (hasDerivAt_id ξ).add_const _
  have hp := ((((h1.const_mul (lambdaV d r c)).neg).exp).const_mul (lambdaV d r c)).neg
  have hn := (((h1.const_mul (lambdaV d r c + η)).neg).exp).const_mul
    (betaK d r b c B η * (lambdaV d r c + η))
  exact (hp.add hn).congr_deriv (by unfold betaExpDeriv2; simp only [Pi.neg_apply]; ring)

/-- The slope at the kink `ξ = 0` is positive: `betaExp'(0) = η e^{−λ_v(c) ξ_β}`. -/
theorem betaExpDeriv_zero (hη : 0 < η) (hK : 0 < betaK d r b c B η) :
    betaExpDeriv d r b c B η 0 = η * Real.exp (-(lambdaV d r c * betaShift d r b c B η)) := by
  have e : -((lambdaV d r c + η) * (0 + betaShift d r b c B η)) =
      -(lambdaV d r c * betaShift d r b c B η) + -Real.log (betaK d r b c B η) := by
    unfold betaShift
    field_simp
    ring
  unfold betaExpDeriv
  rw [e, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hK, zero_add]
  field_simp
  ring

/-- **Lemma 4.8** on `(0, +∞)`: for all `σ ≥ η`,
`−dβ'' − cβ' ≤ rβ(1 − β − bB e^{−σ(ξ + ξ_β)})`. -/
theorem betaExp_sub (hd : 0 < d) (hr : 0 < r) (hb : 0 ≤ b) (hB : 0 ≤ B) (hc0 : 0 < c)
    (hc : 4 * r * d ≤ c ^ 2) (hη : 0 < η) (hηl : η ≤ lambdaV d r c)
    (hηs : d * η < Real.sqrt (c ^ 2 - 4 * r * d)) {σ : ℝ} (hσ : η ≤ σ) {ξ : ℝ} (hξ : 0 < ξ) :
    -(d * betaExpDeriv2 d r b c B η ξ) - c * betaExpDeriv d r b c B η ξ ≤
      r * betaExp d r b c B η ξ * (1 - betaExp d r b c B η ξ -
        b * B * Real.exp (-(σ * (ξ + betaShift d r b c B η)))) := by
  have hK1 := one_lt_betaK hd hr hb hB hc0 hc hη hηl hηs
  have hK : 0 < betaK d r b c B η := zero_lt_one.trans hK1
  have hsh := betaShift_pos hη hK1
  set y := ξ + betaShift d r b c B η with hy
  have hy0 : 0 < y := by positivity
  set lam := lambdaV d r c with hlam
  set e1 := Real.exp (-(lam * y)) with he1
  set e2 := Real.exp (-((lam + η) * y)) with he2
  set K := betaK d r b c B η with hKdef
  set s := Real.sqrt (c ^ 2 - 4 * r * d) with hs
  have hchar : d * lam ^ 2 - c * lam + r = 0 := lambdaV_char hd hc
  have h2l : 2 * d * lam = c - s := two_mul_lambdaV hd
  have hKe : K * (η * (s - d * η)) = r * (1 + b * B) := by
    have hden : η * (s - d * η) ≠ 0 := (mul_pos hη (by linarith)).ne'
    have hKs : K = r * (1 + b * B) / (η * (s - d * η)) := rfl
    rw [hKs, div_mul_cancel₀ _ hden]
  have hE : betaExp d r b c B η ξ = e1 - K * e2 := rfl
  have hE0 : 0 < e1 - K * e2 := by rw [← hE]; exact (betaExp_pos_iff hη hK).mpr hξ
  have he1pos : 0 < e1 := Real.exp_pos _
  have he2pos : 0 < e2 := Real.exp_pos _
  have he2eq : e2 = e1 * Real.exp (-(η * y)) := by
    rw [he1, he2, ← Real.exp_add]; congr 1; ring
  have hq1 : e1 ≤ Real.exp (-(η * y)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hq2 : Real.exp (-(σ * y)) ≤ Real.exp (-(η * y)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hq0 : 0 < Real.exp (-(η * y)) := Real.exp_pos _
  -- left-hand side: `r E − r(1 + bB) e2`
  have hL : -(d * betaExpDeriv2 d r b c B η ξ) - c * betaExpDeriv d r b c B η ξ =
      r * (e1 - K * e2) - r * (1 + b * B) * e2 := by
    unfold betaExpDeriv2 betaExpDeriv
    rw [← hy, ← hlam, ← he1, ← he2, ← hKdef, ← hKe]
    linear_combination (-e1 + K * e2) * hchar + (K * e2 * η) * h2l
  rw [hL, hE]
  have hbB : 0 ≤ b * B := mul_nonneg hb hB
  -- `E (E + bB e^{−σy}) ≤ (1 + bB) e2`
  have key : (e1 - K * e2) * ((e1 - K * e2) + b * B * Real.exp (-(σ * y))) ≤
      (1 + b * B) * e2 := by
    have hKe2 : 0 < K * e2 := mul_pos hK he2pos
    have h1 : (e1 - K * e2) + b * B * Real.exp (-(σ * y)) ≤
        (1 + b * B) * Real.exp (-(η * y)) := by nlinarith
    calc (e1 - K * e2) * ((e1 - K * e2) + b * B * Real.exp (-(σ * y)))
        ≤ e1 * ((1 + b * B) * Real.exp (-(η * y))) := by
          refine mul_le_mul (by linarith) h1 ?_ he1pos.le
          have : 0 ≤ Real.exp (-(σ * y)) := (Real.exp_pos _).le
          nlinarith
      _ = (1 + b * B) * e2 := by rw [he2eq]; ring
  nlinarith

end GirardinLam.Internal

end
