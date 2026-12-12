/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSubsolution

/-!
# A supersolution for the construction of faster waves: the right block

Let `(U₀, W₀)` be a wave of the cooperative system with coefficient `b` at speed `c₀ < c`, and
let `0 < λ < Λ` be the roots of `s² − cs + (1 − a)`. The supersolution for the wave at speed `c`
is built from the right block `Φ^R = (U₀ + ηζ, W₀ + ηϑ)`, where

* `ζ = e^{−λξ} + e^{−(λ+ν')ξ}` (`rightBlockU`), with `ζ'' + cζ' + (1−a)ζ = −π e^{−(λ+ν')ξ}`,
  `π = ν'(Λ − λ − ν')` (`rightBlockU_ode`);
* `ϑ = K e^{−νξ}` (`rightBlockW`), with `dϑ'' + cϑ' = −(cν − dν²)ϑ` (`rightBlockW_ode`).

`residualU_eq` and `residualW_eq` are the identities for the two components of the residual of
`Φ^R`. The pointwise estimates `residualU_nonpos_right`, `residualW_nonpos_right` (right region) and
`residualU_nonpos_mid`, `residualW_nonpos_mid` (middle region) are the `Φ^R`-parts of the
supersolution inequalities.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-! ### The profiles `ζ` and `ϑ` -/

/-- `ζ = e^{−λξ} + e^{−(λ+ν')ξ}`. -/
@[expose] noncomputable def rightBlockU (lam ν' ξ : ℝ) : ℝ :=
  Real.exp (-(lam * ξ)) + Real.exp (-((lam + ν') * ξ))

@[expose] noncomputable def rightBlockU' (lam ν' ξ : ℝ) : ℝ :=
  -lam * Real.exp (-(lam * ξ)) + -(lam + ν') * Real.exp (-((lam + ν') * ξ))

@[expose] noncomputable def rightBlockU'' (lam ν' ξ : ℝ) : ℝ :=
  lam ^ 2 * Real.exp (-(lam * ξ)) + (lam + ν') ^ 2 * Real.exp (-((lam + ν') * ξ))

theorem hasDerivAt_rightBlockU (lam ν' ξ : ℝ) :
    HasDerivAt (rightBlockU lam ν') (rightBlockU' lam ν' ξ) ξ :=
  (hasDerivAt_expNeg lam ξ).add (hasDerivAt_expNeg (lam + ν') ξ)

theorem hasDerivAt_rightBlockU' (lam ν' ξ : ℝ) :
    HasDerivAt (rightBlockU' lam ν') (rightBlockU'' lam ν' ξ) ξ := by
  have h := ((hasDerivAt_expNeg lam ξ).const_mul (-lam)).add
    ((hasDerivAt_expNeg (lam + ν') ξ).const_mul (-(lam + ν')))
  exact h.congr_deriv (by unfold rightBlockU''; ring)

/-- `ϑ = K e^{−νξ}`. -/
@[expose] noncomputable def rightBlockW (K ν ξ : ℝ) : ℝ := K * Real.exp (-(ν * ξ))

@[expose] noncomputable def rightBlockW' (K ν ξ : ℝ) : ℝ := K * (-ν * Real.exp (-(ν * ξ)))

@[expose] noncomputable def rightBlockW'' (K ν ξ : ℝ) : ℝ := K * (ν ^ 2 * Real.exp (-(ν * ξ)))

theorem hasDerivAt_rightBlockW (K ν ξ : ℝ) : HasDerivAt (rightBlockW K ν) (rightBlockW' K ν ξ) ξ :=
  (hasDerivAt_expNeg ν ξ).const_mul K

theorem hasDerivAt_rightBlockW' (K ν ξ : ℝ) : HasDerivAt (rightBlockW' K ν)
    (rightBlockW'' K ν ξ) ξ := by
  have h := ((hasDerivAt_expNeg ν ξ).const_mul (-ν)).const_mul K
  exact h.congr_deriv (by unfold rightBlockW''; ring)

theorem rightBlockU_pos (lam ν' ξ : ℝ) : 0 < rightBlockU lam ν' ξ :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem rightBlockU'_neg {lam ν' : ℝ} (hlam : 0 < lam) (hν' : 0 ≤ ν') (ξ : ℝ) :
    rightBlockU' lam ν' ξ < 0 := by
  unfold rightBlockU'
  have h1 := Real.exp_pos (-(lam * ξ))
  have h2 := Real.exp_pos (-((lam + ν') * ξ))
  nlinarith [mul_pos hlam h1, mul_nonneg (add_nonneg hlam.le hν') h2.le]

theorem rightBlockW'_nonpos {K ν : ℝ} (hK : 0 ≤ K) (hν : 0 ≤ ν)
    (ξ : ℝ) : rightBlockW' K ν ξ ≤ 0 := by
  unfold rightBlockW'
  have := Real.exp_pos (-(ν * ξ))
  nlinarith [mul_nonneg hK (mul_nonneg hν this.le)]

theorem antitone_expNeg {s : ℝ} (hs : 0 ≤ s) : Antitone fun ξ : ℝ => Real.exp (-(s * ξ)) :=
  fun _ _ h => Real.exp_le_exp.2 (by nlinarith)

theorem antitone_rightBlockU {lam ν' : ℝ} (hlam : 0 ≤ lam) (hν' : 0 ≤ ν') :
    Antitone (rightBlockU lam ν') :=
  fun _ _ h => add_le_add (antitone_expNeg hlam h) (antitone_expNeg (by linarith) h)

theorem antitone_rightBlockW {K ν : ℝ} (hK : 0 ≤ K) (hν : 0 ≤ ν) : Antitone (rightBlockW K ν) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (antitone_expNeg hν h) hK

/-- `e^{−sξ} ≤ 1` for `s, ξ ≥ 0`. -/
theorem expNeg_le_one {s ξ : ℝ} (hs : 0 ≤ s) (hξ : 0 ≤ ξ) : Real.exp (-(s * ξ)) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith)

/-- `e^{−sξ} ≤ e^{−tξ}` for `t ≤ s` and `ξ ≥ 0`. -/
theorem expNeg_le_expNeg {s t ξ : ℝ} (hts : t ≤ s) (hξ : 0 ≤ ξ) :
    Real.exp (-(s * ξ)) ≤ Real.exp (-(t * ξ)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- `ζ ≤ 2e^{−λξ}` for `ξ ≥ 0`. -/
theorem rightBlockU_le_two {lam ν' ξ : ℝ} (hν' : 0 ≤ ν') (hξ : 0 ≤ ξ) :
    rightBlockU lam ν' ξ ≤ 2 * Real.exp (-(lam * ξ)) := by
  unfold rightBlockU
  linarith [expNeg_le_expNeg (s := lam + ν') (t := lam) (by linarith) hξ]

/-- `e^{−λξ} ≤ ζ`. -/
theorem expNeg_le_rightBlockU (lam ν' ξ : ℝ) : Real.exp (-(lam * ξ)) ≤ rightBlockU lam ν' ξ := by
  unfold rightBlockU; linarith [Real.exp_pos (-((lam + ν') * ξ))]

/-- **`Lζ = −π e^{−(λ+ν')ξ}`** with `π = ν'(Λ − λ − ν')`. -/
theorem rightBlockU_ode {a c lam Lam ν' : ℝ} (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a)
    (ξ : ℝ) :
    rightBlockU'' lam ν' ξ + c * rightBlockU' lam ν' ξ + (1 - a) * rightBlockU lam ν' ξ =
      -(ν' * (Lam - lam - ν')) * Real.exp (-((lam + ν') * ξ)) := by
  unfold rightBlockU rightBlockU' rightBlockU''
  set e1 := Real.exp (-(lam * ξ))
  set e2 := Real.exp (-((lam + ν') * ξ))
  linear_combination (lam * e1 + (lam + ν') * e2) * hsum - (e1 + e2) * hprod

/-- **`dϑ'' + cϑ' = −(cν − dν²)ϑ`.** -/
theorem rightBlockW_ode (d c K ν ξ : ℝ) :
    d * rightBlockW'' K ν ξ + c * rightBlockW' K ν ξ = -(c * ν - d * ν ^ 2) *
    rightBlockW K ν ξ := by
  unfold rightBlockW rightBlockW' rightBlockW''; ring

/-! ### The residual identities -/

/-- **Residual identity, first component.**
If `U₀'' + c₀U₀' + F₁(U₀, W₀) = 0` and `Ū = U₀ + ηz`, then
`Ū'' + cŪ' + F₁(Ū, W̄) = (c−c₀)U₀' + η(z'' + cz' + (1−a)z) − ηz(2U₀ + ηz)
  + a(ηzW̄ + U₀(W̄ − W₀))`. -/
theorem residualU_eq {a c c₀ η U0 U0' U0'' W0 z z' z'' Wb : ℝ}
    (h : U0'' + c₀ * U0' + lvF₁ a U0 W0 = 0) :
    (U0'' + η * z'') + c * (U0' + η * z') + lvF₁ a (U0 + η * z) Wb =
      (c - c₀) * U0' + η * (z'' + c * z' + (1 - a) * z) - η * z * (2 * U0 + η * z) +
        a * (η * z * Wb + U0 * (Wb - W0)) := by
  unfold lvF₁ at h ⊢
  linear_combination h

/-- **Residual identity, second component.**
If `dW₀'' + c₀W₀' + F₂^b(U₀, W₀) = 0` and `W̄ = W₀ + ηt`, then
`dW̄'' + cW̄' + F₂^β(Ū, W̄) = (c−c₀)W₀' + η(dt'' + ct') − rηt(βŪ + 1 − W̄ − W₀)
  + r(1 − W₀)(βŪ − bU₀)`. -/
theorem residualW_eq {d r b β c c₀ η W0 W0' W0'' U0 t t' t'' Ub : ℝ}
    (h : d * W0'' + c₀ * W0' + lvF₂ r b U0 W0 = 0) :
    d * (W0'' + η * t'') + c * (W0' + η * t') + lvF₂ r β Ub (W0 + η * t) =
      (c - c₀) * W0' + η * (d * t'' + c * t') -
        r * η * t * (β * Ub + 1 - (W0 + η * t) - W0) + r * (1 - W0) * (β * Ub - b * U0) := by
  unfold lvF₂ at h ⊢
  linear_combination h

/-! ### The right region -/

/-- **`E₁ ≤ 0` on the right region**. At a point `ξ ≥ 0` where `U₀' ≤ −s₁U₀` (right Riccati bound),
`W₀ ≤ M₀e^{−ν₀ξ}` (decay of `W₀`), `W̄ ≤ W₀ + ηKe^{−νξ}`, and with
`2aM₀e^{−(ν₀−ν')ξ} ≤ π/4`, `2aηK ≤ π/4`, `aηK ≤ (c−c₀)s₁`. -/
theorem residualU_nonpos_right {a c c₀ lam Lam ν' ν ν₀ s₁ M₀ K η ξ U0 U0' U0'' W0 Wb : ℝ}
    (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (ha : 0 ≤ a) (hcc : c₀ ≤ c)
    (hν' : 0 ≤ ν') (hν'ν : ν' ≤ ν) (hη : 0 ≤ η) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀)
    (hξ : 0 ≤ ξ) (heq : U0'' + c₀ * U0' + lvF₁ a U0 W0 = 0) (hU0 : 0 ≤ U0)
    (hU0' : U0' ≤ -(s₁ * U0)) (hW0 : W0 ≤ M₀ * Real.exp (-(ν₀ * ξ)))
    (hWb : Wb ≤ W0 + η * rightBlockW K ν ξ)
    (hc1 : 2 * a * M₀ * Real.exp (-((ν₀ - ν') * ξ)) ≤ ν' * (Lam - lam - ν') / 4)
    (hc2 : 2 * a * η * K ≤ ν' * (Lam - lam - ν') / 4) (hc3 : a * η * K ≤ (c - c₀) * s₁) :
    (U0'' + η * rightBlockU'' lam ν' ξ) + c * (U0' + η * rightBlockU' lam ν' ξ) +
      lvF₁ a (U0 + η * rightBlockU lam ν' ξ) Wb ≤ 0 := by
  rw [residualU_eq heq, rightBlockU_ode hsum hprod]
  set π := ν' * (Lam - lam - ν')
  set z := rightBlockU lam ν' ξ
  set e1 := Real.exp (-(lam * ξ))
  set e2 := Real.exp (-((lam + ν') * ξ))
  set eν := Real.exp (-(ν * ξ))
  set eν₀ := Real.exp (-(ν₀ * ξ))
  have hz0 : 0 ≤ z := (rightBlockU_pos _ _ _).le
  have hz2 : z ≤ 2 * e1 := rightBlockU_le_two hν' hξ
  have he2 : 0 < e2 := Real.exp_pos _
  have heν1 : eν ≤ 1 := expNeg_le_one (by linarith) hξ
  have heν0 : 0 < eν := Real.exp_pos _
  -- `e^{−λξ}e^{−ν₀ξ} = e₂ e^{−(ν₀−ν')ξ}` and `e^{−λξ}e^{−νξ} ≤ e₂`
  have hx1 : e1 * eν₀ = e2 * Real.exp (-((ν₀ - ν') * ξ)) := by
    simp only [e1, e2, eν₀, ← Real.exp_add]; ring_nf
  have hx2 : e1 * eν ≤ e2 := by
    simp only [e1, e2, eν, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  -- the term `aηzW̄`
  have hD : a * (η * z * Wb) ≤ η * e2 * (π / 2) := by
    have h1 : Wb ≤ M₀ * eν₀ + η * K * eν := by
      have : rightBlockW K ν ξ = K * eν := rfl
      rw [this] at hWb; nlinarith
    have h2 : a * (η * z * Wb) ≤ a * η * (2 * e1) * (M₀ * eν₀ + η * K * eν) := by
      have hane : 0 ≤ a * η := mul_nonneg ha hη
      calc a * (η * z * Wb) = a * η * z * Wb := by ring
        _ ≤ a * η * z * (M₀ * eν₀ + η * K * eν) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hane hz0)
        _ ≤ a * η * (2 * e1) * (M₀ * eν₀ + η * K * eν) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz2 hane)
            positivity
    have h3 : a * η * (2 * e1) * (M₀ * eν₀ + η * K * eν) =
        η * (2 * a * M₀ * (e1 * eν₀)) + η * (2 * a * η * K) * (e1 * eν) := by ring
    have h4 : 2 * a * M₀ * (e1 * eν₀) ≤ e2 * (π / 4) := by
      rw [hx1]
      nlinarith
    have h5 : (2 * a * η * K) * (e1 * eν) ≤ (π / 4) * e2 := by
      have h0 : 0 ≤ 2 * a * η * K := by positivity
      calc (2 * a * η * K) * (e1 * eν) ≤ (2 * a * η * K) * e2 :=
            mul_le_mul_of_nonneg_left hx2 h0
        _ ≤ (π / 4) * e2 := mul_le_mul_of_nonneg_right hc2 he2.le
    have h6 := mul_le_mul_of_nonneg_left h4 hη
    have h7 := mul_le_mul_of_nonneg_left h5 hη
    have h8 : η * (2 * a * η * K) * (e1 * eν) = η * (2 * a * η * K * (e1 * eν)) := by ring
    have h9 : η * e2 * (π / 2) = η * (e2 * (π / 4)) + η * (π / 4 * e2) := by ring
    linarith
  -- the term `aU₀(W̄ − W₀)`
  have hE : a * (U0 * (Wb - W0)) ≤ -((c - c₀) * U0') := by
    have h1 : Wb - W0 ≤ η * K := by
      have : rightBlockW K ν ξ = K * eν := rfl
      rw [this] at hWb; nlinarith [mul_le_mul_of_nonneg_left heν1 (mul_nonneg hη hK)]
    have h2 : a * (U0 * (Wb - W0)) ≤ a * η * K * U0 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hU0)]
    have h3 : a * η * K * U0 ≤ (c - c₀) * s₁ * U0 := mul_le_mul_of_nonneg_right hc3 hU0
    nlinarith [mul_le_mul_of_nonneg_left hU0' (show 0 ≤ c - c₀ by linarith)]
  have hC : 0 ≤ η * z * (2 * U0 + η * z) := by positivity
  have hπ : 0 ≤ π := by
    have := hc2; have : 0 ≤ 2 * a * η * K := by positivity
    linarith
  have hP : 0 ≤ η * (π * e2) := mul_nonneg hη (mul_nonneg hπ he2.le)
  linarith

/-- **`E₂ ≤ 0` on the right region**. At a point `ξ ≥ 0` with `0 ≤ W₀ ≤ 1/4`,
`0 ≤ Ū ≤ U₀ + ηζ`, `U₀ ≤ C_U e^{−s₁ξ}`, and with `ηK ≤ 1/4`, `16β ≤ K`, `(β−b)C_U ≤ ηK/8`. -/
theorem residualW_nonpos_right {d r b β c c₀ lam ν' ν s₁ CU K η ξ U0 W0 W0' W0'' Ub : ℝ}
    (hr : 0 ≤ r) (hb : b ≤ β) (hβ : 0 ≤ β) (hcc : c₀ ≤ c) (hν : 0 ≤ ν) (hν' : 0 ≤ ν')
    (hνl : ν ≤ lam) (hνs : ν ≤ s₁) (hκ : 0 ≤ c * ν - d * ν ^ 2) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hξ : 0 ≤ ξ) (heq : d * W0'' + c₀ * W0' + lvF₂ r b U0 W0 = 0) (hW0' : W0' ≤ 0)
    (hW0 : 0 ≤ W0) (hW04 : W0 ≤ 1 / 4) (hU0 : 0 ≤ U0)
    (hU0b : U0 ≤ CU * Real.exp (-(s₁ * ξ))) (hUb0 : 0 ≤ Ub)
    (hUb : Ub ≤ U0 + η * rightBlockU lam ν' ξ) (hηK : η * K ≤ 1 / 4) (hKβ : 16 * β ≤ K)
    (hβb : (β - b) * CU ≤ η * K / 8) :
    d * (W0'' + η * rightBlockW'' K ν ξ) + c * (W0' + η * rightBlockW' K ν ξ) +
      lvF₂ r β Ub (W0 + η * rightBlockW K ν ξ) ≤ 0 := by
  rw [residualW_eq heq]
  have hL := rightBlockW_ode d c K ν ξ
  set θ := rightBlockW K ν ξ
  set eν := Real.exp (-(ν * ξ))
  have hθ : θ = K * eν := rfl
  have heν0 : 0 < eν := Real.exp_pos _
  have heν1 : eν ≤ 1 := expNeg_le_one hν hξ
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθK : θ ≤ K := by rw [hθ]; simpa using mul_le_mul_of_nonneg_left heν1 hK
  -- the `ϑ`-terms
  have h1 : η * (d * rightBlockW'' K ν ξ + c * rightBlockW' K ν ξ) ≤ 0 := by
    rw [hL]
    have := mul_nonneg hη (mul_nonneg hκ hθ0)
    have e : η * (-(c * ν - d * ν ^ 2) * θ) = -(η * ((c * ν - d * ν ^ 2) * θ)) := by ring
    rw [e]; linarith
  have hηθ : η * θ ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left hθK hη) hηK
  have hbr : 1 / 4 ≤ β * Ub + 1 - (W0 + η * θ) - W0 := by
    have := mul_nonneg hβ hUb0
    linarith
  -- the coupling term
  have hβb0 : 0 ≤ β - b := by linarith
  have hCU : 0 ≤ CU := by
    by_contra h
    rw [not_le] at h
    have := mul_neg_of_neg_of_pos h (Real.exp_pos (-(s₁ * ξ)))
    linarith
  have ha : (β - b) * U0 ≤ η * K / 8 * eν := by
    have hes : Real.exp (-(s₁ * ξ)) ≤ eν := expNeg_le_expNeg hνs hξ
    calc (β - b) * U0 ≤ (β - b) * (CU * Real.exp (-(s₁ * ξ))) :=
          mul_le_mul_of_nonneg_left hU0b hβb0
      _ ≤ (β - b) * (CU * eν) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hes hCU) hβb0
      _ = ((β - b) * CU) * eν := by ring
      _ ≤ η * K / 8 * eν := mul_le_mul_of_nonneg_right hβb heν0.le
  have hb' : β * (η * rightBlockU lam ν' ξ) ≤ η * K / 8 * eν := by
    have hz := rightBlockU_le_two (lam := lam) hν' hξ
    have hel : Real.exp (-(lam * ξ)) ≤ eν := expNeg_le_expNeg hνl hξ
    have h2e : rightBlockU lam ν' ξ ≤ 2 * eν := hz.trans (by linarith)
    calc β * (η * rightBlockU lam ν' ξ) = η * (β * rightBlockU lam ν' ξ) := by ring
      _ ≤ η * (β * (2 * eν)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2e hβ) hη
      _ = η * (2 * β) * eν := by ring
      _ ≤ η * (K / 8) * eν := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη)
            heν0.le
      _ = η * K / 8 * eν := by ring
  have hY : β * Ub - b * U0 ≤ η * θ / 4 := by
    have h4 : β * Ub ≤ β * (U0 + η * rightBlockU lam ν' ξ) := mul_le_mul_of_nonneg_left hUb hβ
    have e1 : β * (U0 + η * rightBlockU lam ν' ξ) - b * U0 =
        (β - b) * U0 + β * (η * rightBlockU lam ν' ξ) := by ring
    have e2 : η * θ / 4 = η * K / 8 * eν + η * K / 8 * eν := by rw [hθ]; ring
    linarith
  have hY0 : 0 ≤ η * θ / 4 := by positivity
  have h3 : r * (1 - W0) * (β * Ub - b * U0) ≤ r * (η * θ / 4) := by
    have h1W : 0 ≤ 1 - W0 := by linarith
    have h1W' : 1 - W0 ≤ 1 := by linarith
    have : (1 - W0) * (β * Ub - b * U0) ≤ η * θ / 4 :=
      calc (1 - W0) * (β * Ub - b * U0) ≤ (1 - W0) * (η * θ / 4) :=
            mul_le_mul_of_nonneg_left hY h1W
        _ ≤ 1 * (η * θ / 4) := mul_le_mul_of_nonneg_right h1W' hY0
        _ = η * θ / 4 := one_mul _
    calc r * (1 - W0) * (β * Ub - b * U0) = r * ((1 - W0) * (β * Ub - b * U0)) := by ring
      _ ≤ r * (η * θ / 4) := mul_le_mul_of_nonneg_left this hr
  have h2 : r * η * θ * (1 / 4) ≤ r * η * θ * (β * Ub + 1 - (W0 + η * θ) - W0) :=
    mul_le_mul_of_nonneg_left hbr (by positivity)
  have h0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c - c₀ by linarith) hW0'
  have e3 : r * (η * θ / 4) = r * η * θ * (1 / 4) := by ring
  linarith

/-! ### The middle region -/

/-- **`E₁ ≤ 0` on the middle region**, `Φ^R` active in `U`: with `U₀' ≤ −m₁`, `0 ≤ U₀ ≤ 1`,
`W̄ ≤ 1`, `W̄ − W₀ ≤ ηΘ`, `ζ ≤ Z` and `aη(Z + Θ) ≤ (c−c₀)m₁`. -/
theorem residualU_nonpos_mid {a c c₀ lam Lam ν' m₁ Z Θ η ξ U0 U0' U0'' W0 Wb : ℝ}
    (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (ha : 0 ≤ a) (hcc : c₀ ≤ c)
    (hπ : 0 ≤ ν' * (Lam - lam - ν')) (hη : 0 ≤ η)
    (heq : U0'' + c₀ * U0' + lvF₁ a U0 W0 = 0) (hU0 : 0 ≤ U0) (hU01 : U0 ≤ 1)
    (hU0' : U0' ≤ -m₁) (hWb1 : Wb ≤ 1) (hWbW : Wb - W0 ≤ η * Θ) (hΘ0 : 0 ≤ Θ)
    (hZ : rightBlockU lam ν' ξ ≤ Z)
    (hc : a * η * (Z + Θ) ≤ (c - c₀) * m₁) :
    (U0'' + η * rightBlockU'' lam ν' ξ) + c * (U0' + η * rightBlockU' lam ν' ξ) +
      lvF₁ a (U0 + η * rightBlockU lam ν' ξ) Wb ≤ 0 := by
  rw [residualU_eq heq, rightBlockU_ode hsum hprod]
  have hz0 := (rightBlockU_pos lam ν' ξ).le
  have he2 := (Real.exp_pos (-((lam + ν') * ξ))).le
  set z := rightBlockU lam ν' ξ
  have hZ0 : 0 ≤ Z := hz0.trans hZ
  have hD : a * (η * z * Wb) ≤ a * (η * Z) := by
    have : η * z * Wb ≤ η * Z := by
      have hηz : 0 ≤ η * z := mul_nonneg hη hz0
      rcases le_or_gt 0 Wb with hW | hW
      · calc η * z * Wb ≤ η * z * 1 := mul_le_mul_of_nonneg_left hWb1 hηz
          _ = η * z := mul_one _
          _ ≤ η * Z := mul_le_mul_of_nonneg_left hZ hη
      · have := mul_nonpos_of_nonneg_of_nonpos hηz hW.le
        have := mul_nonneg hη hZ0
        linarith
    exact mul_le_mul_of_nonneg_left this ha
  have hE : a * (U0 * (Wb - W0)) ≤ a * (η * Θ) := by
    have : U0 * (Wb - W0) ≤ η * Θ := by
      rcases le_or_gt 0 (Wb - W0) with hW | hW
      · calc U0 * (Wb - W0) ≤ 1 * (Wb - W0) := mul_le_mul_of_nonneg_right hU01 hW
          _ ≤ η * Θ := by linarith
      · have := mul_nonpos_of_nonneg_of_nonpos hU0 hW.le
        have := mul_nonneg hη hΘ0
        linarith
    exact mul_le_mul_of_nonneg_left this ha
  have hA : (c - c₀) * U0' ≤ (c - c₀) * -m₁ :=
    mul_le_mul_of_nonneg_left hU0' (show 0 ≤ c - c₀ by linarith)
  have hP := mul_nonneg hη (mul_nonneg hπ he2)
  have hC := mul_nonneg (mul_nonneg hη hz0) (show 0 ≤ 2 * U0 + η * z by positivity)
  have e : a * (η * Z) + a * (η * Θ) = a * η * (Z + Θ) := by ring
  linarith

/-- **`E₂ ≤ 0` on the middle region**, `Φ^R` active in `W`: with `W₀' ≤ −m₂`, `0 ≤ W₀ ≤ 1`,
`0 ≤ Ū ≤ U₀ + ηζ`, `W₀ + ηϑ ≤ 1`, `ϑ ≤ Θ`, `ζ ≤ Z`, `b ≤ β ≤ b₀`, `U₀ ≤ 1` and
`rη((b₀+1)Θ + b₀Z) + r(β − b) ≤ (c−c₀)m₂`. -/
theorem residualW_nonpos_mid {d r b β b₀ c c₀ lam ν' ν m₂ Z Θ K η ξ U0 W0 W0' W0'' Ub : ℝ}
    (hr : 0 ≤ r) (hb : b ≤ β) (hβ : 0 ≤ β) (hβ₀ : β ≤ b₀) (hcc : c₀ ≤ c)
    (hκ : 0 ≤ c * ν - d * ν ^ 2) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (heq : d * W0'' + c₀ * W0' + lvF₂ r b U0 W0 = 0) (hW0' : W0' ≤ -m₂)
    (hW0 : 0 ≤ W0) (hW01 : W0 ≤ 1) (hU01 : U0 ≤ 1) (hUb0 : 0 ≤ Ub)
    (hUb : Ub ≤ U0 + η * rightBlockU lam ν' ξ)
    (hWb1 : W0 + η * rightBlockW K ν ξ ≤ 1) (hΘ : rightBlockW K ν ξ ≤ Θ)
    (hZ : rightBlockU lam ν' ξ ≤ Z)
    (hc : r * η * ((b₀ + 1) * Θ + b₀ * Z) + r * (β - b) ≤ (c - c₀) * m₂) :
    d * (W0'' + η * rightBlockW'' K ν ξ) + c * (W0' + η * rightBlockW' K ν ξ) +
      lvF₂ r β Ub (W0 + η * rightBlockW K ν ξ) ≤ 0 := by
  rw [residualW_eq heq]
  have hL := rightBlockW_ode d c K ν ξ
  have hθ0 : 0 ≤ rightBlockW K ν ξ := mul_nonneg hK (Real.exp_pos _).le
  have hz0 := (rightBlockU_pos lam ν' ξ).le
  set θ := rightBlockW K ν ξ
  set z := rightBlockU lam ν' ξ
  have h1 : η * (d * rightBlockW'' K ν ξ + c * rightBlockW' K ν ξ) ≤ 0 := by
    rw [hL]
    have := mul_nonneg hη (mul_nonneg hκ hθ0)
    have e : η * (-(c * ν - d * ν ^ 2) * θ) = -(η * ((c * ν - d * ν ^ 2) * θ)) := by ring
    rw [e]; linarith
  -- `|βŪ + 1 − W̄ − W₀| ≤ b₀ + 1`
  have hηθ0 : 0 ≤ η * θ := mul_nonneg hη hθ0
  have hbr : -(b₀ + 1) ≤ β * Ub + 1 - (W0 + η * θ) - W0 := by
    have := mul_nonneg hβ hUb0
    linarith
  have hb₀ : 0 ≤ b₀ + 1 := by linarith
  have h2 : -(r * η * θ * (β * Ub + 1 - (W0 + η * θ) - W0)) ≤ r * η * Θ * (b₀ + 1) := by
    have hr0 : 0 ≤ r * η * θ := by positivity
    have h5 := mul_le_mul_of_nonneg_left hbr hr0
    have h3 : r * η * θ * (b₀ + 1) ≤ r * η * Θ * (b₀ + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ (mul_nonneg hr hη)) hb₀
    have e : r * η * θ * -(b₀ + 1) = -(r * η * θ * (b₀ + 1)) := by ring
    linarith
  -- `(1 − W₀)(βŪ − bU₀) ≤ (β − b) + b₀ηZ`
  have hβb0 : 0 ≤ β - b := by linarith
  have hZ0 : 0 ≤ η * Z := mul_nonneg hη (hz0.trans hZ)
  have hY : β * Ub - b * U0 ≤ (β - b) + b₀ * (η * Z) := by
    have h4 : β * Ub ≤ β * (U0 + η * z) := mul_le_mul_of_nonneg_left hUb hβ
    have h5 : β * (η * z) ≤ b₀ * (η * Z) :=
      mul_le_mul hβ₀ (mul_le_mul_of_nonneg_left hZ hη) (mul_nonneg hη hz0) (by linarith)
    have h6 : (β - b) * U0 ≤ (β - b) * 1 := mul_le_mul_of_nonneg_left hU01 hβb0
    have e : β * (U0 + η * z) - b * U0 = (β - b) * U0 + β * (η * z) := by ring
    linarith
  have hY0 : 0 ≤ (β - b) + b₀ * (η * Z) := by
    have := mul_nonneg (show 0 ≤ b₀ by linarith) hZ0
    linarith
  have h3 : r * (1 - W0) * (β * Ub - b * U0) ≤ r * ((β - b) + b₀ * (η * Z)) := by
    have h1W : 0 ≤ 1 - W0 := by linarith
    have h1W' : 1 - W0 ≤ 1 := by linarith
    have : (1 - W0) * (β * Ub - b * U0) ≤ (β - b) + b₀ * (η * Z) :=
      calc (1 - W0) * (β * Ub - b * U0) ≤ (1 - W0) * ((β - b) + b₀ * (η * Z)) :=
            mul_le_mul_of_nonneg_left hY h1W
        _ ≤ 1 * ((β - b) + b₀ * (η * Z)) := mul_le_mul_of_nonneg_right h1W' hY0
        _ = (β - b) + b₀ * (η * Z) := one_mul _
    calc r * (1 - W0) * (β * Ub - b * U0) = r * ((1 - W0) * (β * Ub - b * U0)) := by ring
      _ ≤ r * ((β - b) + b₀ * (η * Z)) := mul_le_mul_of_nonneg_left this hr
  have hA : (c - c₀) * W0' ≤ (c - c₀) * -m₂ :=
    mul_le_mul_of_nonneg_left hW0' (show 0 ≤ c - c₀ by linarith)
  have e : r * η * ((b₀ + 1) * Θ + b₀ * Z) + r * (β - b) =
      r * η * Θ * (b₀ + 1) + r * ((β - b) + b₀ * (η * Z)) := by ring
  linarith

end ReactionDiffusionLib.LV

end
