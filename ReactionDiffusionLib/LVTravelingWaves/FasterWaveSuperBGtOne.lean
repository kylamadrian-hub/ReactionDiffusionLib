/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSuperRightBlock
public import ReactionDiffusionLib.Foundations.LinearODETools.AntitoneGlueChoices

/-!
# A supersolution for the construction of faster waves, case `b > 1`

`Ū = min(1, U₀ + ηζ)` and `W̄ = min(1, W₀ + ηϑ)`, written as `glue x_u 1 (U₀ + ηζ)` and
`glue x_w 1 (W₀ + ηϑ)` at the points where the right blocks cross `1`. The differential
inequalities are checked on three regions `(−∞, x_L]`, `[x_L, ξ₁]`, `[ξ₁, ∞)`:

* `residualU_nonpos_left_of_one_lt`, `residualW_nonpos_left_of_one_lt`: the left region (uses
  `U₀ → 1` and the left Riccati bound `V₀' ≥ μ V₀`);
* `residualU_nonpos_mid`, `residualW_nonpos_mid`, `residualU_nonpos_right`, `residualW_nonpos_right`
  (from `FasterWaveSuperRightBlock`).

`fasterWave_superU_of_one_lt` and `fasterWave_superW_of_one_lt` assemble the two components for
given constants.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-! ### The left region -/

/-- **`E₁ ≤ 0` on the left region** (`b > 1`), with `1 + a ≤ 2U₀`, `U₀ ≤ 1`, `W̄ ≤ 1`,
`W̄ ≤ W₀ + ηϑ` and `2aKe^{−νξ} ≤ e^{−λξ}`. -/
theorem residualU_nonpos_left_of_one_lt {a c c₀ lam Lam ν' ν K η ξ U0 U0' U0'' W0 Wb : ℝ}
    (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (ha : 0 ≤ a) (hcc : c₀ ≤ c)
    (hπ : 0 ≤ ν' * (Lam - lam - ν')) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (heq : U0'' + c₀ * U0' + lvF₁ a U0 W0 = 0) (hU0' : U0' ≤ 0) (hU01 : U0 ≤ 1)
    (hUa : 1 + a ≤ 2 * U0) (hWb1 : Wb ≤ 1) (hWbW : Wb ≤ W0 + η * rightBlockW K ν ξ)
    (hc : 2 * a * K * Real.exp (-(ν * ξ)) ≤ Real.exp (-(lam * ξ))) :
    (U0'' + η * rightBlockU'' lam ν' ξ) + c * (U0' + η * rightBlockU' lam ν' ξ) +
      lvF₁ a (U0 + η * rightBlockU lam ν' ξ) Wb ≤ 0 := by
  rw [residualU_eq heq, rightBlockU_ode hsum hprod]
  have hz0 := (rightBlockU_pos lam ν' ξ).le
  have hze := expNeg_le_rightBlockU lam ν' ξ
  have he2 := (Real.exp_pos (-((lam + ν') * ξ))).le
  set z := rightBlockU lam ν' ξ
  set θ := rightBlockW K ν ξ
  have hθ : θ = K * Real.exp (-(ν * ξ)) := rfl
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hηz : 0 ≤ η * z := mul_nonneg hη hz0
  have hA : (c - c₀) * U0' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hU0'
  have hP := mul_nonneg hη (mul_nonneg hπ he2)
  have hC : η * z * (2 * U0) ≤ η * z * (2 * U0 + η * z) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hη hz0]) hηz
  have hD : a * (η * z * Wb) ≤ a * (η * z) := by
    apply mul_le_mul_of_nonneg_left _ ha
    calc η * z * Wb ≤ η * z * 1 := mul_le_mul_of_nonneg_left hWb1 hηz
      _ = η * z := mul_one _
  have hE : a * (U0 * (Wb - W0)) ≤ a * (η * θ) := by
    apply mul_le_mul_of_nonneg_left _ ha
    rcases le_or_gt 0 (Wb - W0) with hW | hW
    · calc U0 * (Wb - W0) ≤ 1 * (Wb - W0) := mul_le_mul_of_nonneg_right hU01 hW
        _ ≤ η * θ := by linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ U0 by linarith) hW.le
      have := mul_nonneg hη hθ0
      linarith
  -- `−ηz(2U₀ − a) + aηθ ≤ −ηe^{−λξ} + ηe^{−λξ}/2`
  have h1 : η * z * 1 ≤ η * z * (2 * U0 - a) :=
    mul_le_mul_of_nonneg_left (by linarith) hηz
  have h2 : η * Real.exp (-(lam * ξ)) ≤ η * z := mul_le_mul_of_nonneg_left hze hη
  have h3 : a * (η * θ) ≤ η * Real.exp (-(lam * ξ)) / 2 := by
    have : a * θ ≤ Real.exp (-(lam * ξ)) / 2 := by rw [hθ]; linarith
    calc a * (η * θ) = η * (a * θ) := by ring
      _ ≤ η * (Real.exp (-(lam * ξ)) / 2) := mul_le_mul_of_nonneg_left this hη
      _ = η * Real.exp (-(lam * ξ)) / 2 := by ring
  have h4 := mul_nonneg hη (Real.exp_pos (-(lam * ξ))).le
  have e1 : a * (η * z * Wb + U0 * (Wb - W0)) = a * (η * z * Wb) + a * (U0 * (Wb - W0)) := by
    ring
  have e2 : η * z * (2 * U0 - a) = η * z * (2 * U0) - a * (η * z) := by ring
  have e3 : η * (-(ν' * (Lam - lam - ν')) * Real.exp (-((lam + ν') * ξ))) =
      -(η * (ν' * (Lam - lam - ν') * Real.exp (-((lam + ν') * ξ)))) := by ring
  rw [e1, e3]
  linarith

/-- **`E₂ ≤ 0` on the left region** (`b > 1`), with `1 ≤ bU₀`, `U₀ ≤ Ū ≤ 1`,
`W₀ + ηϑ ≤ 1`, `μ(1 − W₀) ≤ −W₀'` (left Riccati bound), `r(β − b) ≤ (c−c₀)μ/2` and
`rb₀(1 − U₀) ≤ (c−c₀)μ/2`. -/
theorem residualW_nonpos_left_of_one_lt {d r b β b₀ c c₀ μ K η ν ξ U0 W0 W0' W0'' Ub : ℝ}
    (hr : 0 ≤ r) (hb0 : 0 ≤ b) (hb : b ≤ β) (hb₀ : b ≤ b₀) (hcc : c₀ ≤ c)
    (hκ : 0 ≤ c * ν - d * ν ^ 2) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (heq : d * W0'' + c₀ * W0' + lvF₂ r b U0 W0 = 0) (hW01 : W0 ≤ 1) (hU0 : 0 ≤ U0)
    (hU01 : U0 ≤ 1) (hUb : U0 ≤ Ub) (hUb1 : Ub ≤ 1) (hbU : 1 ≤ b * U0)
    (hWb1 : W0 + η * rightBlockW K ν ξ ≤ 1) (hμ : μ * (1 - W0) ≤ -W0')
    (hc1 : r * (β - b) ≤ (c - c₀) * μ / 2) (hc2 : r * b₀ * (1 - U0) ≤ (c - c₀) * μ / 2) :
    d * (W0'' + η * rightBlockW'' K ν ξ) + c * (W0' + η * rightBlockW' K ν ξ) +
      lvF₂ r β Ub (W0 + η * rightBlockW K ν ξ) ≤ 0 := by
  rw [residualW_eq heq]
  have hL := rightBlockW_ode d c K ν ξ
  have hθ0 : 0 ≤ rightBlockW K ν ξ := mul_nonneg hK (Real.exp_pos _).le
  set θ := rightBlockW K ν ξ
  have h1 : η * (d * rightBlockW'' K ν ξ + c * rightBlockW' K ν ξ) ≤ 0 := by
    rw [hL]
    have := mul_nonneg hη (mul_nonneg hκ hθ0)
    have e : η * (-(c * ν - d * ν ^ 2) * θ) = -(η * ((c * ν - d * ν ^ 2) * θ)) := by ring
    rw [e]; linarith
  -- `βŪ + 1 − W̄ − W₀ ≥ 0`
  have hβU : 1 ≤ β * Ub := by
    have : b * U0 ≤ β * Ub := mul_le_mul hb hUb hU0 (by linarith)
    linarith
  have h2 : 0 ≤ r * η * θ * (β * Ub + 1 - (W0 + η * θ) - W0) :=
    mul_nonneg (by positivity) (by linarith)
  -- `(1 − W₀)(βŪ − bU₀) ≤ (1 − W₀)((β − b) + b₀(1 − U₀))`
  have h1W : 0 ≤ 1 - W0 := by linarith
  have hY : β * Ub - b * U0 ≤ (β - b) + b₀ * (1 - U0) := by
    have : β * Ub ≤ β * 1 := mul_le_mul_of_nonneg_left hUb1 (by linarith)
    have : b * (1 - U0) ≤ b₀ * (1 - U0) := mul_le_mul_of_nonneg_right hb₀ (by linarith)
    linarith
  have h3 : r * (1 - W0) * (β * Ub - b * U0) ≤
      (1 - W0) * (r * (β - b) + r * b₀ * (1 - U0)) := by
    have := mul_le_mul_of_nonneg_left hY (mul_nonneg hr h1W)
    calc r * (1 - W0) * (β * Ub - b * U0) ≤ r * (1 - W0) * ((β - b) + b₀ * (1 - U0)) := this
      _ = (1 - W0) * (r * (β - b) + r * b₀ * (1 - U0)) := by ring
  have h4 : (1 - W0) * (r * (β - b) + r * b₀ * (1 - U0)) ≤ (1 - W0) * ((c - c₀) * μ) :=
    mul_le_mul_of_nonneg_left (by linarith) h1W
  have hA : (c - c₀) * W0' ≤ -((c - c₀) * (μ * (1 - W0))) := by
    have := mul_le_mul_of_nonneg_left hμ (show 0 ≤ c - c₀ by linarith)
    linarith
  have e : (1 - W0) * ((c - c₀) * μ) = (c - c₀) * (μ * (1 - W0)) := by ring
  linarith

/-! ### The two components -/

/-- **The `U`-component of the upper solution** (`b > 1`): `glue x_u 1 (U₀ + ηζ)`. -/
theorem fasterWave_superU_of_one_lt {a c c₀ lam Lam ν' ν ν₀ s₁ M₀ K η ξ₁ xL m₁ xu : ℝ}
    {U0 U0' U0'' W0 Wb : ℝ → ℝ}
    (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (ha : 0 ≤ a) (hcc : c₀ ≤ c)
    (hlam : 0 < lam) (hν' : 0 ≤ ν') (hν'ν : ν' ≤ ν) (hν : 0 ≤ ν)
    (hπ : 0 ≤ ν' * (Lam - lam - ν')) (hη : 0 ≤ η) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀)
    (hξ₁ : 0 ≤ ξ₁)
    (hU0 : ∀ x, HasDerivAt U0 (U0' x) x) (hU0' : ∀ x, HasDerivAt U0' (U0'' x) x)
    (heq : ∀ x, U0'' x + c₀ * U0' x + lvF₁ a (U0 x) (W0 x) = 0)
    (hUpos : ∀ x, 0 ≤ U0 x) (hU1 : ∀ x, U0 x ≤ 1) (hUd : ∀ x, U0' x ≤ 0)
    (hR : ∀ x, ξ₁ ≤ x → U0' x ≤ -(s₁ * U0 x))
    (hM : ∀ x, 0 ≤ x → W0 x ≤ M₀ * Real.exp (-(ν₀ * x)))
    (hc1 : ∀ x, ξ₁ ≤ x →
      2 * a * M₀ * Real.exp (-((ν₀ - ν') * x)) ≤ ν' * (Lam - lam - ν') / 4)
    (hc2 : 2 * a * η * K ≤ ν' * (Lam - lam - ν') / 4) (hc3 : a * η * K ≤ (c - c₀) * s₁)
    (hm₁ : ∀ x, xL ≤ x → x ≤ ξ₁ → U0' x ≤ -m₁)
    (hc4 : a * η * (rightBlockU lam ν' xL + rightBlockW K ν xL) ≤ (c - c₀) * m₁)
    (hUa : ∀ x, x ≤ xL → 1 + a ≤ 2 * U0 x)
    (hc5 : ∀ x, x ≤ xL → 2 * a * K * Real.exp (-(ν * x)) ≤ Real.exp (-(lam * x)))
    (hWb1 : ∀ x, Wb x ≤ 1) (hWbW : ∀ x, Wb x ≤ W0 x + η * rightBlockW K ν x)
    (hxu : U0 xu + η * rightBlockU lam ν' xu = 1) :
    IsKinkSuper 1 c
      (fun x => lvF₁ a (glue xu (fun _ => 1) (fun x => U0 x + η * rightBlockU lam ν' x) x) (Wb x))
      (glue xu (fun _ => 1) (fun x => U0 x + η * rightBlockU lam ν' x)) := by
  refine isKinkSuper_glue (f' := fun _ => 0) (f'' := fun _ => 0)
    (g' := fun x => U0' x + η * rightBlockU' lam ν' x) (g'' := fun x => U0'' x + η *
        rightBlockU'' lam ν' x)
    (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
    (fun x => (hU0 x).add ((hasDerivAt_rightBlockU lam ν' x).const_mul η))
    (fun x => (hU0' x).add ((hasDerivAt_rightBlockU' lam ν' x).const_mul η)) hxu.symm ?_ ?_ ?_
  · have h1 := rightBlockU'_neg hlam hν' xu
    have h2 := hUd xu
    have h3 := mul_nonpos_of_nonneg_of_nonpos hη h1.le
    change U0' xu + η * rightBlockU' lam ν' xu ≤ 0
    linarith
  · intro x hx
    rw [glue_of_lt _ _ hx]
    simp only [lvF₁, mul_zero, add_zero, one_mul]
    have := hWb1 x
    nlinarith
  · intro x hx
    rw [glue_of_ge _ _ hx.le, one_mul]
    have hθanti := antitone_rightBlockW hK hν
    have hzanti := antitone_rightBlockU hlam.le hν'
    rcases le_or_gt ξ₁ x with h1 | h1
    · exact residualU_nonpos_right hsum hprod ha hcc hν' hν'ν hη hK hM₀ (hξ₁.trans h1)
        (heq x) (hUpos x)
        (hR x h1) (hM x (hξ₁.trans h1)) (hWbW x) (hc1 x h1) hc2 hc3
    rcases le_or_gt xL x with h2 | h2
    · refine residualU_nonpos_mid hsum hprod ha hcc hπ hη (heq x) (hUpos x) (hU1 x) (hm₁ x h2 h1.le)
        (hWb1 x) ?_ (mul_nonneg hK (Real.exp_pos _).le) (hzanti h2) hc4
      have h3 := hWbW x
      have h4 := mul_le_mul_of_nonneg_left (hθanti h2) hη
      rw [show η * (K * Real.exp (-(ν * xL))) = η * rightBlockW K ν xL from rfl]
      linarith
    · exact residualU_nonpos_left_of_one_lt hsum hprod ha hcc hπ hη hK (heq x) (hUd x)
        (hU1 x) (hUa x h2.le)
        (hWb1 x) (hWbW x) (hc5 x h2.le)

/-- **The `W`-component of the upper solution** (`b > 1`): `glue x_w 1 (W₀ + ηϑ)`. -/
theorem fasterWave_superW_of_one_lt {d r b β b₀ c c₀ lam ν' ν s₁ CU K η ξ₁ xL m₂ μ xw : ℝ}
    {U0 W0 W0' W0'' Ub : ℝ → ℝ}
    (hr : 0 ≤ r) (hb0 : 0 ≤ b) (hb : b ≤ β) (hβ₀ : β ≤ b₀) (hcc : c₀ ≤ c) (hν : 0 ≤ ν)
    (hν' : 0 ≤ ν') (hlam : 0 ≤ lam) (hνl : ν ≤ lam) (hνs : ν ≤ s₁)
    (hκ : 0 ≤ c * ν - d * ν ^ 2) (hη : 0 ≤ η) (hK : 0 ≤ K) (hξ₁ : 0 ≤ ξ₁)
    (hW0 : ∀ x, HasDerivAt W0 (W0' x) x) (hW0' : ∀ x, HasDerivAt W0' (W0'' x) x)
    (heq : ∀ x, d * W0'' x + c₀ * W0' x + lvF₂ r b (U0 x) (W0 x) = 0)
    (hWpos : ∀ x, 0 ≤ W0 x) (hW1 : ∀ x, W0 x ≤ 1) (hWanti : Antitone W0)
    (hWd : ∀ x, W0' x ≤ 0)
    (hUpos : ∀ x, 0 ≤ U0 x) (hU1 : ∀ x, U0 x ≤ 1)
    (hUb0 : ∀ x, U0 x ≤ Ub x) (hUb1 : ∀ x, Ub x ≤ 1)
    (hUbz : ∀ x, Ub x ≤ U0 x + η * rightBlockU lam ν' x)
    (hW4 : ∀ x, ξ₁ ≤ x → W0 x ≤ 1 / 4)
    (hCU : ∀ x, 0 ≤ x → U0 x ≤ CU * Real.exp (-(s₁ * x)))
    (hηK : η * K ≤ 1 / 4) (hKβ : 16 * β ≤ K) (hβb : (β - b) * CU ≤ η * K / 8)
    (hm₂ : ∀ x, xL ≤ x → x ≤ ξ₁ → W0' x ≤ -m₂)
    (hc : r * η * ((b₀ + 1) * rightBlockW K ν xL + b₀ * rightBlockU lam ν' xL) + r * (β - b) ≤
      (c - c₀) * m₂)
    (hbU : ∀ x, x ≤ xL → 1 ≤ b * U0 x) (hμ : ∀ x, x ≤ xL → μ * (1 - W0 x) ≤ -W0' x)
    (hc1 : r * (β - b) ≤ (c - c₀) * μ / 2)
    (hc2 : ∀ x, x ≤ xL → r * b₀ * (1 - U0 x) ≤ (c - c₀) * μ / 2)
    (hxw : W0 xw + η * rightBlockW K ν xw = 1) :
    IsKinkSuper d c
      (fun x => lvF₂ r β (Ub x) (glue xw (fun _ => 1) (fun x => W0 x + η * rightBlockW K ν x) x))
      (glue xw (fun _ => 1) (fun x => W0 x + η * rightBlockW K ν x)) := by
  have hθanti := antitone_rightBlockW hK hν
  have hzanti := antitone_rightBlockU hlam hν'
  have hganti : Antitone fun x => W0 x + η * rightBlockW K ν x :=
    fun x y h => add_le_add (hWanti h) (mul_le_mul_of_nonneg_left (hθanti h) hη)
  refine isKinkSuper_glue (f' := fun _ => 0) (f'' := fun _ => 0)
    (g' := fun x => W0' x + η * rightBlockW' K ν x) (g'' := fun x => W0'' x + η *
        rightBlockW'' K ν x)
    (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
    (fun x => (hW0 x).add ((hasDerivAt_rightBlockW K ν x).const_mul η))
    (fun x => (hW0' x).add ((hasDerivAt_rightBlockW' K ν x).const_mul η)) hxw.symm ?_ ?_ ?_
  · -- `W₀' ≤ 0` from monotonicity
    have h1 := hWd xw
    have := mul_nonpos_of_nonneg_of_nonpos hη (rightBlockW'_nonpos hK hν xw)
    change W0' xw + η * rightBlockW' K ν xw ≤ 0
    linarith
  · intro x hx
    rw [glue_of_lt _ _ hx]
    simp [lvF₂]
  · intro x hx
    rw [glue_of_ge _ _ hx.le]
    have hg1 : W0 x + η * rightBlockW K ν x ≤ 1 := hxw ▸ hganti hx.le
    rcases le_or_gt ξ₁ x with h1 | h1
    · exact residualW_nonpos_right hr hb
        (by linarith) hcc hν hν' hνl hνs hκ hη hK (hξ₁.trans h1) (heq x)
        (hWd x) (hWpos x) (hW4 x h1) (hUpos x) (hCU x (hξ₁.trans h1))
        ((hUpos x).trans (hUb0 x)) (hUbz x) hηK hKβ hβb
    rcases le_or_gt xL x with h2 | h2
    · exact residualW_nonpos_mid hr hb
        (by linarith) hβ₀ hcc hκ hη hK (heq x) (hm₂ x h2 h1.le) (hWpos x)
        (hW1 x) (hU1 x) ((hUpos x).trans (hUb0 x)) (hUbz x) hg1 (hθanti h2)
        (hzanti h2) hc
    · exact residualW_nonpos_left_of_one_lt hr hb0 hb (hb.trans hβ₀) hcc hκ hη hK (heq x)
        (hW1 x) (hUpos x)
        (hU1 x) (hUb0 x) (hUb1 x) (hbU x h2.le) hg1 (hμ x h2.le) hc1 (hc2 x h2.le)

end ReactionDiffusionLib.LV

end
