/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSuperBGtOne

/-!
# A supersolution for the construction of faster waves, case `b < 1`

Fix `θ ∈ (b, 1)` and let `(u⋆, w⋆) = (u⋆, 1 − v⋆)` be the left state, so `U₀ ≤ u⋆` and `W₀ ≤ w⋆`.
The supersolution is `min(Φ^L, Φ^R)` componentwise, with the left block
`Φ^L = (U₀ + η, W₀ + θη)`:

    Ū = glue x_u (U₀ + η) (U₀ + ηζ),     W̄ = glue x_w (W₀ + θη) (W₀ + ηϑ),

glued where `ζ(x_u) = 1` and `ϑ(x_w) = θ`. `residualU_le_left_of_lt_one` and
`residualW_le_left_of_lt_one` are the residual inequalities for `Φ^L`; `fasterWave_superU_of_lt_one`
and `fasterWave_superW_of_lt_one` check the three regions.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-! ### The left block -/

/-- **`Φ^L`, `U`-component.** With `Ū = U₀ + η` and `W̄ ≤ W₀ + θη`:
`Ū'' + cŪ' + F₁(Ū, W̄) ≤ (c−c₀)U₀' + η g₁ − η²(1 − aθ)`,
`g₁ = 1 − a − 2U₀ + aW₀ + aθU₀`. -/
theorem residualU_le_left_of_lt_one {a c c₀ θ η U0 U0' U0'' W0 Wb : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η)
    (heq : U0'' + c₀ * U0' + lvF₁ a U0 W0 = 0) (hU0 : 0 ≤ U0) (hWb : Wb ≤ W0 + θ * η) :
    U0'' + c * U0' + lvF₁ a (U0 + η) Wb ≤
      (c - c₀) * U0' + η * (1 - a - 2 * U0 + a * W0 + a * θ * U0) - η ^ 2 * (1 - a * θ) := by
  have h : (U0 + η) * a * Wb ≤ (U0 + η) * a * (W0 + θ * η) :=
    mul_le_mul_of_nonneg_left hWb (mul_nonneg (by linarith) ha)
  unfold lvF₁ at heq ⊢
  linear_combination heq + h

/-- **`Φ^L`, `W`-component.** With `W̄ = W₀ + θη ≤ 1` and `Ū ≤ U₀ + η`:
`dW̄'' + cW̄' + F₂^β(Ū, W̄) ≤ (c−c₀)W₀' + r(1 − W₀ − θη)((β−b)U₀ − (θ−β)η) − rθη(bU₀ − W₀)`. -/
theorem residualW_le_left_of_lt_one {d r b β c c₀ θ η U0 W0 W0' W0'' Ub : ℝ}
    (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (heq : d * W0'' + c₀ * W0' + lvF₂ r b U0 W0 = 0) (hUb : Ub ≤ U0 + η)
    (hW1 : W0 + θ * η ≤ 1) :
    d * W0'' + c * W0' + lvF₂ r β Ub (W0 + θ * η) ≤
      (c - c₀) * W0' + r * (1 - W0 - θ * η) * ((β - b) * U0 - (θ - β) * η) -
        r * θ * η * (b * U0 - W0) := by
  have h : r * (1 - (W0 + θ * η)) * β * Ub ≤ r * (1 - (W0 + θ * η)) * β * (U0 + η) :=
    mul_le_mul_of_nonneg_left hUb (mul_nonneg (mul_nonneg hr (by linarith)) hβ)
  unfold lvF₂ at heq ⊢
  linear_combination heq + h

/-- The bracket of `residualW_le_left_of_lt_one` is `≤ −(θ − b)η/4`. -/
private theorem bracket_le {b β θ η U0 us : ℝ} (hb : b ≤ β) (hβθ : 2 * β ≤ b + θ) (hη : 0 ≤ η)
    (hU0 : U0 ≤ us) (hβu : (β - b) * us ≤ (θ - b) * η / 4) :
    (β - b) * U0 - (θ - β) * η ≤ -((θ - b) * η / 4) := by
  have h1 : (β - b) * U0 ≤ (β - b) * us := mul_le_mul_of_nonneg_left hU0 (by linarith)
  have h2 : (θ - b) / 2 * η ≤ (θ - β) * η := mul_le_mul_of_nonneg_right (by linarith) hη
  linarith

/-! ### The two components -/

/-- **The `U`-component of the upper solution** (`b < 1`): `glue x_u (U₀ + η) (U₀ + ηζ)`. -/
theorem fasterWave_superU_of_lt_one {a c c₀ lam Lam ν' ν ν₀ s₁ M₀ K η θ ξ₁ xL m₁ xu : ℝ}
    {U0 U0' U0'' W0 Wb : ℝ → ℝ}
    (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hcc : c₀ ≤ c) (hlam : 0 < lam) (hν' : 0 ≤ ν') (hν'ν : ν' ≤ ν) (hν : 0 ≤ ν)
    (hπ : 0 ≤ ν' * (Lam - lam - ν')) (hη : 0 ≤ η) (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hξ₁ : 0 ≤ ξ₁) (hxLu : xL ≤ xu) (hxu1 : xu ≤ ξ₁)
    (hU0 : ∀ x, HasDerivAt U0 (U0' x) x) (hU0' : ∀ x, HasDerivAt U0' (U0'' x) x)
    (heq : ∀ x, U0'' x + c₀ * U0' x + lvF₁ a (U0 x) (W0 x) = 0)
    (hUpos : ∀ x, 0 ≤ U0 x) (hU1 : ∀ x, U0 x ≤ 1) (hUd : ∀ x, U0' x ≤ 0)
    (hWpos : ∀ x, 0 ≤ W0 x) (hW1 : ∀ x, W0 x ≤ 1)
    (hR : ∀ x, ξ₁ ≤ x → U0' x ≤ -(s₁ * U0 x))
    (hM : ∀ x, 0 ≤ x → W0 x ≤ M₀ * Real.exp (-(ν₀ * x)))
    (hc1 : ∀ x, ξ₁ ≤ x →
      2 * a * M₀ * Real.exp (-((ν₀ - ν') * x)) ≤ ν' * (Lam - lam - ν') / 4)
    (hc2 : 2 * a * η * K ≤ ν' * (Lam - lam - ν') / 4) (hc3 : a * η * K ≤ (c - c₀) * s₁)
    (hm₁ : ∀ x, xL ≤ x → x ≤ ξ₁ → U0' x ≤ -m₁)
    (hc4 : a * η * (rightBlockU lam ν' xL + rightBlockW K ν xL) ≤ (c - c₀) * m₁)
    (hc5 : 3 * η ≤ (c - c₀) * m₁)
    (hg : ∀ x, x ≤ xL → 1 - a - 2 * U0 x + a * W0 x + a * θ * U0 x ≤ 0)
    (hWb1 : ∀ x, Wb x ≤ 1) (hWbL : ∀ x, Wb x ≤ W0 x + θ * η)
    (hWbR : ∀ x, Wb x ≤ W0 x + η * rightBlockW K ν x) (hxu : rightBlockU lam ν' xu = 1) :
    IsKinkSuper 1 c (fun x => lvF₁ a (glue xu (fun x => U0 x + η)
        (fun x => U0 x + η * rightBlockU lam ν' x) x) (Wb x))
      (glue xu (fun x => U0 x + η) (fun x => U0 x + η * rightBlockU lam ν' x)) := by
  have hθanti := antitone_rightBlockW hK hν
  have hzanti := antitone_rightBlockU hlam.le hν'
  refine isKinkSuper_glue (f' := U0') (f'' := U0'')
    (g' := fun x => U0' x + η * rightBlockU' lam ν' x) (g'' := fun x => U0'' x + η *
        rightBlockU'' lam ν' x)
    (fun x => (hU0 x).add_const η) hU0'
    (fun x => (hU0 x).add ((hasDerivAt_rightBlockU lam ν' x).const_mul η))
    (fun x => (hU0' x).add ((hasDerivAt_rightBlockU' lam ν' x).const_mul η)) (by rw [hxu, mul_one])
    ?_ ?_ ?_
  · have := mul_nonpos_of_nonneg_of_nonpos hη (rightBlockU'_neg hlam hν' xu).le
    change U0' xu + η * rightBlockU' lam ν' xu ≤ U0' xu
    linarith
  · intro x hx
    rw [glue_of_lt _ _ hx, one_mul]
    refine (residualU_le_left_of_lt_one ha hη (heq x) (hUpos x) (hWbL x)).trans ?_
    have h1 : 0 ≤ η ^ 2 * (1 - a * θ) :=
      mul_nonneg (sq_nonneg η) (by nlinarith [mul_le_mul ha1 hθ1 hθ0 zero_le_one])
    rcases le_or_gt x xL with h2 | h2
    · have := mul_nonpos_of_nonneg_of_nonpos hη (hg x h2)
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c - c₀ by linarith) (hUd x)
      linarith
    · have h3 : 1 - a - 2 * U0 x + a * W0 x + a * θ * U0 x ≤ 3 := by
        have : a * W0 x ≤ 1 := by simpa using mul_le_mul ha1 (hW1 x) (hWpos x) zero_le_one
        have : a * θ * U0 x ≤ 1 := by
          have : a * θ ≤ 1 := by nlinarith [mul_le_mul ha1 hθ1 hθ0 zero_le_one]
          nlinarith [hUpos x, hU1 x, mul_nonneg ha hθ0]
        linarith [hUpos x]
      have h4 := mul_le_mul_of_nonneg_left h3 hη
      have h5 := mul_le_mul_of_nonneg_left (hm₁ x h2.le (by linarith))
        (show 0 ≤ c - c₀ by linarith)
      linarith
  · intro x hx
    rw [glue_of_ge _ _ hx.le, one_mul]
    rcases le_or_gt ξ₁ x with h1 | h1
    · exact residualU_nonpos_right hsum hprod ha hcc hν' hν'ν hη hK hM₀ (hξ₁.trans h1)
        (heq x) (hUpos x)
        (hR x h1) (hM x (hξ₁.trans h1)) (hWbR x) (hc1 x h1) hc2 hc3
    · refine residualU_nonpos_mid hsum hprod ha hcc hπ hη (heq x) (hUpos x) (hU1 x)
        (hm₁ x (by linarith) h1.le) (hWb1 x) ?_ (mul_nonneg hK (Real.exp_pos _).le)
        (hzanti (by linarith)) hc4
      have h3 := hWbR x
      have h4 := mul_le_mul_of_nonneg_left (hθanti (show xL ≤ x by linarith)) hη
      rw [show η * (K * Real.exp (-(ν * xL))) = η * rightBlockW K ν xL from rfl]
      linarith

/-- **The `W`-component of the upper solution** (`b < 1`): `glue x_w (W₀ + θη) (W₀ + ηϑ)`. -/
theorem fasterWave_superW_of_lt_one {d r b β c c₀ lam ν' ν s₁ CU K η θ us vs ξ₁ xL m₂ xw : ℝ}
    {U0 W0 W0' W0'' Ub : ℝ → ℝ}
    (hr : 0 ≤ r) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hb : b ≤ β) (hβθ : 2 * β ≤ b + θ)
    (hθ1 : θ ≤ 1) (hcc : c₀ ≤ c) (hν : 0 ≤ ν) (hν' : 0 ≤ ν') (hlam : 0 ≤ lam)
    (hνl : ν ≤ lam) (hνs : ν ≤ s₁) (hκ : 0 ≤ c * ν - d * ν ^ 2) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hξ₁ : 0 ≤ ξ₁) (hxLw : xL ≤ xw) (hxw1 : xw ≤ ξ₁) (hvs : 0 ≤ vs)
    (hW0 : ∀ x, HasDerivAt W0 (W0' x) x) (hW0' : ∀ x, HasDerivAt W0' (W0'' x) x)
    (heq : ∀ x, d * W0'' x + c₀ * W0' x + lvF₂ r b (U0 x) (W0 x) = 0)
    (hWpos : ∀ x, 0 ≤ W0 x) (hWs : ∀ x, W0 x + vs ≤ 1) (hWd : ∀ x, W0' x ≤ 0)
    (hUpos : ∀ x, 0 ≤ U0 x) (hU1 : ∀ x, U0 x ≤ 1) (hUs : ∀ x, U0 x ≤ us)
    (hUb0 : ∀ x, 0 ≤ Ub x) (hUbL : ∀ x, Ub x ≤ U0 x + η)
    (hUbz : ∀ x, Ub x ≤ U0 x + η * rightBlockU lam ν' x)
    (hW4 : ∀ x, ξ₁ ≤ x → W0 x ≤ 1 / 4)
    (hCU : ∀ x, 0 ≤ x → U0 x ≤ CU * Real.exp (-(s₁ * x)))
    (hηK : η * K ≤ 1 / 4) (hKβ : 16 * β ≤ K) (hβb : (β - b) * CU ≤ η * K / 8)
    (hθη : 2 * (θ * η) ≤ vs) (hβu : (β - b) * us ≤ (θ - b) * η / 4)
    (hm₂ : ∀ x, xL ≤ x → x ≤ ξ₁ → W0' x ≤ -m₂)
    (hc : r * η * ((1 + 1) * rightBlockW K ν xL + 1 * rightBlockU lam ν' xL) + r * (β - b) ≤
      (c - c₀) * m₂)
    (hc6 : r * θ * η ≤ (c - c₀) * m₂)
    (hbw : ∀ x, x ≤ xL → θ * |b * U0 x - W0 x| ≤ vs * (θ - b) / 8)
    (hxw : rightBlockW K ν xw = θ) :
    IsKinkSuper d c (fun x => lvF₂ r β (Ub x) (glue xw (fun x => W0 x + θ * η)
        (fun x => W0 x + η * rightBlockW K ν x) x))
      (glue xw (fun x => W0 x + θ * η) (fun x => W0 x + η * rightBlockW K ν x)) := by
  have hθanti := antitone_rightBlockW hK hν
  have hzanti := antitone_rightBlockU hlam hν'
  have hθb : b ≤ θ := by linarith
  have hβ1 : β ≤ 1 := by linarith
  refine isKinkSuper_glue (f' := W0') (f'' := W0'')
    (g' := fun x => W0' x + η * rightBlockW' K ν x) (g'' := fun x => W0'' x + η *
        rightBlockW'' K ν x)
    (fun x => (hW0 x).add_const _) hW0'
    (fun x => (hW0 x).add ((hasDerivAt_rightBlockW K ν x).const_mul η))
    (fun x => (hW0' x).add ((hasDerivAt_rightBlockW' K ν x).const_mul η))
    (by rw [hxw, mul_comm]) ?_ ?_ ?_
  · have := mul_nonpos_of_nonneg_of_nonpos hη (rightBlockW'_nonpos hK hν xw)
    change W0' xw + η * rightBlockW' K ν xw ≤ W0' xw
    linarith
  · intro x hx
    rw [glue_of_lt _ _ hx]
    have hW1 : W0 x + θ * η ≤ 1 := by linarith [hWs x]
    refine (residualW_le_left_of_lt_one hr (by linarith) (heq x) (hUbL x) hW1).trans ?_
    have hbr := bracket_le hb hβθ hη (hUs x) hβu
    have h1W : vs / 2 ≤ 1 - W0 x - θ * η := by linarith [hWs x]
    have hpos : 0 ≤ (θ - b) * η / 4 := by have := mul_nonneg (by linarith : 0 ≤ θ - b) hη; linarith
    -- `r(1 − W₀ − θη)·bracket ≤ −r(v⋆/2)(θ−b)η/4`
    have h2 : r * (1 - W0 x - θ * η) * ((β - b) * U0 x - (θ - β) * η) ≤
        -(r * (vs / 2) * ((θ - b) * η / 4)) := by
      have h3 : r * (1 - W0 x - θ * η) * ((β - b) * U0 x - (θ - β) * η) ≤
          r * (1 - W0 x - θ * η) * -((θ - b) * η / 4) :=
        mul_le_mul_of_nonneg_left hbr (mul_nonneg hr (by linarith))
      have h4 : r * (vs / 2) * ((θ - b) * η / 4) ≤ r * (1 - W0 x - θ * η) * ((θ - b) * η / 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1W hr) hpos
      linarith
    have hA := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c - c₀ by linarith) (hWd x)
    have hθ0 : 0 ≤ θ := by linarith
    have hrθη : 0 ≤ r * η := mul_nonneg hr hη
    rcases le_or_gt x xL with h5 | h5
    · -- the left region
      have h6 : -(r * θ * η * (b * U0 x - W0 x)) ≤ r * η * (vs * (θ - b) / 8) := by
        have h7 : -(θ * (b * U0 x - W0 x)) ≤ θ * |b * U0 x - W0 x| := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) hθ0
        have := mul_le_mul_of_nonneg_left (h7.trans (hbw x h5)) hrθη
        linarith [show r * θ * η * (b * U0 x - W0 x) = r * η * (θ * (b * U0 x - W0 x)) by ring]
      have e : r * (vs / 2) * ((θ - b) * η / 4) = r * η * (vs * (θ - b) / 8) := by ring
      linarith
    · -- the middle region
      have h6 : -(r * θ * η * (b * U0 x - W0 x)) ≤ r * θ * η := by
        have : W0 x - b * U0 x ≤ 1 := by
          have := mul_nonneg hb0 (hUpos x); linarith [hWs x]
        have := mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg hr hθ0) hη)
        linarith
      have h7 := mul_le_mul_of_nonneg_left (hm₂ x h5.le (by linarith))
        (show 0 ≤ c - c₀ by linarith)
      have h8 : 0 ≤ r * (vs / 2) * ((θ - b) * η / 4) :=
        mul_nonneg (mul_nonneg hr (by linarith)) hpos
      linarith
  · intro x hx
    rw [glue_of_ge _ _ hx.le]
    have hg1 : W0 x + η * rightBlockW K ν x ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ((hθanti hx.le).trans hxw.le) hη
      have : 0 ≤ θ * η := mul_nonneg (by linarith) hη
      linarith [hWs x, show θ * η = η * θ by ring]
    rcases le_or_gt ξ₁ x with h1 | h1
    · exact residualW_nonpos_right hr hb
        (by linarith) hcc hν hν' hνl hνs hκ hη hK (hξ₁.trans h1) (heq x)
        (hWd x) (hWpos x) (hW4 x h1) (hUpos x) (hCU x (hξ₁.trans h1)) (hUb0 x) (hUbz x) hηK
        hKβ hβb
    · exact residualW_nonpos_mid hr hb
        (by linarith) hβ1 hcc hκ hη hK (heq x) (hm₂ x (by linarith) h1.le)
        (hWpos x) (by linarith [hWs x]) (hU1 x) (hUb0 x) (hUbz x) hg1 (hθanti (by linarith))
        (hzanti (by linarith)) hc

end ReactionDiffusionLib.LV

end
