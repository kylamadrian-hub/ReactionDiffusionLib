/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Competition.Internal.LVStarIdent
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pointwise and algebraic parts of the slow-tail proposition

Pointwise identities and inequalities used in the proof of Proposition 3.9 of the note ("a slow
tail is not minimal"). In the cooperative variables `w = (U, W)`, `W = 1 − V`, the wave system
reads `U'' + cU' + F₁(U, W) = 0`, `dW'' + cW' + F₂(U, W) = 0` with
`F₁(U, W) = U(1 − a − U + aW)` and `F₂(U, W) = r(1 − W)(bU − W)`.

* The quadratic identities (3.9) `F₁(w + h) − F₁(w) = ∇F₁(w)·h − h₁² + ah₁h₂` and
  `F₂(w + h) − F₂(w) = ∇F₂(w)·h + rh₂(h₂ − bh₁)`.
* The shift identity (3.10): for `y = ξ + s(ξ)`, `σ = s'` and `w̄ = w ∘ y`,
  `N_i[w̄] = |w_i'|[(1 + σ)(ε + cσ) − d_iσ'] − σ(2 + σ)F_i(w)` at speed `c' = c − ε`.
* Step 1 (i): the stability vector `q` at `w₋ = (u⋆, 1 − v⋆)`, with `∇F₁(w₋)·q < 0` always and
  `∇F₂(w₋)·q < 0` if `b ≠ 1`, and the uniform bound `∇F_i(w(y))·q ≤ −γ` near `−∞`.
* Step 1 (ii): `γ₀ = λ − λ'(1 + σ̄) > 0`, and `P_c(λ) < 0` for `λ₋(c) < λ < λ₊(c)`.
* Step 3 (c)–(f): the kink at `ξ_c`, the inequality `N₁[B̃] ≤ 0` for the exponential tail
  `T(ξ) = U(y_c)e^{−λ(ξ − ξ_c)}` (using `P_{c'}(λ) = P_c(λ) + ελ`), the log-derivative ordering
  `T(ξ) ≤ e^{−γ₀(ξ − ξ_c)}U(y₂(ξ))`, and the inequality `N₂[B̃] ≤ 0` on `(ξ_c + 2, ∞)`.

## Main definitions

The cooperative reactions are `lvF₁`, `lvF₂` of `Competition.Internal.LVStarIdent`.

* `ReactionDiffusionLib.Competition.Internal.lvCoopGradF₁`, `lvCoopGradF₂`: `∇F_i(U, W)·h`.
* `ReactionDiffusionLib.Competition.Internal.lvCharPoly`: `P_c(λ) = λ² − cλ + 1 − a`.

## References

* K.-Y. Lam, note "`c_LLW < 2`" (December 2026), proof of Proposition 3.9.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open ReactionDiffusionLib Filter Topology Set Real

/-! ### The cooperative reactions and the quadratic identities -/

/-- The directional derivative `∇F₁(U, W)·(h₁, h₂) = (1 − a − 2U + aW)h₁ + aUh₂`. -/
@[expose] def lvCoopGradF₁ (a U W h₁ h₂ : ℝ) : ℝ := (1 - a - 2 * U + a * W) * h₁ + a * U * h₂

/-- The directional derivative `∇F₂(U, W)·(h₁, h₂) = rb(1 − W)h₁ + r(2W − bU − 1)h₂`. -/
@[expose] def lvCoopGradF₂ (r b U W h₁ h₂ : ℝ) : ℝ :=
  r * b * (1 - W) * h₁ + r * (2 * W - b * U - 1) * h₂

/-- The polynomial `P_c(λ) = λ² − cλ + 1 − a`, whose roots are `λ±(c)`. -/
@[expose] def lvCharPoly (a c lam : ℝ) : ℝ := lam ^ 2 - c * lam + (1 - a)

/-- In the original variables, `F₁(U, 1 − V) = U(1 − U − aV)`. -/
theorem lvF₁_one_sub (a U V : ℝ) : lvF₁ a U (1 - V) = U * (1 - U - a * V) := by
  unfold lvF₁; ring

/-- In the original variables, `F₂(U, 1 − V) = −rV(1 − V − bU)`. -/
theorem lvF₂_one_sub (r b U V : ℝ) :
    lvF₂ r b U (1 - V) = -(r * V * (1 - V - b * U)) := by
  unfold lvF₂; ring

/-- **Note, (3.9), first component.**
`F₁(w + h) − F₁(w) = ∇F₁(w)·h − h₁² + ah₁h₂`. -/
theorem lvF₁_add (a U W h₁ h₂ : ℝ) :
    lvF₁ a (U + h₁) (W + h₂) - lvF₁ a U W =
      lvCoopGradF₁ a U W h₁ h₂ - h₁ ^ 2 + a * h₁ * h₂ := by
  unfold lvF₁ lvCoopGradF₁; ring

/-- **Note, (3.9), second component.**
`F₂(w + h) − F₂(w) = ∇F₂(w)·h + rh₂(h₂ − bh₁)`. -/
theorem lvF₂_add (r b U W h₁ h₂ : ℝ) :
    lvF₂ r b (U + h₁) (W + h₂) - lvF₂ r b U W =
      lvCoopGradF₂ r b U W h₁ h₂ + r * h₂ * (h₂ - b * h₁) := by
  unfold lvF₂ lvCoopGradF₂; ring

/-- **Note, Step 3 (a), case `b = 1`.** `F₂(U + ρ, W + ρ) − F₂(U, W) = −rρ(U − W)`. -/
theorem lvF₂_add_diag_of_b_eq_one (r U W ρ : ℝ) :
    lvF₂ r 1 (U + ρ) (W + ρ) - lvF₂ r 1 U W = -(r * ρ * (U - W)) := by
  unfold lvF₂; ring

/-- `F₂` is affine in `U`: `F₂(T, W) = F₂(U, W) − rb(1 − W)(U − T)` (Step 3 (f)). -/
theorem lvF₂_sub_left (r b U T W : ℝ) :
    lvF₂ r b T W = lvF₂ r b U W - r * b * (1 - W) * (U - T) := by
  unfold lvF₂; ring

/-- A traveling wave in the cooperative variables: `U'' + cU' + F₁(U, W) = 0` and
`dW'' + cW' + F₂(U, W) = 0` with `W = 1 − V`. -/
theorem lvWave_coop_ode {d r a b c : ℝ} {U V : ℝ → ℝ} (hw : IsLVTravelingWave d r a b c U V)
    (ξ : ℝ) :
    deriv (deriv U) ξ + c * deriv U ξ + lvF₁ a (U ξ) (1 - V ξ) = 0 ∧
      d * deriv (deriv fun x ↦ 1 - V x) ξ + c * deriv (fun x ↦ 1 - V x) ξ +
        lvF₂ r b (U ξ) (1 - V ξ) = 0 := by
  obtain ⟨-, -, hU, hV, -⟩ := hw
  have h1 : deriv (fun x ↦ 1 - V x) = fun x ↦ -deriv V x := by
    funext x; exact deriv_const_sub 1
  have h2 : deriv (fun x ↦ -deriv V x) ξ = -deriv (deriv V) ξ := deriv.neg
  refine ⟨by rw [lvF₁_one_sub]; exact hU ξ, ?_⟩
  rw [h1, h2, lvF₂_one_sub]
  linear_combination -hV ξ

/-! ### The shift identity -/

/-- First derivative of a reparametrised profile: `(w ∘ y)' = w'(y)(1 + σ)` for
`y(ξ) = ξ + s(ξ)`, `σ = s'`. -/
theorem hasDerivAt_slowShift_comp {w w' s σ : ℝ → ℝ} {x : ℝ}
    (hw : HasDerivAt w (w' (x + s x)) (x + s x)) (hs : HasDerivAt s (σ x) x) :
    HasDerivAt (fun ξ ↦ w (ξ + s ξ)) (w' (x + s x) * (1 + σ x)) x :=
  hw.comp x ((hasDerivAt_id' x).add hs)

/-- Second derivative of a reparametrised profile:
`(w'(y)(1 + σ))' = w''(y)(1 + σ)² + w'(y)σ'`. -/
theorem hasDerivAt_deriv_slowShift_comp {w' w'' s σ : ℝ → ℝ} {σ'x x : ℝ}
    (hw' : HasDerivAt w' (w'' (x + s x)) (x + s x)) (hs : HasDerivAt s (σ x) x)
    (hσ : HasDerivAt σ σ'x x) :
    HasDerivAt (fun ξ ↦ w' (ξ + s ξ) * (1 + σ ξ))
      (w'' (x + s x) * (1 + σ x) ^ 2 + w' (x + s x) * σ'x) x := by
  have := (hasDerivAt_slowShift_comp hw' hs).mul (hσ.const_add 1)
  convert this using 1
  ring

/-- **Note, (3.10).** Let `w` solve `dw'' + cw' + G = 0` at `y = x + s(x)` (with `G` the
reaction term `F_i(w(y))`), `σ = s'` and `σ' = σ'(x)`. Then at speed `c' = c − ε`,
`N[w ∘ y](x) = −w'(y)[(1 + σ)(ε + cσ) − dσ'] − σ(2 + σ)G`. -/
theorem lvCoop_shift_identity {d c ε G : ℝ} {w w' w'' s σ : ℝ → ℝ} {σ'x x : ℝ}
    (hw : ∀ y, HasDerivAt w (w' y) y) (hw' : HasDerivAt w' (w'' (x + s x)) (x + s x))
    (hs : ∀ ξ, HasDerivAt s (σ ξ) ξ) (hσ : HasDerivAt σ σ'x x)
    (hode : d * w'' (x + s x) + c * w' (x + s x) + G = 0) :
    d * deriv (deriv fun ξ ↦ w (ξ + s ξ)) x + (c - ε) * deriv (fun ξ ↦ w (ξ + s ξ)) x + G =
      -w' (x + s x) * ((1 + σ x) * (ε + c * σ x) - d * σ'x) - σ x * (2 + σ x) * G := by
  have h1 : deriv (fun ξ ↦ w (ξ + s ξ)) = fun ξ ↦ w' (ξ + s ξ) * (1 + σ ξ) := by
    funext ξ; exact (hasDerivAt_slowShift_comp (hw _) (hs ξ)).deriv
  rw [h1, (hasDerivAt_deriv_slowShift_comp hw' (hs x) hσ).deriv]
  linear_combination (1 + σ x) ^ 2 * hode

/-- **Note, (3.10)**, for a decreasing component (`w' ≤ 0` at `y`):
`N[w ∘ y] = |w'(y)|[(1 + σ)(ε + cσ) − dσ'] − σ(2 + σ)G`. -/
theorem lvCoop_shift_identity_of_nonpos {d c ε G : ℝ} {w w' w'' s σ : ℝ → ℝ} {σ'x x : ℝ}
    (hw : ∀ y, HasDerivAt w (w' y) y) (hw' : HasDerivAt w' (w'' (x + s x)) (x + s x))
    (hs : ∀ ξ, HasDerivAt s (σ ξ) ξ) (hσ : HasDerivAt σ σ'x x)
    (hode : d * w'' (x + s x) + c * w' (x + s x) + G = 0) (hneg : w' (x + s x) ≤ 0) :
    d * deriv (deriv fun ξ ↦ w (ξ + s ξ)) x + (c - ε) * deriv (fun ξ ↦ w (ξ + s ξ)) x + G =
      |w' (x + s x)| * ((1 + σ x) * (ε + c * σ x) - d * σ'x) - σ x * (2 + σ x) * G := by
  rw [lvCoop_shift_identity hw hw' hs hσ hode, abs_of_nonpos hneg]

/-! ### Step 1: the stability vector and the constants -/

/-- For `b < 1`, `u⋆ + av⋆ = 1`. -/
theorem lvUStar_add_mul_lvVStar_of_lt_one {a b : ℝ} (ha₁ : a < 1) (hb₀ : 0 < b) (hb : b < 1) :
    lvUStar a b + a * lvVStar a b = 1 := by
  have hab : a * b < 1 := by nlinarith
  simp only [lvUStar, lvVStar, not_le.mpr hb, ↓reduceIte]
  rw [mul_div_assoc', ← add_div, div_eq_one_iff_eq (by linarith)]
  ring

/-- For `b < 1`, `v⋆ + bu⋆ = 1`. -/
theorem lvVStar_add_mul_lvUStar_of_lt_one {a b : ℝ} (ha₁ : a < 1) (hb₀ : 0 < b) (hb : b < 1) :
    lvVStar a b + b * lvUStar a b = 1 := by
  have hab : a * b < 1 := by nlinarith
  simp only [lvUStar, lvVStar, not_le.mpr hb, ↓reduceIte]
  rw [mul_div_assoc', ← add_div, div_eq_one_iff_eq (by linarith)]
  ring

/-- For `b < 1` (and `0 < a < 1`), `u⋆ > 0` and `v⋆ > 0`. -/
theorem lvUStar_pos_lvVStar_pos_of_lt_one {a b : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hb : b < 1) :
    0 < lvUStar a b ∧ 0 < lvVStar a b := by
  have hab : a * b < 1 := by nlinarith
  simp only [lvUStar, lvVStar, not_le.mpr hb, ↓reduceIte]
  exact ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩

/-- **Note, Step 1 (i), `b ≥ 1`.** At `w₋ = (1, 1)`, `∇F₁(w₋)·(1, 1) = a − 1`. -/
theorem lvCoopGradF₁_wMinus_of_one_le {a b : ℝ} (hb : 1 ≤ b) :
    lvCoopGradF₁ a (lvUStar a b) (1 - lvVStar a b) 1 1 = a - 1 := by
  simp only [lvUStar, lvVStar, hb, ↓reduceIte, lvCoopGradF₁]; ring

/-- **Note, Step 1 (i), `b ≥ 1`.** At `w₋ = (1, 1)`, `∇F₂(w₋)·(1, 1) = −r(b − 1)`. -/
theorem lvCoopGradF₂_wMinus_of_one_le {r a b : ℝ} (hb : 1 ≤ b) :
    lvCoopGradF₂ r b (lvUStar a b) (1 - lvVStar a b) 1 1 = -(r * (b - 1)) := by
  simp only [lvUStar, lvVStar, hb, ↓reduceIte, lvCoopGradF₂]; ring

/-- **Note, Step 1 (i), `b < 1`.** `∇F₁(w₋) = (−u⋆, au⋆)`, so
`∇F₁(w₋)·(1, q₂) = u⋆(aq₂ − 1)`. -/
theorem lvCoopGradF₁_wMinus_of_lt_one {a b : ℝ} (ha₁ : a < 1) (hb₀ : 0 < b) (hb : b < 1)
    (q₂ : ℝ) :
    lvCoopGradF₁ a (lvUStar a b) (1 - lvVStar a b) 1 q₂ = lvUStar a b * (a * q₂ - 1) := by
  have h := lvUStar_add_mul_lvVStar_of_lt_one ha₁ hb₀ hb
  rw [lvCoopGradF₁]
  linear_combination -h

/-- **Note, Step 1 (i), `b < 1`.** `∇F₂(w₋) = (rbv⋆, −rv⋆)`, so
`∇F₂(w₋)·(1, q₂) = rv⋆(b − q₂)`. -/
theorem lvCoopGradF₂_wMinus_of_lt_one {r a b : ℝ} (ha₁ : a < 1) (hb₀ : 0 < b) (hb : b < 1)
    (q₂ : ℝ) :
    lvCoopGradF₂ r b (lvUStar a b) (1 - lvVStar a b) 1 q₂ =
      r * lvVStar a b * (b - q₂) := by
  have h := lvVStar_add_mul_lvUStar_of_lt_one ha₁ hb₀ hb
  rw [lvCoopGradF₂]
  linear_combination (-(r * q₂)) * h

/-- **Note, Step 1 (i): the stability vector.** For `0 < a < 1`, `b > 0`, `r > 0` there is
`q = (1, q₂)` with `q₂ > 0` (`q₂ = 1` if `b ≥ 1`, `b < q₂ < 1/a` if `b < 1`) such that
`∇F₁(w₋)·q < 0`, and `∇F₂(w₋)·q < 0` if `b ≠ 1`, where `w₋ = (u⋆, 1 − v⋆)`. -/
theorem exists_lvCoop_stability_vector {r a b : ℝ} (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) :
    ∃ q₂ : ℝ, 0 < q₂ ∧ (1 ≤ b → q₂ = 1) ∧ (b < 1 → b < q₂ ∧ q₂ < 1 / a) ∧
      lvCoopGradF₁ a (lvUStar a b) (1 - lvVStar a b) 1 q₂ < 0 ∧
      (b ≠ 1 → lvCoopGradF₂ r b (lvUStar a b) (1 - lvVStar a b) 1 q₂ < 0) := by
  rcases le_or_gt 1 b with hb | hb
  · refine ⟨1, one_pos, fun _ ↦ rfl, fun h ↦ absurd h (not_lt.mpr hb), ?_, fun hne ↦ ?_⟩
    · rw [lvCoopGradF₁_wMinus_of_one_le hb]; linarith
    · rw [lvCoopGradF₂_wMinus_of_one_le hb]
      have : 1 < b := lt_of_le_of_ne hb (Ne.symm hne)
      nlinarith
  · have hab : b < 1 / a := by
      rw [lt_div_iff₀ ha₀]; nlinarith
    obtain ⟨hu, hv⟩ := lvUStar_pos_lvVStar_pos_of_lt_one ha₀ ha₁ hb
    have hq₁ : b < (b + 1 / a) / 2 := by linarith
    have hq₂ : (b + 1 / a) / 2 < 1 / a := by linarith
    refine ⟨(b + 1 / a) / 2, by linarith, fun h ↦ absurd h (not_le.mpr hb),
      fun _ ↦ ⟨hq₁, hq₂⟩, ?_, fun _ ↦ ?_⟩
    · rw [lvCoopGradF₁_wMinus_of_lt_one ha₁ hb₀ hb]
      have : a * ((b + 1 / a) / 2) < 1 := by
        rw [lt_div_iff₀ ha₀] at hq₂; linarith
      nlinarith
    · rw [lvCoopGradF₂_wMinus_of_lt_one ha₁ hb₀ hb]
      have : 0 < r * lvVStar a b := mul_pos hr hv
      nlinarith

/-- A function with a negative limit at `−∞` is `≤ −γ` on a left half-line, for some `γ > 0`. -/
private theorem exists_le_neg_of_tendsto_atBot {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f atBot (𝓝 L))
    (hL : L < 0) : ∃ γ > 0, ∃ R : ℝ, ∀ y ≤ R, f y ≤ -γ := by
  obtain ⟨R, hR⟩ := eventually_atBot.mp (hf.eventually (gt_mem_nhds (by linarith : L < L / 2)))
  exact ⟨-(L / 2), by linarith, R, fun y hy ↦ by linarith [hR y hy]⟩

/-- **Note, Step 1 (i): `γ` and `R₀`.** Let `(U, V)` be a traveling wave and `q = (1, q₂)` with
`∇F₁(w₋)·q < 0`, and `∇F₂(w₋)·q < 0` if `b ≠ 1`. Then there are `γ > 0` and `R` with
`∇F₁(w(y))·q ≤ −γ`, and `∇F₂(w(y))·q ≤ −γ` if `b ≠ 1`, for `y ≤ R` (`w = (U, 1 − V)`). -/
theorem exists_lvCoopGrad_le_neg {d r a b c q₂ : ℝ} {U V : ℝ → ℝ}
    (hw : IsLVTravelingWave d r a b c U V)
    (h₁ : lvCoopGradF₁ a (lvUStar a b) (1 - lvVStar a b) 1 q₂ < 0)
    (h₂ : b ≠ 1 → lvCoopGradF₂ r b (lvUStar a b) (1 - lvVStar a b) 1 q₂ < 0) :
    ∃ γ > 0, ∃ R : ℝ, ∀ y ≤ R, lvCoopGradF₁ a (U y) (1 - V y) 1 q₂ ≤ -γ ∧
      (b ≠ 1 → lvCoopGradF₂ r b (U y) (1 - V y) 1 q₂ ≤ -γ) := by
  obtain ⟨-, -, -, -, hU, hV, -⟩ := hw
  have hW : Tendsto (fun y ↦ 1 - V y) atBot (𝓝 (1 - lvVStar a b)) := tendsto_const_nhds.sub hV
  have t₁ : Tendsto (fun y ↦ lvCoopGradF₁ a (U y) (1 - V y) 1 q₂) atBot
      (𝓝 (lvCoopGradF₁ a (lvUStar a b) (1 - lvVStar a b) 1 q₂)) := by
    unfold lvCoopGradF₁
    exact ((((tendsto_const_nhds.sub (tendsto_const_nhds.mul hU)).add
      (tendsto_const_nhds.mul hW)).mul tendsto_const_nhds).add
      ((tendsto_const_nhds.mul hU).mul tendsto_const_nhds))
  have t₂ : Tendsto (fun y ↦ lvCoopGradF₂ r b (U y) (1 - V y) 1 q₂) atBot
      (𝓝 (lvCoopGradF₂ r b (lvUStar a b) (1 - lvVStar a b) 1 q₂)) := by
    unfold lvCoopGradF₂
    exact (((tendsto_const_nhds.mul (tendsto_const_nhds.sub hW)).mul tendsto_const_nhds).add
      ((tendsto_const_nhds.mul (((tendsto_const_nhds.mul hW).sub
        (tendsto_const_nhds.mul hU)).sub tendsto_const_nhds)).mul tendsto_const_nhds))
  obtain ⟨γ₁, hγ₁, R₁, hR₁⟩ := exists_le_neg_of_tendsto_atBot t₁ h₁
  by_cases hb : b = 1
  · exact ⟨γ₁, hγ₁, R₁, fun y hy ↦ ⟨hR₁ y hy, fun h ↦ absurd hb h⟩⟩
  obtain ⟨γ₂, hγ₂, R₂, hR₂⟩ := exists_le_neg_of_tendsto_atBot t₂ (h₂ hb)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, min R₁ R₂, fun y hy ↦ ⟨?_, fun _ ↦ ?_⟩⟩
  · linarith [hR₁ y (hy.trans (min_le_left _ _)), min_le_left γ₁ γ₂]
  · linarith [hR₂ y (hy.trans (min_le_right _ _)), min_le_right γ₁ γ₂]

/-- **Note, Step 1 (ii).** For `0 < λ' < λ` and `σ̄ = min{1, (λ/λ' − 1)/2}`, we have `σ̄ > 0` and
`γ₀ = λ − λ'(1 + σ̄) > 0`. -/
theorem slowShift_sigmaBar_gamma0_pos {lam lam' : ℝ} (hlam' : 0 < lam') (hlt : lam' < lam) :
    0 < min 1 ((lam / lam' - 1) / 2) ∧ 0 < lam - lam' * (1 + min 1 ((lam / lam' - 1) / 2)) := by
  have hq : 1 < lam / lam' := by rw [lt_div_iff₀ hlam']; linarith
  refine ⟨lt_min one_pos (by linarith), ?_⟩
  have hle : min 1 ((lam / lam' - 1) / 2) ≤ (lam / lam' - 1) / 2 := min_le_right _ _
  have : lam' * (lam / lam' - 1) = lam - lam' := by field_simp
  nlinarith

/-- **Note, Step 1 (ii).** For `c² ≥ 4(1 − a)` and `λ₋(c) < λ < λ₊(c)`, `P_c(λ) < 0`. -/
theorem lvCharPoly_neg {a c lam : ℝ} (hD : 0 ≤ c ^ 2 - 4 * (1 - a))
    (hlo : (c - √(c ^ 2 - 4 * (1 - a))) / 2 < lam)
    (hhi : lam < (c + √(c ^ 2 - 4 * (1 - a))) / 2) :
    lvCharPoly a c lam < 0 := by
  have hs := Real.sq_sqrt hD
  have : lvCharPoly a c lam =
      (lam - (c - √(c ^ 2 - 4 * (1 - a))) / 2) * (lam - (c + √(c ^ 2 - 4 * (1 - a))) / 2) := by
    unfold lvCharPoly; linear_combination (1 / 4 : ℝ) * hs
  rw [this]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- `P_{c − ε}(λ) = P_c(λ) + ελ`. -/
theorem lvCharPoly_sub_speed (a c ε lam : ℝ) :
    lvCharPoly a (c - ε) lam = lvCharPoly a c lam + ε * lam := by
  unfold lvCharPoly; ring

/-! ### Step 3: the tail -/

/-- **Note, Step 3 (c): the kink at `ξ_c`.** If `|U'(y_c)| ≤ λ'U(y_c)`, `0 ≤ σ_c ≤ σ̄`,
`U(y_c) > 0` and `γ₀ = λ − λ'(1 + σ̄) > 0`, then `|U'(y_c)|(1 + σ_c) < λU(y_c)`. -/
theorem slowShift_kink {Uc dUc lam lam' σc σbar : ℝ} (hU : 0 < Uc) (hlam' : 0 ≤ lam')
    (hd : |dUc| ≤ lam' * Uc) (hσ₀ : 0 ≤ σc) (hσ : σc ≤ σbar)
    (hγ₀ : 0 < lam - lam' * (1 + σbar)) : |dUc| * (1 + σc) < lam * Uc := by
  have h1 : |dUc| * (1 + σc) ≤ lam' * Uc * (1 + σbar) := by
    have : |dUc| * (1 + σc) ≤ lam' * Uc * (1 + σc) :=
      mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : lam' * Uc * (1 + σc) ≤ lam' * Uc * (1 + σbar) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hlam' hU.le)
    linarith
  nlinarith

/-- The exponential tail `T(ξ) = Ae^{−λ(ξ − ξ_c)}` has `T' = −λT`. -/
theorem hasDerivAt_slowShiftTail (A lam ξc x : ℝ) :
    HasDerivAt (fun ξ ↦ A * exp (-lam * (ξ - ξc))) (-lam * (A * exp (-lam * (x - ξc)))) x := by
  have h : HasDerivAt (fun ξ ↦ -lam * (ξ - ξc)) (-lam) x := by
    simpa using ((hasDerivAt_id' x).sub_const ξc).const_mul (-lam)
  convert (h.exp).const_mul A using 1
  ring

/-- **Note, Step 3 (d): `N₁` for `ξ > ξ_c`.** For `T(ξ) = Ae^{−λ(ξ − ξ_c)}` with `A ≥ 0`,
`P_c(λ) = −p₀`, `ελ ≤ p₀/2` and `aB₂ ≤ p₀/2`, at speed `c' = c − ε`,
`T'' + c'T' + F₁(T, B₂) = T(P_{c'}(λ) − T + aB₂) ≤ 0`. -/
theorem slowShift_tail_N₁_nonpos {a c ε lam p₀ A ξc B₂ : ℝ} (hA : 0 ≤ A)
    (hp : lvCharPoly a c lam = -p₀) (hε : ε * lam ≤ p₀ / 2) (hB₂ : a * B₂ ≤ p₀ / 2) (x : ℝ) :
    deriv (deriv fun ξ ↦ A * exp (-lam * (ξ - ξc))) x +
        (c - ε) * deriv (fun ξ ↦ A * exp (-lam * (ξ - ξc))) x +
        lvF₁ a (A * exp (-lam * (x - ξc))) B₂ ≤ 0 := by
  have h1 : deriv (fun ξ ↦ A * exp (-lam * (ξ - ξc))) =
      fun ξ ↦ -lam * (A * exp (-lam * (ξ - ξc))) := by
    funext ξ; exact (hasDerivAt_slowShiftTail A lam ξc ξ).deriv
  have h2 : deriv (fun ξ ↦ -lam * (A * exp (-lam * (ξ - ξc)))) x =
      -lam * (-lam * (A * exp (-lam * (x - ξc)))) :=
    ((hasDerivAt_slowShiftTail A lam ξc x).const_mul (-lam)).deriv
  rw [h1, h2, lvF₁]
  set T := A * exp (-lam * (x - ξc))
  have hT : 0 ≤ T := mul_nonneg hA (exp_pos _).le
  have hP := lvCharPoly_sub_speed a c ε lam
  unfold lvCharPoly at hP hp
  have : -lam * (-lam * T) + (c - ε) * (-lam * T) + T * (1 - a - T + a * B₂) =
      T * (-p₀ + ε * lam - T + a * B₂) := by linear_combination T * hp
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos hT (by nlinarith)

/-- **Note, Step 3 (e): ordering for `ξ ≥ ξ_c`.** Let `y₂' = 1 + σ₂` with `0 ≤ 1 + σ₂ ≤ 1 + σ̄`,
`U > 0`, `U' ≤ 0` and `|U'|/U ≤ λ'` at `y₂(ξ)` for `ξ ≥ ξ_c`, and `γ₀ = λ − λ'(1 + σ̄)`. Then
`T(ξ) = U(y₂(ξ_c))e^{−λ(ξ − ξ_c)} ≤ e^{−γ₀(ξ − ξ_c)}U(y₂(ξ))` for `ξ ≥ ξ_c`. -/
theorem slowShift_tail_le {U U' y₂ σ₂ : ℝ → ℝ} {lam lam' σbar ξc : ℝ} (hlam' : 0 ≤ lam')
    (hy : ∀ ξ ≥ ξc, HasDerivAt y₂ (1 + σ₂ ξ) ξ)
    (hσ : ∀ ξ ≥ ξc, 0 ≤ 1 + σ₂ ξ ∧ 1 + σ₂ ξ ≤ 1 + σbar)
    (hU : ∀ ξ ≥ ξc, HasDerivAt U (U' (y₂ ξ)) (y₂ ξ))
    (hpos : ∀ ξ ≥ ξc, 0 < U (y₂ ξ))
    (hlog : ∀ ξ ≥ ξc, -U' (y₂ ξ) ≤ lam' * U (y₂ ξ))
    {ξ : ℝ} (hξ : ξc ≤ ξ) :
    U (y₂ ξc) * exp (-lam * (ξ - ξc)) ≤
      exp (-(lam - lam' * (1 + σbar)) * (ξ - ξc)) * U (y₂ ξ) := by
  set κ := lam' * (1 + σbar)
  -- `φ(ξ) = log U(y₂(ξ)) + κξ` is nondecreasing on `[ξ_c, ∞)`.
  have hφ : ∀ x ∈ Ici ξc, HasDerivAt (fun t ↦ log (U (y₂ t)) + κ * t)
      (U' (y₂ x) * (1 + σ₂ x) / U (y₂ x) + κ) x := by
    intro x hx
    have := ((hU x hx).comp x (hy x hx)).log (hpos x hx).ne'
    convert this.add ((hasDerivAt_id' x).const_mul κ) using 1
    · rfl
    · simp
  have hmono : MonotoneOn (fun t ↦ log (U (y₂ t)) + κ * t) (Ici ξc) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici ξc)
      (fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hφ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hx := interior_subset hx
    rw [(hφ x hx).deriv]
    obtain ⟨h0, h1⟩ := hσ x hx
    have hp := hpos x hx
    have hl := hlog x hx
    rw [div_add' _ _ _ hp.ne']
    apply div_nonneg _ hp.le
    have e1 : -U' (y₂ x) * (1 + σ₂ x) ≤ lam' * U (y₂ x) * (1 + σ₂ x) :=
      mul_le_mul_of_nonneg_right hl h0
    have e2 : lam' * U (y₂ x) * (1 + σ₂ x) ≤ lam' * U (y₂ x) * (1 + σbar) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam' hp.le)
    nlinarith
  have hle := hmono self_mem_Ici hξ hξ
  simp only at hle
  have hlog' : log (U (y₂ ξc)) - κ * (ξ - ξc) ≤ log (U (y₂ ξ)) := by linarith
  have hexp : U (y₂ ξc) * exp (-(κ * (ξ - ξc))) ≤ U (y₂ ξ) := by
    have h := exp_le_exp.mpr hlog'
    rwa [exp_sub, exp_log (hpos ξc le_rfl), exp_log (hpos ξ hξ), div_eq_mul_inv,
      ← exp_neg] at h
  rw [show exp (-lam * (ξ - ξc)) = exp (-(lam - κ) * (ξ - ξc)) * exp (-(κ * (ξ - ξc))) by
    rw [← exp_add]; ring_nf]
  calc U (y₂ ξc) * (exp (-(lam - κ) * (ξ - ξc)) * exp (-(κ * (ξ - ξc))))
      = exp (-(lam - κ) * (ξ - ξc)) * (U (y₂ ξc) * exp (-(κ * (ξ - ξc)))) := by ring
    _ ≤ exp (-(lam - κ) * (ξ - ξc)) * U (y₂ ξ) :=
        mul_le_mul_of_nonneg_left hexp (exp_pos _).le

/-- **Note, Step 3 (f), on `(ξ_c + 2, ∞)`.** With `σ₂ = −τ`, `cτ = 2ε`, `0 ≤ τ ≤ 1`,
`0 ≤ W ≤ 1`, `r, b ≥ 0`, `A = |W'| ≥ 0` and `T ≤ (1 − τ)²U`,
`(1 − τ)(ε − cτ)A + τ(2 − τ)F₂(U, W) − rb(1 − W)(U − T) ≤ 0`; the left side is `N₂[B̃]` by
(3.10) and `lvF₂_sub_left`. -/
theorem slowShift_far_N₂_nonpos {r b c ε τ A U W T : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hcτ : c * τ = 2 * ε) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hA : 0 ≤ A)
    (hW₀ : 0 ≤ W) (hW₁ : W ≤ 1) (hT : T ≤ (1 - τ) ^ 2 * U) :
    (1 - τ) * (ε - c * τ) * A + τ * (2 - τ) * lvF₂ r b U W -
        r * b * (1 - W) * (U - T) ≤ 0 := by
  have e : (1 - τ) * (ε - c * τ) * A + τ * (2 - τ) * lvF₂ r b U W -
        r * b * (1 - W) * (U - T) =
      -((1 - τ) * ε * A) - τ * (2 - τ) * (r * (1 - W) * W) -
        r * b * (1 - W) * ((1 - τ) ^ 2 * U - T) := by
    unfold lvF₂; linear_combination (-(1 - τ) * A) * hcτ
  rw [e]
  have h1 : 0 ≤ (1 - τ) * ε * A := mul_nonneg (mul_nonneg (by linarith) hε) hA
  have h2 : 0 ≤ τ * (2 - τ) * (r * (1 - W) * W) :=
    mul_nonneg (mul_nonneg hτ₀ (by linarith)) (mul_nonneg (mul_nonneg hr (by linarith)) hW₀)
  have h3 : 0 ≤ r * b * (1 - W) * ((1 - τ) ^ 2 * U - T) :=
    mul_nonneg (mul_nonneg (mul_nonneg hr hb) (by linarith)) (by linarith)
  linarith

end ReactionDiffusionLib.Competition.Internal

end
