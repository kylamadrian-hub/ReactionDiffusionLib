/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtProdC1
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.StraightenInverse
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierSecond

/-!
# The spatial derivative of `x¹ · E m` is Lipschitz near the boundary

Boundary-straightening argument (input of the `W^{2,∞}`-multiplier lemma `isW12pSobolev_mul_w2inf`
for the multipliers of Lemmas R, C and for the straightening map). For
`F(t, r, y) = r · E_ψ m(t, |r|, y)` (`extProd`), `θ ≥ ½`, a `C²` kernel `ψ`, and `|r|, |r′| ≤ 1`:
* `abs_extProdCr_sub_le`: `∂_r F = E_ψ m + E_χ m` (at `|r|`) is Lipschitz in `(r, y)`;
* `abs_extProdCy_apply_sub_le`: for each direction `k`, `D_y F · k = sign(r) E_{∂_k ψ} m(t, |r|, y)`
  is Lipschitz in `(r, y)` (an odd extension of a Lipschitz function vanishing at `r = 0`,
  `odd_ext_lip`).
No derivative of `m` is used: everything comes from the scale-Lipschitz bound
`abs_scaleMollify_sub_le_lip`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set

/-- The odd extension `r ↦ (r/|r|) g(|r|)` of a function with `g(0) = 0` and a Lipschitz bound
`|g ρ y − g ρ′ y′| ≤ A |ρ − ρ′| + B ‖y − y′‖` on `[0, 1]` satisfies the same bound. -/
theorem odd_ext_lip {Y : Type*} [SeminormedAddCommGroup Y] {g : ℝ → Y → ℝ} {A B : ℝ}
    (hB : 0 ≤ B) (hg0 : ∀ y, g 0 y = 0)
    (hg : ∀ ρ ρ' y y', 0 ≤ ρ → ρ ≤ 1 → 0 ≤ ρ' → ρ' ≤ 1 →
      |g ρ y - g ρ' y'| ≤ A * |ρ - ρ'| + B * ‖y - y'‖)
    {r r' : ℝ} (hr : |r| ≤ 1) (hr' : |r'| ≤ 1) (y y' : Y) :
    |r * |r|⁻¹ * g |r| y - r' * |r'|⁻¹ * g |r'| y'| ≤ A * |r - r'| + B * ‖y - y'‖ := by
  have hbd : ∀ ρ y, 0 ≤ ρ → ρ ≤ 1 → |g ρ y| ≤ A * ρ := by
    intro ρ y h0 h1
    have := hg ρ 0 y y h0 h1 le_rfl zero_le_one
    rwa [hg0, sub_zero, sub_zero, abs_of_nonneg h0, sub_self, norm_zero, mul_zero,
      add_zero] at this
  have hBy : 0 ≤ B * ‖y - y'‖ := mul_nonneg hB (norm_nonneg _)
  have key : ∀ s : ℝ, s ≠ 0 → s * |s|⁻¹ = 1 ∨ s * |s|⁻¹ = -1 := by
    intro s hs
    rcases lt_or_gt_of_ne hs with h | h
    · right; rw [abs_of_neg h]; field_simp
    · left; rw [abs_of_pos h]; field_simp
  rcases eq_or_ne r 0 with h0 | h0
  · rw [h0]
    simp only [abs_zero, inv_zero, mul_zero, zero_mul, zero_sub, abs_neg]
    rcases eq_or_ne r' 0 with h0' | h0'
    · rw [h0']; simp [hBy]
    · rw [abs_mul, abs_mul, abs_inv, abs_abs, mul_inv_cancel₀ (abs_ne_zero.2 h0'), one_mul]
      have := hbd _ y' (abs_nonneg _) hr'
      linarith
  rcases eq_or_ne r' 0 with h0' | h0'
  · rw [h0']
    simp only [abs_zero, inv_zero, mul_zero, zero_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_inv, abs_abs, mul_inv_cancel₀ (abs_ne_zero.2 h0), one_mul]
    have := hbd _ y (abs_nonneg _) hr
    linarith
  -- both nonzero
  have hg' := hg |r| |r'| y y' (abs_nonneg _) hr (abs_nonneg _) hr'
  rcases lt_or_gt_of_ne h0 with hn | hp <;> rcases lt_or_gt_of_ne h0' with hn' | hp'
  · -- both negative
    rw [abs_of_neg hn, abs_of_neg hn'] at *
    have e1 : r * (-r)⁻¹ = -1 := by field_simp
    have e2 : r' * (-r')⁻¹ = -1 := by field_simp
    rw [e1, e2, neg_one_mul, neg_one_mul, neg_sub_neg, abs_sub_comm]
    calc |g (-r) y - g (-r') y'| ≤ A * |(-r) - (-r')| + B * ‖y - y'‖ := hg'
      _ ≤ A * |r - r'| + B * ‖y - y'‖ := by
        rw [neg_sub_neg, abs_sub_comm]
  · -- r < 0 < r'
    rw [abs_of_neg hn, abs_of_pos hp'] at *
    have e1 : r * (-r)⁻¹ = -1 := by field_simp
    have e2 : r' * r'⁻¹ = 1 := by field_simp
    rw [e1, e2, neg_one_mul, one_mul]
    have b1 := hbd (-r) y (by linarith) hr
    have b2 := hbd r' y' hp'.le hr'
    rw [abs_le] at b1 b2
    rw [abs_le]
    have : |r - r'| = r' - r := by rw [abs_of_neg (by linarith)]; ring
    rw [this]
    constructor <;> nlinarith
  · -- r' < 0 < r
    rw [abs_of_pos hp, abs_of_neg hn'] at *
    have e1 : r * r⁻¹ = 1 := by field_simp
    have e2 : r' * (-r')⁻¹ = -1 := by field_simp
    rw [e1, e2, neg_one_mul, one_mul, sub_neg_eq_add]
    have b1 := hbd r y hp.le hr
    have b2 := hbd (-r') y' (by linarith) hr'
    rw [abs_le] at b1 b2
    rw [abs_le]
    have : |r - r'| = r - r' := by rw [abs_of_pos (by linarith)]
    rw [this]
    constructor <;> nlinarith
  · -- both positive
    rw [abs_of_pos hp, abs_of_pos hp'] at *
    have e1 : r * r⁻¹ = 1 := by field_simp
    have e2 : r' * r'⁻¹ = 1 := by field_simp
    rw [e1, e2, one_mul, one_mul]
    exact hg'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m ψ : ℝ × E → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The scale-Lipschitz constant of a kernel `φ`. -/
noncomputable def scaleLipConst (φ : ℝ × E → ℝ) (θ L H : ℝ) : ℝ :=
  H * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) + L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q|

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem scaleLipConst_nonneg (φ : ℝ × E → ℝ) {θ L H : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L) :
    0 ≤ scaleLipConst φ θ L H :=
  add_nonneg (mul_nonneg hH (integral_nonneg fun _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
    (mul_nonneg hL (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem yLipConst_nonneg (φ : ℝ × E → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ L * ∫ q : ℝ × E, |φ q| := mul_nonneg hL (integral_nonneg fun _ => abs_nonneg _)

/-- `∂_r F = E_ψ m + E_χ m` (at `|r|`) is Lipschitz in `(r, y)` on `|r| ≤ 1`. -/
theorem abs_extProdCr_sub_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (t : ℝ) {r r' : ℝ} (hr : |r| ≤ 1)
    (hr' : |r'| ≤ 1) (y y' : E) :
    |extProdCr ψ m (t, r, y) - extProdCr ψ m (t, r', y')| ≤
      (scaleLipConst ψ θ L H + scaleLipConst (scaleKernel ψ) θ L H) * |r - r'| +
        (L * (∫ q : ℝ × E, |ψ q|) + L * ∫ q : ℝ × E, |scaleKernel ψ q|) * ‖y - y'‖ := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have h1 := abs_scaleMollify_sub_le_lip hm hθ hH hψ1 hψc (abs_nonneg r) hr (abs_nonneg r') hr'
    t y y'
  have h2 := abs_scaleMollify_sub_le_lip hm hθ hH (contDiff_scaleKernel hψ)
    (hasCompactSupport_scaleKernel hψ1 hψc) (abs_nonneg r) hr (abs_nonneg r') hr' t y y'
  have habs : abs (|r| - |r'|) ≤ |r - r'| := abs_abs_sub_abs_le_abs_sub r r'
  simp only [extProdCr]
  calc |scaleMollify ψ m t |r| y + scaleMollify (scaleKernel ψ) m t |r| y -
        (scaleMollify ψ m t |r'| y' + scaleMollify (scaleKernel ψ) m t |r'| y')|
      ≤ |scaleMollify ψ m t |r| y - scaleMollify ψ m t |r'| y'| +
        |scaleMollify (scaleKernel ψ) m t |r| y - scaleMollify (scaleKernel ψ) m t |r'| y'| := by
        rw [add_sub_add_comm]; exact abs_add_le _ _
    _ ≤ _ := by
        refine (add_le_add h1 h2).trans ?_
        have hc1 := scaleLipConst_nonneg ψ (θ := θ) hH hL
        have hc2 := scaleLipConst_nonneg (scaleKernel ψ) (θ := θ) hH hL
        unfold scaleLipConst at hc1 hc2 ⊢
        nlinarith [mul_le_mul_of_nonneg_left habs hc1, mul_le_mul_of_nonneg_left habs hc2]

/-- For each direction `k`, `D_y F · k = sign(r) E_{∂_k ψ} m(t, |r|, y)` is Lipschitz in
`(r, y)` on `|r| ≤ 1`. -/
theorem abs_extProdCy_apply_sub_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (t : ℝ)
    (k : E) {r r' : ℝ} (hr : |r| ≤ 1) (hr' : |r'| ≤ 1) (y y' : E) :
    |extProdCy ψ m (t, r, y) k - extProdCy ψ m (t, r', y') k| ≤
      scaleLipConst (spaceKernel ψ k) θ L H * |r - r'| +
        (L * ∫ q : ℝ × E, |spaceKernel ψ k q|) * ‖y - y'‖ := by
  have hθ0 : 0 < θ := by linarith
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hval : ∀ r y, extProdCy ψ m (t, r, y) k =
      r * |r|⁻¹ * scaleMollify (spaceKernel ψ k) m t |r| y := by
    intro r y
    simp only [extProdCy, smul_apply, smul_eq_mul]
    rw [scaleMollifySpaceDeriv_apply hm hθ0 hψ1 hψc]
    ring
  rw [hval, hval]
  refine odd_ext_lip (g := fun ρ y => scaleMollify (spaceKernel ψ k) m t ρ y)
    (yLipConst_nonneg _ hL) (fun y => ?_) (fun ρ ρ' y y' h0 h1 h0' h1' => ?_) hr hr' y y'
  · rw [scaleMollify_zero_scale, integral_spaceKernel hψ1 hψc k, mul_zero]
  · exact abs_scaleMollify_sub_le_lip hm hθ hH (contDiff_spaceKernel hψ k)
      (hasCompactSupport_spaceKernel hψc k) h0 h1 h0' h1' t y y'

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
