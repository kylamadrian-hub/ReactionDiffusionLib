/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Grid
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.LocalCases
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.LocalNum
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Unit

/-!
# The local estimate from Lemma 6.28

`LocalEst` (frozen coefficients on half-balls and balls with absorption, GT p. 126) from the
statement of GT Lemma 6.28. The obliqueness ratios of the frozen boundary vectors are reduced to
finitely many (`exists_grid`); `r₀` is chosen so that the freezing errors are at most `ε₀`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.localEst_of_statement628`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric
open scoped NNReal

/-- **The local estimate from Lemma 6.28.** -/
theorem localEst_of_statement628 (h628 : Statement628) {m : ℕ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {lam Lam κ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hκ : 0 < κ) :
    LocalEst m α lam Lam κ := by
  intro ε₀ hε₀
  have hLam' : 0 < (m + 1) * Lam + lam := by positivity
  have hP : ∀ θ : ℝ, ∃ C : ℝ, 0 < C ∧ UnitEstAt m α lam ((m + 1) * Lam + lam) θ C :=
    fun θ ↦ unit_est h628 hα hα1 hlam hLam'
  obtain ⟨C₁, hC₁, HU₁⟩ := hP 1
  set Kf : ℝ := 81920 * (m + 1) ^ 2 * (Lam + 1) with hKf
  set Kφ : ℝ := 65536 * (m + 1) ^ 2 * (Lam + 1) with hKφ
  have hKf0 : 0 < Kf := by positivity
  have hKφ0 : 0 < Kφ := by positivity
  set ε₁ := ε₀ * κ / (8 * Kφ) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨Cg, hCg, HG⟩ := exists_grid (m := m) hP hκ (Λ' := (m + 1) * Lam + 1)
    (by positivity) hε₁0
  set Cm := Cg + C₁ with hCm
  set K₂ := 4 * Kφ * (1 + 2 * m * Lam) / κ + 4 * Kf with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set ra := ε₀ / (2 * Cm * K₂ + 1) with hra
  have hra0 : 0 < ra := by positivity
  set r₀ := min 1 (ra ^ ((α : ℝ)⁻¹)) with hr₀
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  refine ⟨Cm * (5 + 4 * (1 + Lam) / κ) + ε₀, r₀, by positivity,
    lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro Ω T a b c u β γ φ Du M₀ Mφ Mf hH x₀ R H₂ hR hRr₀ hcase hB hT hH₂ hHol y hy i j
  have hR1 : R ≤ 1 := hRr₀.trans (min_le_left _ _)
  have hRα : R ^ (α : ℝ) ≤ ra := by
    have h := hRr₀.trans (min_le_right _ _)
    calc R ^ (α : ℝ) ≤ (ra ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
          Real.rpow_le_rpow hR.le h hα0.le
      _ = ra := Real.rpow_inv_rpow hra0.le hα0.ne'
  have hRr : R ≤ R ^ (α : ℝ) := by
    calc R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
      _ ≤ R ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hR hR1 hα1'.le
  have hsmall : Cm * R ^ (α : ℝ) * K₂ ≤ ε₀ / 2 := by
    have h1 : Cm * R ^ (α : ℝ) * K₂ ≤ Cm * ra * K₂ := by gcongr
    have h2 : Cm * ra * K₂ ≤ ε₀ / 2 := by
      rw [hra, show Cm * (ε₀ / (2 * Cm * K₂ + 1)) * K₂ = ε₀ * (Cm * K₂) / (2 * Cm * K₂ + 1)
        by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos (mul_pos (by positivity : (0 : ℝ) < Cm) hK₂0) hε₀]
    linarith
  have hε₁' : 4 * Kφ * ε₁ / κ ≤ ε₀ / 2 := by
    rw [hε₁]; field_simp; ring_nf; rfl
  set W := M₀ + R ^ (2 + (α : ℝ)) * H₂ with hW
  -- the bound in both cases
  suffices key : ∃ C' P nb η : ℝ, 0 ≤ C' ∧ C' ≤ Cm ∧ 0 ≤ η ∧ C' * η ≤ ε₁ ∧
      P / nb ≤ 4 * (Mφ + Lam * M₀ + Kφ * (R + (m * Lam * (2 * R) + η)) * W) / κ ∧
      (∀ y ∈ ball x₀ R ∩ upper m, ∀ i j,
        R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤
          C' * (M₀ + P / nb + 4 * (Mf + Kf * R ^ (α : ℝ) * W)) ∧
        R ^ 2 * |d2 u y i j| ≤ C' * (M₀ + P / nb + 4 * (Mf + Kf * R ^ (α : ℝ) * W)) ∧
        ∀ z ∈ ball x₀ R ∩ upper m, R ^ (2 + (α : ℝ)) * |d2 u y i j - d2 u z i j| ≤
          C' * (M₀ + P / nb + 4 * (Mf + Kf * R ^ (α : ℝ) * W)) * dist y z ^ (α : ℝ)) by
    obtain ⟨C', P, nb, η, hC'0, hC'm, hη, hC'η, hPb, H⟩ := key
    have hfn := final_num (C := C') (Cm := Cm) (M₀ := M₀) (Mφ := Mφ) (Mf := Mf) (Λ := Lam)
      (κ := κ) (Kφ := Kφ) (Kf := Kf) (R := R) (r := R ^ (α : ℝ)) (η := η)
      (H := R ^ (2 + (α : ℝ)) * H₂) (ε₀ := ε₀) (ε₁ := ε₁) (P := P) (nb := nb) (M := m)
      hC'0 hC'm hη hC'η hκ hH.hM₀ hH.hMφ hH.hMf hLam hKφ0.le hKf0.le hR.le hRr
      (by positivity) (by positivity) hε₀.le (by rw [← hK₂]; linarith) hε₁' hPb
    obtain ⟨h1, h2, h3⟩ := H y hy i j
    refine ⟨h1.trans hfn, h2.trans hfn, fun z hz ↦ (h3 z hz).trans
      (mul_le_mul_of_nonneg_right hfn (by positivity))⟩
  rcases hcase with hx₀ | hint
  · -- half-balls
    set x₀' := Lemma627.tangential x₀ with hx₀'
    have hιx₀ : Lemma627.flatEmbed m x₀' = x₀ := (eq_flatEmbed_of_last_eq_zero hx₀).symm
    have hx₀'T : x₀' ∈ T := hT (by rw [mem_preimage, hιx₀, mem_ball, dist_self]; positivity)
    have hκx := hH.hκ x₀' hx₀'T
    set σ : ℝ := if 0 < β x₀' (Fin.last m) then 1 else -1 with hσ
    have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
    have hσκ : κ ≤ (σ • β x₀') (Fin.last m) := by
      rw [PiLp.smul_apply, smul_eq_mul, hσ]
      split_ifs with h
      · rw [abs_of_pos h] at hκx; linarith
      · push Not at h; rw [abs_of_nonpos h] at hκx; linarith
    have hβn : ‖σ • β x₀'‖ ≤ (m + 1) * Lam + 1 := by
      rw [norm_smul, Real.norm_eq_abs, hσ1, one_mul]
      refine (norm_le_sum_abs _).trans ?_
      calc ∑ i, |β x₀' i| ≤ ∑ _i : Fin (m + 1), Lam :=
            Finset.sum_le_sum fun i _ ↦ (hH.hβ i).1 x₀' hx₀'T
        _ = (m + 1) * Lam := by simp
        _ ≤ (m + 1) * Lam + 1 := by linarith
    obtain ⟨bt, C, hC, hCle, HUθ, hbtn, hCη⟩ := HG _ hσκ hβn
    have hbt : 0 < bt (Fin.last m) := by rw [hbtn]; linarith
    have hnb : κ ≤ ‖bt‖ := by
      have := PiLp.norm_apply_le bt (Fin.last m)
      rw [Real.norm_eq_abs, abs_of_pos hbt] at this
      rw [hbtn] at hbt
      linarith [hbtn ▸ hσκ]
    have Hb := local_boundary hα hα1 hlam hLam hσ1 hbt HUθ hH hR hR1 hx₀ hB hT hH₂ hHol
    set η := ‖σ • β (Lemma627.tangential x₀) - bt‖ with hη
    have hηe : η = ‖bt - σ • β x₀'‖ := by rw [hη, norm_sub_rev]
    set Q := Mφ + Lam * M₀ + Kφ * (R + (m * Lam * (2 * R) + η)) * W with hQ
    have hQ0 : 0 ≤ Q := by have := hH.hMφ; have := hH.hM₀; positivity
    refine ⟨C, 4 * Q, ‖bt‖, η, hC.le, hCle.trans (by linarith), norm_nonneg _,
      by rw [hηe]; exact hCη, ?_, ?_⟩
    · rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hQ0 hκ hnb) (by norm_num)
    · intro y hy i j
      have := Hb y hy i j
      simpa only [hKφ, hKf] using this
  · -- interior balls
    have Hi := local_interior hα1 hlam hLam HU₁ hH hR hR1 hint hB hT hH₂ hHol
    refine ⟨C₁, 4 * 0, ‖eN m‖, 0, hC₁.le, by linarith, le_rfl,
      by rw [mul_zero]; exact hε₁0.le, ?_, ?_⟩
    · have : 0 ≤ 4 * (Mφ + Lam * M₀ + Kφ * (R + (m * Lam * (2 * R) + 0)) * W) / κ := by
        have := hH.hMφ; have := hH.hM₀; positivity
      simpa using this
    · intro y hy i j
      have := Hi y hy i j
      simpa only [hKf] using this

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
