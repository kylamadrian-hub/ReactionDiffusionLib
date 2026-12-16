/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Thm922Eps
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor925

/-!
# Gilbarg–Trudinger Theorem 9.22 (the weak Harnack inequality) and Corollary 9.25

`weak_harnack_eps` for `ε = 1/(m+1)`, `m ∈ ℕ`, and `‖f⁺‖ₙ ≤ ‖f‖ₙ`; then Corollary 9.25 from
`gt_cor_9_25_of_thm_9_22`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_thm_9_22_proof`: the statement of
  `ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22`.
* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_cor_9_25_proof`: the statement of
  `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_25`.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

open MeasureTheory Metric
open scoped ENNReal

/-- **Gilbarg–Trudinger Theorem 9.22** (p. 246), the statement of
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22`. -/
theorem gt_thm_9_22_proof {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → (∀ᵐ x ∂(volume.restrict (ball y (2 * R))), 0 ≤ u x) →
        ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)),
          ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p) ^ p⁻¹ ≤
            ENNReal.ofReal C *
              (ENNReal.ofReal (u x') +
                ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
  obtain ⟨p, D, A₀, hp, hD, hA₀, H⟩ := weak_harnack_eps hn γ K
  refine ⟨p, D * (A₀ + 1) + 1, hp, by positivity, ?_⟩
  intro Ω a b c u f Du D2u lam ν R y hΩ hcond hu hLu hf hB hu0 hK
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hlam : 0 < lam := hcond.1
  have hall := ae_all_iff.2 fun m : ℕ =>
    H hΩ hcond hu hLu hf hB hu0 hK hR (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with x' hx'
  set E := eLpNorm f n (volume.restrict (ball y (2 * R)))
  set Fp := eLpNorm (fun x ↦ (f x)⁺) n (volume.restrict (ball y (2 * R)))
  have hFE : ENNReal.ofReal Fp.toReal ≤ E := by
    have hm : AEStronglyMeasurable (fun x ↦ (f x)⁺) (volume.restrict (ball y (2 * R))) := by
      simpa [posPart_def] using
        (hf.pos_part.mono_measure (Measure.restrict_mono hB le_rfl)).aestronglyMeasurable
    refine ENNReal.ofReal_toReal_le.trans (eLpNorm_mono hm fun x => ?_)
    rw [Real.norm_of_nonneg (posPart_nonneg _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  set T := ENNReal.ofReal (u x') + ENNReal.ofReal (R / lam) * E
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / (D + 1) by positivity)
  have hx := hx' m
  have h1 : ENNReal.ofReal (A₀ * (R / lam) * Fp.toReal + 1 / ((m : ℝ) + 1)) ≤
      ENNReal.ofReal A₀ * (ENNReal.ofReal (R / lam) * E) + ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA₀]
    rw [mul_assoc]
    gcongr
  have h2 : ENNReal.ofReal D * (ENNReal.ofReal (u x') + ENNReal.ofReal A₀ *
      (ENNReal.ofReal (R / lam) * E)) ≤ ENNReal.ofReal (D * (A₀ + 1) + 1) * T := by
    calc ENNReal.ofReal D * (ENNReal.ofReal (u x') + ENNReal.ofReal A₀ *
          (ENNReal.ofReal (R / lam) * E))
        ≤ ENNReal.ofReal D * (ENNReal.ofReal (A₀ + 1) * T) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          simp only [T, mul_add]
          exact add_le_add
            (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (by linarith)))
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le)
      _ = ENNReal.ofReal (D * (A₀ + 1)) * T := by
          rw [ENNReal.ofReal_mul hD, mul_assoc]
      _ ≤ ENNReal.ofReal (D * (A₀ + 1) + 1) * T := by
          gcongr; linarith
  have h3 : ENNReal.ofReal D * ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ (η : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have : D * (1 / ((m : ℝ) + 1)) ≤ (D + 1) * (η / (D + 1)) := by
      calc D * (1 / ((m : ℝ) + 1)) ≤ (D + 1) * (1 / ((m : ℝ) + 1)) := by
            gcongr; linarith
        _ ≤ (D + 1) * (η / (D + 1)) := by gcongr
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  calc _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (u x') +
        ENNReal.ofReal (A₀ * (R / lam) * Fp.toReal + 1 / ((m : ℝ) + 1))) := hx
    _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (u x') + (ENNReal.ofReal A₀ *
        (ENNReal.ofReal (R / lam) * E) + ENNReal.ofReal (1 / ((m : ℝ) + 1)))) := by gcongr
    _ = ENNReal.ofReal D * (ENNReal.ofReal (u x') + ENNReal.ofReal A₀ *
        (ENNReal.ofReal (R / lam) * E)) +
          ENNReal.ofReal D * ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by ring
    _ ≤ ENNReal.ofReal (D * (A₀ + 1) + 1) * T + η := add_le_add h2 h3

/-- **Gilbarg–Trudinger Corollary 9.25** (p. 250), the statement of
`ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_25`. -/
theorem gt_cor_9_25_proof {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = 0) →
        (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ u x) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          u x ≤ C * u x' :=
  gt_cor_9_25_of_thm_9_22 hn γ K (gt_thm_9_22_proof hn γ K)

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
