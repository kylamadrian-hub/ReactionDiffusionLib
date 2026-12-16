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
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Thm920Pointwise
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Gilbarg–Trudinger Theorem 9.20 (the estimate (9.48))

The pointwise estimate `ReactionDiffusionLib.GilbargTrudinger.thm920_pointwise` on the balls
`B_R(x) ⊂ B_{2R}(y)`, `x ∈ B_R(y)`, rewritten with the normalised integral over `B = B_{2R}(y)`:
`R^(-n/p) ‖u⁺‖_{Lᵖ(B)} = 2^(n/p) ωₙ^(1/p) ((1/|B|) ∫_B (u⁺)^p)^(1/p)`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_20_core`: the statement of
  `ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_20`.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ}

/-- `ofReal (g⁺) = ofReal g`. -/
theorem ofReal_posPart (t : ℝ) : ENNReal.ofReal t⁺ = ENNReal.ofReal t := by
  rcases le_total t 0 with h | h
  · rw [posPart_eq_zero.2 h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [posPart_eq_self.2 h]

/-- The normalisation `R^(-n/p) ‖g⁺‖_{Lᵖ(B)} = 2^(n/p) ωₙ^(1/p) ((1/|B|) ∫_B (g⁺)^p)^(1/p)` for
`B = B_{2R}(y)`. -/
theorem ofReal_rpow_mul_eLpNorm_posPart_eq (hn : 0 < n) {R p : ℝ} (hR : 0 < R) (hp : 0 < p)
    (y : EuclideanSpace ℝ (Fin n)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable (fun z ↦ (g z)⁺) (volume.restrict (ball y (2 * R)))) :
    ENNReal.ofReal (R ^ (-(n : ℝ) / p)) *
        eLpNorm (fun z ↦ (g z)⁺) (ENNReal.ofReal p) (volume.restrict (ball y (2 * R))) =
      ENNReal.ofReal (2 ^ ((n : ℝ) / p) *
          (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ^ p⁻¹) *
        ((volume (ball y (2 * R)))⁻¹ * ∫⁻ z in ball y (2 * R), ENNReal.ofReal (g z) ^ p) ^ p⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set ω := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hω' : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hvol : volume (ball y (2 * R)) = ENNReal.ofReal ((2 * R) ^ n * ω) := by
    rw [Measure.addHaar_ball_of_pos volume y (by positivity), finrank_euclideanSpace,
      Fintype.card_fin, hω', ← ENNReal.ofReal_mul (by positivity)]
  have hI : eLpNorm (fun z ↦ (g z)⁺) (ENNReal.ofReal p) (volume.restrict (ball y (2 * R))) =
      (∫⁻ z in ball y (2 * R), ENNReal.ofReal (g z) ^ p) ^ p⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal hp.le, one_div]
    congr 1
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (posPart_nonneg _), ofReal_posPart]
  have hX : 0 < (2 * R) ^ n * ω := by positivity
  rw [hI, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), hvol,
    ← ENNReal.ofReal_inv_of_pos hX, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hX.le)
      (inv_nonneg.2 hp.le), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have h2 : (0 : ℝ) < 2 ^ ((n : ℝ) / p) := by positivity
  have hRp : (0 : ℝ) < R ^ ((n : ℝ) / p) := by positivity
  have hωp : (0 : ℝ) < ω ^ p⁻¹ := by positivity
  rw [Real.inv_rpow hX.le, Real.mul_rpow (by positivity) hω.le,
    ← Real.rpow_natCast_mul (by positivity), Real.mul_rpow (by norm_num) hR.le, neg_div,
    Real.rpow_neg hR.le, ← div_eq_mul_inv (n : ℝ) p]
  field_simp

/-- **Gilbarg–Trudinger Theorem 9.20** (p. 244), the statement of
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_20`. -/
theorem gt_thm_9_20_core {n : ℕ} (hn : 0 < n) (γ K p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), f x ≤ strongOp a b c u Du D2u x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K →
        ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (u x) ≤ ENNReal.ofReal C *
            (((volume (ball y (2 * R)))⁻¹ *
                ∫⁻ z in ball y (2 * R), ENNReal.ofReal (u z) ^ p) ^ p⁻¹ +
              ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
  obtain ⟨C, hC, H⟩ := thm920_pointwise hn γ K p hp
  set ω := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  set M : ℝ := 2 ^ ((n : ℝ) / p) * ω ^ p⁻¹
  have hM : 0 ≤ M := by positivity
  refine ⟨C * (M + 1), by positivity, ?_⟩
  intro Ω a b c u f Du D2u lam ν R y hΩ hcond hu hLu hf hB hK
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  obtain ⟨ū, hūu, hūc, hbd⟩ := H hΩ hcond hu hLu hf hB hK hR
  have hlam : 0 < lam := hcond.1
  have hRB : ball y R ⊆ Ω := (ball_subset_ball (by linarith)).trans hB
  have hu2 : ∀ᵐ z ∂volume.restrict (ball y (2 * R)), ū z = u z :=
    ae_restrict_of_ae_restrict_of_subset hB hūu
  have hint : ∫⁻ z in ball y (2 * R), ENNReal.ofReal (u z) ^ p =
      ∫⁻ z in ball y (2 * R), ENNReal.ofReal (ū z) ^ p :=
    lintegral_congr_ae (hu2.mono fun z hz ↦ by simp only [hz])
  rw [hint]
  have hfneg : MemLp (fun z ↦ (f z)⁻) n (volume.restrict Ω) := by
    simpa [negPart_def] using hf.neg_part
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hRB hūu,
    ae_restrict_mem measurableSet_ball] with x hx hxB
  rw [← hx]
  have hsubB : closedBall x R ⊆ ball y (2 * R) := fun z hz ↦ by
    rw [mem_ball]
    have h1 := mem_closedBall.1 hz
    have h2 := mem_ball.1 hxB
    linarith [dist_triangle z x y]
  have hsub : closedBall x R ⊆ Ω := hsubB.trans hB
  have hball : ball x R ⊆ ball y (2 * R) := ball_subset_closedBall.trans hsubB
  set Np := eLpNorm (fun z ↦ (ū z)⁺) (ENNReal.ofReal p) (volume.restrict (ball x R))
  set Nf := eLpNorm (fun z ↦ (f z)⁻) n (volume.restrict (ball x R))
  have hNp : Np ≠ ⊤ := ((continuous_posPart.comp_continuousOn
    (hūc.mono hsub)).memLp_restrict_of_subset_isCompact (isCompact_closedBall x R)
      measurableSet_ball ball_subset_closedBall _).eLpNorm_ne_top
  have hNf : Nf ≠ ⊤ := (hfneg.mono_measure (Measure.restrict_mono
    (ball_subset_closedBall.trans hsub) le_rfl)).eLpNorm_ne_top
  have hNp2 : Np ≤ eLpNorm (fun z ↦ (ū z)⁺) (ENNReal.ofReal p)
      (volume.restrict (ball y (2 * R))) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)
  have hNf2 : Nf ≤ eLpNorm f n (volume.restrict (ball y (2 * R))) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)).trans
      (eLpNorm_mono (hfneg.mono_measure (Measure.restrict_mono hB le_rfl)).aestronglyMeasurable
        fun z ↦ by
        rw [Real.norm_of_nonneg (negPart_nonneg _), Real.norm_eq_abs]
        rw [negPart_def]
        exact sup_le (neg_le_abs _) (abs_nonneg _))
  have key := ofReal_rpow_mul_eLpNorm_posPart_eq hn hR hp y (g := ū)
    ((continuous_posPart.comp_continuousOn (hūc.mono hB)).aestronglyMeasurable
      measurableSet_ball)
  have hRn : 0 ≤ R ^ (-(n : ℝ) / p) := by positivity
  have hRl : 0 ≤ R / lam := by positivity
  calc ENNReal.ofReal (ū x)
      ≤ ENNReal.ofReal (C * (R ^ (-(n : ℝ) / p) * Np.toReal + R / lam * Nf.toReal)) :=
        ENNReal.ofReal_le_ofReal (hbd x hxB)
    _ = ENNReal.ofReal C * (ENNReal.ofReal (R ^ (-(n : ℝ) / p)) * Np +
          ENNReal.ofReal (R / lam) * Nf) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hRn, ENNReal.ofReal_mul hRl, ENNReal.ofReal_toReal hNp,
          ENNReal.ofReal_toReal hNf]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (R ^ (-(n : ℝ) / p)) *
          eLpNorm (fun z ↦ (ū z)⁺) (ENNReal.ofReal p) (volume.restrict (ball y (2 * R))) +
          ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
        gcongr
    _ = ENNReal.ofReal C * (ENNReal.ofReal M *
          ((volume (ball y (2 * R)))⁻¹ * ∫⁻ z in ball y (2 * R), ENNReal.ofReal (ū z) ^ p) ^ p⁻¹ +
          ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
        rw [key]
    _ ≤ ENNReal.ofReal (C * (M + 1)) *
          (((volume (ball y (2 * R)))⁻¹ *
            ∫⁻ z in ball y (2 * R), ENNReal.ofReal (ū z) ^ p) ^ p⁻¹ +
          ENNReal.ofReal (R / lam) * eLpNorm f n (volume.restrict (ball y (2 * R)))) := by
        rw [ENNReal.ofReal_mul hC.le, mul_assoc]
        gcongr ENNReal.ofReal C * ?_
        rw [mul_add]
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (M + 1) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        exact add_le_add (by gcongr; linarith) (le_mul_of_one_le_left zero_le h1)

end ReactionDiffusionLib.GilbargTrudinger

end
