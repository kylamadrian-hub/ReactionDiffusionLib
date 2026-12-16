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
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Thm920
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Gilbarg–Trudinger (9.51): the mean value inequality

Theorem 9.20 (`ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_20_core`) with `p = 1`, `f = 0`,
`Ω = B_R(y)`, at radius `R/2` (so `B = B_R(y)`): `u ≤ C |B_R|⁻¹ ∫_{B_R} u` almost everywhere in
`B_{R/2}(y)`, hence at `y` by continuity.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_eq_9_51_core`: the statement of
  `ReactionDiffusionLib.GilbargTrudinger.gt_eq_9_51`.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ}

/-- **Gilbarg–Trudinger (9.51)** (p. 246), the statement of
`ReactionDiffusionLib.GilbargTrudinger.gt_eq_9_51`. -/
theorem gt_eq_9_51_core {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        0 < R → Condition947 (ball y R) a b c lam γ ν →
        HasW2pWeakDerivs (ball y R) n u Du D2u → ContinuousOn u (ball y R) →
        (∀ᵐ x ∂(volume.restrict (ball y R)), 0 ≤ strongOp a b c u Du D2u x) →
        (∀ᵐ x ∂(volume.restrict (ball y R)), 0 ≤ u x) →
        ν * R ^ 2 ≤ K →
        u y ≤ C / R ^ n * ∫ x in ball y R, u x := by
  obtain ⟨C, hC, H⟩ := gt_thm_9_20_core hn γ K 1 one_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set ω := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C / ω, by positivity, ?_⟩
  intro a b c u Du D2u lam ν R y hR hcond hu hcont hLu hu0 hK
  have hyB : y ∈ ball y R := mem_ball_self hR
  -- `ν ≥ 0`.
  have hν : 0 ≤ ν := by
    obtain ⟨l, L, hl, -, -, hbl, -⟩ := hcond.2.2.2 y hyB
    exact (sq_nonneg _).trans hbl
  have hR2 : 2 * (R / 2) = R := by ring
  have hK' : ν * (R / 2) ^ 2 ≤ K := by nlinarith
  have hmain := H (Ω := ball y R) (f := fun _ ↦ 0) (R := R / 2) (y := y) isOpen_ball hcond hu
    (hLu.mono fun x hx ↦ hx) MemLp.zero' (by rw [hR2]) hK'
  rw [hR2] at hmain
  -- The integral and the volume.
  have : IsFiniteMeasure (volume.restrict (ball y R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : Integrable u (volume.restrict (ball y R)) :=
    memLp_one_iff_integrable.1 (hu.2.1.mono_exponent (Nat.one_le_cast.2 hn))
  have hI : ∫⁻ z in ball y R, ENNReal.ofReal (u z) =
      ENNReal.ofReal (∫ z in ball y R, u z) :=
    (ofReal_integral_eq_lintegral_ofReal hint hu0).symm
  have hI0 : 0 ≤ ∫ z in ball y R, u z := integral_nonneg_of_ae hu0
  have hω' : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal ω :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hvol : volume (ball y R) = ENNReal.ofReal (R ^ n * ω) := by
    rw [Measure.addHaar_ball_of_pos volume y hR, finrank_euclideanSpace, Fintype.card_fin, hω',
      ← ENNReal.ofReal_mul (by positivity)]
  have hRω : 0 < R ^ n * ω := by positivity
  set M : ℝ := C / ω / R ^ n * ∫ z in ball y R, u z
  have hbound : ∀ᵐ x ∂(volume.restrict (ball y (R / 2))), u x ≤ M := by
    filter_upwards [hmain] with x hx
    simp only [ENNReal.rpow_one, inv_one, eLpNorm_fun_zero, mul_zero, add_zero, hI, hvol] at hx
    rw [← ENNReal.ofReal_inv_of_pos hRω, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC.le] at hx
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hx |>.trans_eq ?_
    simp only [M]
    field_simp
  have hcont' : ContinuousOn u (ball y (R / 2)) :=
    hcont.mono (ball_subset_ball (by linarith))
  exact hcont'.le_of_ae_le isOpen_ball continuousOn_const hbound y (mem_ball_self (by linarith))

end ReactionDiffusionLib.GilbargTrudinger

end
