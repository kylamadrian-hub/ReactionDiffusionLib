/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.PartialC1
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The `L¹` Poincaré inequality on a cube, for coordinate-line derivatives

For a function `g` on an open set `U ⊆ ℝ^d` whose coordinate-line derivatives `∂_i g` exist and
are continuous on `U`, and a closed cube `P = Π_i [c_i, c_i + r] ⊆ U`,
`∫_P ‖g − g_P‖ ≤ |B_1| r Σ_i ∫_P ‖∂_i g‖`, where `|B_1|` is the volume of the unit ball of
`ℝ^d` (sup norm). This is the spatial Poincaré inequality used in Krylov, *Lectures on Elliptic
and Parabolic Equations in Sobolev Spaces*, GSM 96, Lemma 4.2.2 (proof, inequality (2), with
`p = 1`).

The proof applies the Poincaré–Wirtinger inequality of TauCeti
(`TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex`, `C¹` functions on bounded convex
sets) after `contDiffOn_of_hasDerivAt_update` (`PartialC1.lean`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- The closed cube `Π_i [c_i, c_i + r]` (the spatial factor of `pbox`). -/
def cube (c : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) := univ.pi fun i => Icc (c i) (c i + r)

theorem measurableSet_cube (c : Fin d → ℝ) (r : ℝ) : MeasurableSet (cube c r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem volume_cube (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (cube c r) = ENNReal.ofReal (r ^ d) := by
  rw [cube, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_pow hr]

theorem measureReal_cube (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (cube c r) = r ^ d := by
  rw [measureReal_def, volume_cube c hr, ENNReal.toReal_ofReal (by positivity)]

theorem diam_cube_le (c : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) : diam (cube c r) ≤ r := by
  refine diam_le_of_forall_dist_le hr fun x hx y hy => (dist_pi_le_iff hr).2 fun i => ?_
  have hx' := hx i (mem_univ _)
  have hy' := hy i (mem_univ _)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

/-- **`L¹` Poincaré inequality on a cube** for continuous coordinate-line derivatives:
`∫_P ‖g − g_P‖ ≤ |B_1| r Σ_i ∫_P ‖∂_i g‖`. -/
theorem lintegral_enorm_sub_setAverage_cube_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : (Fin d → ℝ) → F}
    {g' : Fin d → (Fin d → ℝ) → F} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hg : ∀ i, ∀ y ∈ U, HasDerivAt (fun s => g (Function.update y i s)) (g' i y) (y i))
    (hc : ∀ i, ContinuousOn (g' i) U) {c : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hP : cube c r ⊆ U) :
    ∫⁻ x in cube c r, ‖g x - ⨍ y in cube c r, g y‖ₑ ≤
      ENNReal.ofReal (volume.real (ball (0 : Fin d → ℝ) 1) * r) *
        ∑ i, ∫⁻ x in cube c r, ‖g' i x‖ₑ := by
  have hC1 : ContDiffOn ℝ 1 g (cube c r) := (contDiffOn_of_hasDerivAt_update hU hg hc).mono hP
  have hconv : Convex ℝ (cube c r) := convex_pi fun i _ => convex_Icc _ _
  have hb : Bornology.IsBounded (cube c r) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).isBounded
  have hvol : volume (cube c r) ≠ 0 := by
    rw [volume_cube c hr.le, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h := TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex (μ := volume) hconv hb hC1
    subset_rfl hvol (p := 1) le_rfl
  simp only [ENNReal.rpow_one, Real.rpow_one, Module.finrank_fin_fun] at h
  refine h.trans ?_
  gcongr ?_ * ?_
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [measureReal_cube c hr.le]
    have hdiam := diam_cube_le c hr.le
    have hpow : diam (cube c r) ^ (d + 1) ≤ r ^ (d + 1) :=
      pow_le_pow_left₀ diam_nonneg hdiam _
    have hB : 0 ≤ volume.real (ball (0 : Fin d → ℝ) 1) := measureReal_nonneg
    calc volume.real (ball (0 : Fin d → ℝ) 1) * diam (cube c r) ^ (d + 1) / r ^ d
        ≤ volume.real (ball (0 : Fin d → ℝ) 1) * r ^ (d + 1) / r ^ d := by gcongr
      _ = volume.real (ball (0 : Fin d → ℝ) 1) * r := by
        rw [pow_succ]; field_simp
  · rw [← lintegral_finsetSum' _ fun i _ =>
      ((hc i).mono hP).eNorm.aemeasurable (measurableSet_cube c r)]
    refine setLIntegral_mono' (measurableSet_cube c r) fun y hy => ?_
    rw [(hasFDerivAt_of_hasDerivAt_update hU hg hc (hP hy)).fderiv]
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
    exact ENNReal.ofReal_le_ofReal (norm_partialsCLM_le _)

end ReactionDiffusionLib.ParabolicSobolev

end
