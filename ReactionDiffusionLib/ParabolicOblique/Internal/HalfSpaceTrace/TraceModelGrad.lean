/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.TraceModel
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.Interp

/-!
# The half-space model in trace form with the full four-term norm

Under the lift hypothesis of `trace_model`, the estimate (ii) holds with the left side
`‖∂_t w‖ + ‖D²w‖ + √λ‖Dw‖ + λ‖w‖` (`wNormH`) (`trace_model_wNormH`): the term `√λ‖Dw‖` is
bounded by `2d (‖D²w‖ + λ‖w‖)` by the scaled interpolation inequality on `Q_T`
(`sqrt_mul_eLpNorm_ux_le`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Theorem 4.3.8).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Assembly
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `√λ ‖Du‖ ≤ 2d (‖D²u‖ + λ‖u‖)` on `Q_T`, `λ > 0`, `1 < p < ∞`. -/
theorem sqrt_mul_eLpNorm_gradNorm_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx) {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p (volume.restrict (neumannCyl k T)) ≤
      2 * (d : ℝ≥0∞) * (eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T))) := by
  set μ := volume.restrict (neumannCyl k T)
  have hm : ∀ i, AEStronglyMeasurable (ux i) μ := fun i => (hu.2.2.1 i).aestronglyMeasurable
  have hmm : ∀ i j, AEStronglyMeasurable (uxx i j) μ := fun i j =>
    (hu.2.2.2.1 i j).aestronglyMeasurable
  calc ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p μ
      ≤ ENNReal.ofReal (Real.sqrt lam) * ∑ i, eLpNorm (ux i) p μ := by
        gcongr; exact eLpNorm_gradNorm_le hp.le hm
    _ = ∑ i, ENNReal.ofReal (Real.sqrt lam) * eLpNorm (ux i) p μ := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin d, (2 * ENNReal.ofReal lam * eLpNorm u p μ + eLpNorm (hessNorm uxx) p μ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (sqrt_mul_eLpNorm_ux_le hp hpt (measurableSet_neumannCyl k T) i
          (fun z hz r hr => neumannCyl_add_mem i hz hr) hu hlam).trans ?_
        gcongr
        exact eLpNorm_entry_le_hessNorm hmm i i
    _ = (d : ℝ≥0∞) * (2 * ENNReal.ofReal lam * eLpNorm u p μ + eLpNorm (hessNorm uxx) p μ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (d : ℝ≥0∞) * (2 * ENNReal.ofReal lam * eLpNorm u p μ +
          2 * eLpNorm (hessNorm uxx) p μ) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (le_mul_of_one_le_left zero_le one_le_two)) zero_le
    _ = _ := by ring

/-- **The half-space model in trace form, full four-term norm** (lift as a hypothesis). -/
theorem trace_model_wNormH {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {n : ℕ} (k : Fin (n + 1)) {NL : ℝ≥0} (hlift : ∀ T, HasHalfSpaceLift p k T NL) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 1 ≤ lam → ∀ T : WithBot ℝ,
      ∀ w wt wx wxx, IsW12pSobolev p (neumannCyl k T) w wt wx wxx →
        ∀ g gt gx, IsLiftClassG p (neumannCyl k T) g gt gx →
        IsW01pZero p (neumannCyl k T) (fun z => wx k z - g z) →
        wNormH p (neumannCyl k T) lam w wt wx wxx ≤
          (N : ℝ≥0∞) * (eLpNorm (fun z => modelOp (fun _ => A) wxx z + wt z -
              (lam : ℂ) * w z) p (volume.restrict (neumannCyl k T)) +
            gNormH p (neumannCyl k T) lam g gt gx) := by
  obtain ⟨N, hN⟩ := trace_model hκ hp hp' k hlift
  refine ⟨(1 + 2 * ((n + 1 : ℕ) : ℝ≥0)) * N, fun A hA lam hlam T w wt wx wxx hw g gt gx hg hB =>
    ?_⟩
  have hX := (hN A hA lam hlam T).2 w wt wx wxx hw g gt gx hg hB
  have hG := sqrt_mul_eLpNorm_gradNorm_le hp hp'.ne k T hw (zero_lt_one.trans_le hlam)
  set μ := volume.restrict (neumannCyl k T)
  set a := eLpNorm wt p μ
  set b := eLpNorm (hessNorm wxx) p μ
  set c := ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm wx) p μ
  set e := ENNReal.ofReal lam * eLpNorm w p μ
  set R := eLpNorm (fun z => modelOp (fun _ => A) wxx z + wt z - (lam : ℂ) * w z) p μ +
    gNormH p (neumannCyl k T) lam g gt gx
  have hc : c ≤ 2 * ((n + 1 : ℕ) : ℝ≥0∞) * (a + b + e) :=
    hG.trans (mul_le_mul_of_nonneg_left (by rw [add_assoc]; exact le_add_self) zero_le)
  calc wNormH p (neumannCyl k T) lam w wt wx wxx = (a + b + e) + c := by
        simp only [wNormH, a, b, c, e, μ]; ring
    _ ≤ (a + b + e) + 2 * ((n + 1 : ℕ) : ℝ≥0∞) * (a + b + e) := add_le_add le_rfl hc
    _ = (1 + 2 * ((n + 1 : ℕ) : ℝ≥0∞)) * (a + b + e) := by ring
    _ ≤ (1 + 2 * ((n + 1 : ℕ) : ℝ≥0∞)) * ((N : ℝ≥0∞) * R) :=
        mul_le_mul_of_nonneg_left hX zero_le
    _ = _ := by push_cast; ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
