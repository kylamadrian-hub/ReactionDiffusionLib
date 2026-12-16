/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueModelBot
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half

/-!
# Existence for the oblique model on `ℝ^{d+1}_T`

Our own result, following Krylov's device for `T > −∞` (GSM 96, proof of Theorem 4.3.8,
pp. 110–111: extend `f` by zero for `t ≤ T`, solve on `ℝ^{d+2}`, restrict): for every
`T ∈ [−∞, ∞)` and `f ∈ L_p(Q_T)`, `Q_T = {t > T, x^k > 0}`, the oblique problem with constant
coefficients and any constant direction `ℓ` (`ℓ^k ≠ 0`) has an `R_ℓ`-invariant solution
`u ∈ W^{1,2}_p(ℝ^{d+2}_T)` (`oblique_solv_const`). Uniqueness and the estimate for `T > −∞` are not
proved here.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

theorem neumannCyl_subset_bot (k : Fin d) (T : WithBot ℝ) : neumannCyl k T ⊆ neumannCyl k ⊥ :=
  fun _ hz => ⟨Ch04b.halfSpace_subset_bot T hz.1, hz.2⟩

/-- **Existence for the oblique model on `ℝ^{d+1}_T`** (constant coefficients, any direction). -/
theorem oblique_solv_const {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    {k : Fin (d + 1)} {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : IsCh4Coeff κ (fun _ => A)) (T : WithBot ℝ)
    {f : ℝ × (Fin (d + 1) → ℝ) → ℂ} (hf : MemLp f p (volume.restrict (neumannCyl k T))) :
    ∃ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) T) u ut ux uxx ∧
      (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace (d + 1) T)] u ∧
      ∀ᵐ z ∂volume.restrict (neumannCyl k T),
        modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z = f z := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hm := measurableSet_neumannCyl k T
  have hg : MemLp ((neumannCyl k T).indicator f) p (volume.restrict (neumannCyl k ⊥)) := by
    rw [memLp_indicator_iff_restrict hm.nullMeasurableSet, Measure.restrict_restrict hm,
      inter_eq_left.2 (neumannCyl_subset_bot k T)]
    exact hf
  obtain ⟨u, ut, ux, uxx, hu, hi, hres⟩ := oblique_solv_const_bot hκ hp hpt hℓ hlam hA hg
  refine ⟨u, ut, ux, uxx, isW12pSobolev_mono hu (Ch04b.halfSpace_subset_bot T),
    ae_restrict_of_ae_restrict_of_subset (Ch04b.halfSpace_subset_bot T) hi, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset_bot k T) hres,
    ae_restrict_mem hm] with z h1 h2
  rw [h1, indicator_of_mem h2]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
