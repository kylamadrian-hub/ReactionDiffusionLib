/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling

/-!
# Splitting off one space coordinate: `ℝ × ℝ^{d+1} ≅ ℝ × (ℝ × ℝ^d)`

For `k : Fin (d + 1)`, `sliceSplit k (t, x) = (x^k, (t, x′))`, `x′ ∈ ℝ^d` the remaining
coordinates (`Fin.removeNth`), is a measurable equivalence preserving Lebesgue measure
(`measurePreserving_sliceSplit`); its inverse is `(s, (t, y)) ↦ (t, Fin.insertNth k s y)`.
This is the change of variables behind the slice step of the oblique half-space estimate (the
equation on each slice `{x^k = s}` is parabolic in `(t, x′) ∈ ℝ × ℝ^d`, where Krylov,
Theorem 4.3.8 applies in dimension `d`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- `(t, x) ↦ (x^k, (t, x′))`. -/
noncomputable def sliceSplit (k : Fin (d + 1)) :
    ℝ × (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (ℝ × (Fin d → ℝ)) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k)).trans
    MeasurableEquiv.prodAssoc.symm).trans
    ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc)

theorem sliceSplit_apply (k : Fin (d + 1)) (z : ℝ × (Fin (d + 1) → ℝ)) :
    sliceSplit k z = (z.2 k, (z.1, fun j => z.2 (k.succAbove j))) := rfl

theorem sliceSplit_symm_apply (k : Fin (d + 1)) (s t : ℝ) (y : Fin d → ℝ) :
    (sliceSplit k).symm (s, (t, y)) = (t, Fin.insertNth k s y) := rfl

/-- **`sliceSplit k` preserves Lebesgue measure.** -/
theorem measurePreserving_sliceSplit (k : Fin (d + 1)) :
    MeasurePreserving (sliceSplit k) (volume : Measure (ℝ × (Fin (d + 1) → ℝ)))
      (volume : Measure (ℝ × (ℝ × (Fin d → ℝ)))) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k))
      (volume : Measure (ℝ × (Fin (d + 1) → ℝ))) (volume : Measure (ℝ × (ℝ × (Fin d → ℝ)))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k)
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      ℝ × (ℝ × (Fin d → ℝ)) ≃ᵐ (ℝ × ℝ) × (Fin d → ℝ)) volume volume :=
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Fin d → ℝ)).symm _
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl (Fin d → ℝ)) :
        (ℝ × ℝ) × (Fin d → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin d → ℝ)) volume volume :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).prod
      (MeasurePreserving.id (volume : Measure (Fin d → ℝ)))
  have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ℝ × ℝ) × (Fin d → ℝ) ≃ᵐ ℝ × (ℝ × (Fin d → ℝ))) volume volume :=
    volume_preserving_prodAssoc
  exact (h4.comp h3).comp (h2.comp h1)

/-- **Slice Fubini on the half-space cylinder.** For measurable `F ≥ 0`,
`∫_Q F = ∫_{s > 0} ∫_{ℝ^{d+1}_T} F(t, x′ with x^k = s) d(t, x′) ds`,
`Q = {t > T, x^k > 0}`, the inner domain being the `d`-dimensional `ℝ^{d+1}_T` of `(t, x′)`. -/
theorem lintegral_neumannCyl_slice (k : Fin (d + 1)) (T : WithBot ℝ)
    {F : ℝ × (Fin (d + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in neumannCyl k T, F z =
      ∫⁻ s in Ioi 0, ∫⁻ w in halfSpace d T, F ((sliceSplit k).symm (s, w)) := by
  have hpre : neumannCyl k T = (sliceSplit k) ⁻¹' (Ioi 0 ×ˢ halfSpace d T) := by
    ext z
    simp [neumannCyl, halfSpace, sliceSplit_apply, and_comm]
  rw [hpre]
  calc ∫⁻ z in (sliceSplit k) ⁻¹' (Ioi 0 ×ˢ halfSpace d T), F z
      = ∫⁻ z in (sliceSplit k) ⁻¹' (Ioi 0 ×ˢ halfSpace d T),
          F ((sliceSplit k).symm ((sliceSplit k) z)) := by
        simp
    _ = ∫⁻ w in Ioi 0 ×ˢ halfSpace d T, F ((sliceSplit k).symm w) :=
        (measurePreserving_sliceSplit k).setLIntegral_comp_preimage_emb
          (sliceSplit k).measurableEmbedding (fun w => F ((sliceSplit k).symm w))
          (Ioi 0 ×ˢ halfSpace d T)
    _ = ∫⁻ s in Ioi 0, ∫⁻ w in halfSpace d T, F ((sliceSplit k).symm (s, w)) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod _ (hF.comp (sliceSplit k).symm.measurable).aemeasurable

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
