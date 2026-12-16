/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateUnif
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Step2T

/-!
# The oblique estimate on `ℝ^{d+2}_T` (constant block-diagonal coefficients)

Our own result: `oblique_estimate_bot_unif` for `T ∈ ℝ` (`oblique_estimate_T_unif`, from
`oblique_step2_T_unif`) and for all `T ∈ [−∞, ∞)` with one constant
(`oblique_estimate_all_unif`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The oblique estimate, uniform in the direction**, on `ℝ^{d+2}_T`, `T ∈ ℝ`. -/
theorem oblique_estimate_T_unif {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∀ m : Fin (d + 1) → ℝ, m k = 0 → tanNormSq k m ≤ M →
      mSum m ≤ ENNReal.ofReal M → ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → (∀ j, j ≠ k → A k j = 0) → ∀ lam : ℝ, 0 < lam → ∀ T : ℝ,
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) (T : WithBot ℝ)) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
        (halfSpace (d + 1) (T : WithBot ℝ))] u →
      eLpNorm ut p (volume.restrict (neumannCyl k (T : WithBot ℝ))) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k (T : WithBot ℝ))) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k (T : WithBot ℝ))) ≤
        N * eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k (T : WithBot ℝ))) := by
  obtain ⟨N₂, h2⟩ := oblique_step2_T_unif hκ hp hp' k
  obtain ⟨N₄, h4⟩ := oblique_step4_unif hκ hp hp' k hM
  set S := ENNReal.ofReal M
  refine ⟨obliqueBoundConst (d + 1) κ⁻¹.toNNReal S ((1 + S) * (2 * N₂)) N₄, ?_, ?_⟩
  · unfold obliqueBoundConst
    have hS : S ≠ ∞ := ENNReal.ofReal_ne_top
    finiteness
  intro m hmk hmM hmS A hA hAk lam hlam T u ut ux uxx hu hinv
  have hQ := isW12pSobolev_mono hu (neumannCyl_subset k _)
  obtain ⟨h4t, h4u, h4x⟩ := h4 m hmk hmM (fun _ => A) hA (fun _ j hj => hAk j hj) lam hlam
    (T : WithBot ℝ)
    u ut ux uxx hQ
  have haM : AEStronglyMeasurable (fun z : ℝ × (Fin (d + 1) → ℝ) => (A k k : ℂ))
      (volume.restrict (neumannCyl k (T : WithBot ℝ))) := aestronglyMeasurable_const
  have haK : ∀ t : ℝ, |(fun _ : ℝ => A) t k k| ≤ (κ⁻¹.toNNReal : ℝ) := fun t => by
    obtain ⟨h1, h2⟩ := coeff_kk_le hA k t
    rw [abs_of_nonneg (hκ.1.le.trans h1), Real.coe_toNNReal _ (inv_nonneg.2 hκ.1.le)]
    exact h2
  have key := oblique_estimate_of_steps hp.le (isOpen_neumannCyl k _) hQ hmk haM haK lam
    (h2 m hmk A hA hAk lam hlam T u ut ux uxx hu hinv) h4t h4u h4x
  refine key.trans (mul_le_mul_left (obliqueAssemblyConst_le _ _ hmS ?_) _)
  gcongr
  exact hmS


/-- **The oblique estimate, uniform in the direction**, on `ℝ^{d+2}_T` for every
`T ∈ [−∞, ∞)`. -/
theorem oblique_estimate_all_unif {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∀ m : Fin (d + 1) → ℝ, m k = 0 → tanNormSq k m ≤ M →
      mSum m ≤ ENNReal.ofReal M → ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → (∀ j, j ≠ k → A k j = 0) → ∀ lam : ℝ, 0 < lam →
      ∀ T : WithBot ℝ, ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) T) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
        (halfSpace (d + 1) T)] u →
      eLpNorm ut p (volume.restrict (neumannCyl k T)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
        N * eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k T)) := by
  obtain ⟨N₁, hN₁, h₁⟩ := oblique_estimate_bot_unif hκ hp hp' k hM
  obtain ⟨N₂, hN₂, h₂⟩ := oblique_estimate_T_unif hκ hp hp' k hM
  refine ⟨max N₁ N₂, max_ne_top hN₁ hN₂, fun m hmk hmM hmS A hA hAk lam hlam T => ?_⟩
  induction T using WithBot.recBotCoe with
  | bot =>
    intro u ut ux uxx hu hi
    refine (h₁ m hmk hmM hmS A hA hAk lam hlam u ut ux uxx hu hi).trans ?_
    gcongr
    exact le_max_left _ _
  | coe T =>
    intro u ut ux uxx hu hi
    refine (h₂ m hmk hmM hmS A hA hAk lam hlam T u ut ux uxx hu hi).trans ?_
    gcongr
    exact le_max_right _ _

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
