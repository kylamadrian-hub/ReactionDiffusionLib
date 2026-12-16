/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateBot
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Step4Unif

/-!
# The oblique estimate with a constant uniform in the direction (`T = −∞`)

Our own result: `oblique_estimate_bot` with one constant `N` for all `m` with `m^k = 0`,
`|m′|² ≤ M` and `∑ |m^j| ≤ M` (`oblique_estimate_bot_unif`). The constant is
`obliqueBoundConst`, an upper bound of `obliqueAssemblyConst` (`obliqueAssemblyConst_le`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `obliqueAssemblyConst` with `∑ |m^j|` replaced by a bound `S`. -/
noncomputable def obliqueBoundConst (n : ℕ) (K : ℝ≥0) (S N₂ N₄ : ℝ≥0∞) : ℝ≥0∞ :=
  2 * N₄ * (1 + K * (1 + S) * N₂) +
    (n : ℝ≥0∞) ^ 2 * ((1 + S) * N₂ + (1 + S) ^ 2 * N₄ * (1 + K * (1 + S) * N₂))

theorem obliqueAssemblyConst_le {n : ℕ} (K : ℝ≥0) {m : Fin n → ℝ} {S N₂ N₂' : ℝ≥0∞}
    (N₄ : ℝ≥0∞) (hS : mSum m ≤ S) (h2 : N₂ ≤ N₂') :
    obliqueAssemblyConst n K m N₂ N₄ ≤ obliqueBoundConst n K S N₂' N₄ := by
  unfold obliqueAssemblyConst obliqueBoundConst
  gcongr

/-- **The oblique estimate, uniform in the direction** (constant block-diagonal coefficients,
`T = −∞`). -/
theorem oblique_estimate_bot_unif {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∀ m : Fin (d + 1) → ℝ, m k = 0 → tanNormSq k m ≤ M →
      mSum m ≤ ENNReal.ofReal M → ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → (∀ j, j ≠ k → A k j = 0) → ∀ lam : ℝ, 0 < lam →
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
        (halfSpace (d + 1) ⊥)] u →
      eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k ⊥)) ≤
        N * eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k ⊥)) := by
  obtain ⟨N₂, h2⟩ := oblique_step2_bot_unif hκ hp hp' k
  obtain ⟨N₄, h4⟩ := oblique_step4_unif hκ hp hp' k hM
  set S := ENNReal.ofReal M
  refine ⟨obliqueBoundConst (d + 1) κ⁻¹.toNNReal S ((1 + S) * (2 * N₂)) N₄, ?_, ?_⟩
  · unfold obliqueBoundConst
    have hS : S ≠ ∞ := ENNReal.ofReal_ne_top
    finiteness
  intro m hmk hmM hmS A hA hAk lam hlam u ut ux uxx hu hinv
  have hQ := isW12pSobolev_mono hu (neumannCyl_subset k ⊥)
  obtain ⟨h4t, h4u, h4x⟩ := h4 m hmk hmM (fun _ => A) hA (fun _ j hj => hAk j hj) lam hlam ⊥
    u ut ux uxx hQ
  have haM : AEStronglyMeasurable (fun z : ℝ × (Fin (d + 1) → ℝ) => (A k k : ℂ))
      (volume.restrict (neumannCyl k ⊥)) := aestronglyMeasurable_const
  have haK : ∀ t : ℝ, |(fun _ : ℝ => A) t k k| ≤ (κ⁻¹.toNNReal : ℝ) := fun t => by
    obtain ⟨h1, h2⟩ := coeff_kk_le hA k t
    rw [abs_of_nonneg (hκ.1.le.trans h1), Real.coe_toNNReal _ (inv_nonneg.2 hκ.1.le)]
    exact h2
  have key := oblique_estimate_of_steps hp.le (isOpen_neumannCyl k ⊥) hQ hmk haM haK lam
    (h2 m hmk A hA hAk lam hlam u ut ux uxx hu hinv) h4t h4u h4x
  refine key.trans (mul_le_mul_left (obliqueAssemblyConst_le _ _ hmS ?_) _)
  gcongr
  exact hmS

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
