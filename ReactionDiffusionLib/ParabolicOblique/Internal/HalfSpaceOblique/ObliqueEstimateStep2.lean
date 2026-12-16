/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Step4

/-!
# The oblique half-space estimate, conditional on Step 2 only

Our own result. Krylov's normal form on `ℝ^{d+1}`: `a = a(t)` a Chapter 4 coefficient with
`a^{kj} = 0` (`j ≠ k`), `ℓ = e_k + m`, `m^k = 0`, `Q = {t > T, x^k > 0}`, `1 < p < ∞`, `λ > 0`.
Combining Step 4 (`oblique_step4`) with Steps 3 and 5 (`oblique_estimate_of_steps`):
for `u ∈ W^{1,2}_p(Q)`, if `‖D_i D_ℓ u‖ ≤ N₂ ‖u_t + a^{ij} D_{ij} u − λu‖` for all `i`
(Step 2, the Dirichlet problem for `D_ℓ u`), then
`‖u_t‖ + ‖D²u‖ + λ‖u‖ ≤ N ‖u_t + a^{ij} D_{ij} u − λu‖` in `L_p(Q)`, with
`N = obliqueAssemblyConst (d + 1) κ⁻¹ m N₂ N₄` (`oblique_estimate_of_step2`), `N₄` depending
only on `d, κ, p, m`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

theorem coeff_kk_le {κ : ℝ} {a : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (ha : IsCh4Coeff κ a) (k : Fin (d + 1)) (t : ℝ) : κ ≤ a t k k ∧ a t k k ≤ κ⁻¹ := by
  have h := ha.2.2 t (Pi.single k 1)
  have h1 : ∑ I, ∑ J, a t I J * (Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) I *
      (Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) J = a t k k := by
    simp [Pi.single_apply]
  have h2 : ∑ I, (Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) I ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [h1, h2, mul_one, mul_one] at h
  exact h

/-- **The oblique half-space estimate, conditional on Step 2.** -/
theorem oblique_estimate_of_step2 {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ) (hmk : m k = 0) :
    ∃ N₄ : ℝ≥0, ∀ a : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, IsCh4Coeff κ a →
      (∀ t j, j ≠ k → a t k j = 0) → ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
      ∀ u ut ux uxx, IsW12pSobolev p (neumannCyl k T) u ut ux uxx → ∀ N₂ : ℝ≥0∞,
      (∀ i, eLpNorm (obliqueVFun k m uxx i) p (volume.restrict (neumannCyl k T)) ≤
        N₂ * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k T))) →
      eLpNorm ut p (volume.restrict (neumannCyl k T)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
        obliqueAssemblyConst (d + 1) κ⁻¹.toNNReal m N₂ N₄ *
          eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
            (volume.restrict (neumannCyl k T)) := by
  obtain ⟨N₄, hN₄⟩ := oblique_step4 hκ hp hp' k m hmk
  refine ⟨N₄, fun a ha hak lam hlam T u ut ux uxx hu N₂ h2 => ?_⟩
  obtain ⟨h4t, h4u, h4x⟩ := hN₄ a ha hak lam hlam T u ut ux uxx hu
  have haM : AEStronglyMeasurable (fun z : ℝ × (Fin (d + 1) → ℝ) => (a z.1 k k : ℂ))
      (volume.restrict (neumannCyl k T)) :=
    (Complex.measurable_ofReal.comp_aemeasurable
      (((ha.1 k k).comp_fst (ν := (volume : Measure (Fin (d + 1) → ℝ)))).mono_measure
        Measure.restrict_le_self)).aestronglyMeasurable
  have haK : ∀ t, |a t k k| ≤ (κ⁻¹.toNNReal : ℝ) := fun t => by
    obtain ⟨h1, h2⟩ := coeff_kk_le ha k t
    rw [abs_of_nonneg (hκ.1.le.trans h1), Real.coe_toNNReal _ (inv_nonneg.2 hκ.1.le)]
    exact h2
  exact oblique_estimate_of_steps hp.le
    (isOpen_neumannCyl k T) hu hmk haM haK lam h2 h4t h4u h4x

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
