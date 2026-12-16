/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Neumann

/-!
# The odd solution: Krylov's solution for the odd extension of the data

Our own lemma (Step 2 of the oblique model, the function `U_o`). For a Chapter 4 coefficient
`a` with `a^{kj} = 0` (`j ≠ k`), `λ > 0` and `f ∈ L_p(Q)`, `Q = {t > T, x^k > 0}`, Krylov's
solution `U ∈ W^{1,2}_p(ℝ^{d+1}_T)` of `U_t + a^{ij} D_{ij} U − λU = F` with the odd extension
`F = 1_Q f − 1_{σ_k Q} f ∘ σ_k` is odd in `x^k`, solves the equation with right-hand side `f` in
`Q`, and `‖D²U‖_{L_p(ℝ^{d+1}_T)} ≤ 2N ‖f‖_{L_p(Q)}` (`exists_odd_solution`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

theorem modelOp_neg (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp a (-v) z = -modelOp a v z := by
  simp [modelOp, Finset.sum_neg_distrib]

/-- **The odd solution.** -/
theorem exists_odd_solution {p : ℝ≥0∞} (hp : 1 < p) {κ : ℝ} (k : Fin d)
    {N : ℝ≥0} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hak : ∀ t j, j ≠ k → a t k j = 0) {lam : ℝ} {T : WithBot ℝ}
    (hex : ∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (halfSpace d T)) →
          ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
              modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
                modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) →
              u' =ᵐ[volume.restrict (halfSpace d T)] u)
    (hest : ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
          eLpNorm ut p (volume.restrict (halfSpace d T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
              (volume.restrict (halfSpace d T)))
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict (neumannCyl k T))) :
    ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
      (fun z => u (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] -u ∧
      (∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
        modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
      eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) ≤
        2 * N * eLpNorm f p (volume.restrict (neumannCyl k T)) := by
  classical
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ, F =
      (neumannCyl k T).indicator f - (neumannCylNeg k T).indicator (fun z => f (reflZ k z)) :=
    ⟨_, rfl⟩
  have h1 : ∀ z, reflZ k z ∈ neumannCyl k T ↔ z ∈ neumannCylNeg k T := fun z => by
    rw [← mem_preimage, preimage_reflZ_neumannCyl]
  have h2 : ∀ z, reflZ k z ∈ neumannCylNeg k T ↔ z ∈ neumannCyl k T := fun z => by
    rw [← mem_preimage, preimage_reflZ_neumannCylNeg]
  have hFσ : ∀ z, F (reflZ k z) = -F z := by
    intro z
    rw [hFdef, Pi.sub_apply, Pi.sub_apply, indicator_apply, indicator_apply, indicator_apply,
      indicator_apply]
    simp only [h1, h2, reflZ_reflZ]
    split_ifs <;> ring
  have hFQ : ∀ z ∈ neumannCyl k T, F z = f z := fun z hz => by
    have hn : z ∉ neumannCylNeg k T := fun h =>
      Set.disjoint_left.1 (disjoint_neumannCyl k T) hz h
    simp [hFdef, indicator_of_mem hz, indicator_of_notMem hn]
  have hf1 : MemLp ((neumannCyl k T).indicator f) p (volume.restrict (halfSpace d T)) := by
    rw [memLp_indicator_iff_restrict (measurableSet_neumannCyl k T).nullMeasurableSet,
      Measure.restrict_restrict (measurableSet_neumannCyl k T),
      inter_eq_left.2 (neumannCyl_subset k T)]
    exact hf
  have hf2 : MemLp ((neumannCylNeg k T).indicator (fun z => f (reflZ k z))) p
      (volume.restrict (halfSpace d T)) := by
    rw [memLp_indicator_iff_restrict (measurableSet_neumannCylNeg k T).nullMeasurableSet,
      Measure.restrict_restrict (measurableSet_neumannCylNeg k T),
      inter_eq_left.2 (neumannCylNeg_subset k T), ← preimage_reflZ_neumannCyl k T]
    exact (memLp_comp_reflZ_iff k _).2 hf
  have hF : MemLp F p (volume.restrict (halfSpace d T)) := by
    rw [hFdef]; exact hf1.sub hf2
  obtain ⟨u, ut, ux, uxx, hu, hR, huniq⟩ := hex F hF
  have hσ := (IsW12pSobolev.comp_reflZ hu k).neg
  rw [preimage_reflZ_halfSpace] at hσ
  have ho : -(fun z => u (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] u := by
    refine huniq _ _ _ _ hσ ?_
    filter_upwards [ae_comp_reflZ k T hR] with z hz
    simp only [Pi.neg_apply, modelOp_neg]
    rw [modelOp_reflect ha hak, show F z = -F (reflZ k z) by rw [hFσ, neg_neg], ← hz]
    ring
  refine ⟨u, ut, ux, uxx, hu, ?_, ?_, ?_⟩
  · filter_upwards [ho] with z hz
    simp only [Pi.neg_apply] at hz ⊢
    rw [← hz, neg_neg]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k T) hR,
      ae_restrict_mem (measurableSet_neumannCyl k T)] with z hz hzQ
    rw [hz, hFQ z hzQ]
  · have hE := hest u ut ux uxx hu
    rw [eLpNorm_congr_ae hR] at hE
    have hFle : eLpNorm F p (volume.restrict (halfSpace d T)) ≤
        2 * eLpNorm f p (volume.restrict (neumannCyl k T)) := by
      rw [hFdef]
      refine (eLpNorm_sub_le hp.le).trans ?_
      have e1 : eLpNorm ((neumannCyl k T).indicator f) p (volume.restrict (halfSpace d T)) =
          eLpNorm f p (volume.restrict (neumannCyl k T)) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_neumannCyl k T).nullMeasurableSet,
          Measure.restrict_restrict (measurableSet_neumannCyl k T),
          inter_eq_left.2 (neumannCyl_subset k T)]
      have e2 : eLpNorm ((neumannCylNeg k T).indicator (fun z => f (reflZ k z))) p
          (volume.restrict (halfSpace d T)) =
          eLpNorm f p (volume.restrict (neumannCyl k T)) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict
          (measurableSet_neumannCylNeg k T).nullMeasurableSet,
          Measure.restrict_restrict (measurableSet_neumannCylNeg k T),
          inter_eq_left.2 (neumannCylNeg_subset k T), ← preimage_reflZ_neumannCyl k T,
          eLpNorm_comp_reflZ]
      rw [e1, e2, two_mul]
    calc eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T))
        ≤ (N : ℝ≥0∞) * eLpNorm F p (volume.restrict (halfSpace d T)) :=
          (le_add_right (le_add_left le_rfl)).trans hE
      _ ≤ (N : ℝ≥0∞) * (2 * eLpNorm f p (volume.restrict (neumannCyl k T))) := by gcongr
      _ = 2 * N * eLpNorm f p (volume.restrict (neumannCyl k T)) := by ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
