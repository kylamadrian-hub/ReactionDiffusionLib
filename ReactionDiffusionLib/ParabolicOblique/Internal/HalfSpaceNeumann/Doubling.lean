/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Reflection

/-!
# The half-space cylinder and `L_p` norms of reflection-symmetric functions

For `k : Fin d` and `T ∈ [−∞, ∞)`, the half-space cylinder is
`Q = ℝ^{d+1}_T ∩ {x^k > 0} = {(t, x) : t > T, x^k > 0}` (`neumannCyl k T`), and its mirror image
`σ_k Q = ℝ^{d+1}_T ∩ {x^k < 0}` (`neumannCylNeg k T`). Up to the null hyperplane `{x^k = 0}`,
`ℝ^{d+1}_T` is the disjoint union of the two. Hence, for `g` with `|g ∘ σ_k| = |g|` a.e. in
`ℝ^{d+1}_T` (`eLpNorm_halfSpace_eq`):
`‖g‖_{L_p(ℝ^{d+1}_T)} = 2^{1/p} ‖g‖_{L_p(Q)}`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The half-space cylinder `{(t, x) : t > T, x^k > 0}`. -/
def neumannCyl (k : Fin d) (T : WithBot ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  halfSpace d T ∩ {z | 0 < z.2 k}

/-- The mirror cylinder `{(t, x) : t > T, x^k < 0}`. -/
def neumannCylNeg (k : Fin d) (T : WithBot ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  halfSpace d T ∩ {z | z.2 k < 0}

theorem neumannCyl_subset (k : Fin d) (T : WithBot ℝ) : neumannCyl k T ⊆ halfSpace d T :=
  inter_subset_left

theorem neumannCylNeg_subset (k : Fin d) (T : WithBot ℝ) :
    neumannCylNeg k T ⊆ halfSpace d T :=
  inter_subset_left

theorem preimage_reflZ_halfSpace (k : Fin d) (T : WithBot ℝ) :
    reflZ k ⁻¹' halfSpace d T = halfSpace d T := by
  ext z; rfl

theorem preimage_reflZ_neumannCyl (k : Fin d) (T : WithBot ℝ) :
    reflZ k ⁻¹' neumannCyl k T = neumannCylNeg k T := by
  ext z
  simp [neumannCyl, neumannCylNeg, reflZ, halfSpace]

theorem preimage_reflZ_neumannCylNeg (k : Fin d) (T : WithBot ℝ) :
    reflZ k ⁻¹' neumannCylNeg k T = neumannCyl k T := by
  ext z
  simp [neumannCyl, neumannCylNeg, reflZ, halfSpace]

theorem measurableSet_halfSpace' (T : WithBot ℝ) : MeasurableSet (halfSpace d T) :=
  (isOpen_halfSpace d T).measurableSet

theorem isOpen_neumannCyl (k : Fin d) (T : WithBot ℝ) : IsOpen (neumannCyl k T) :=
  (isOpen_halfSpace d T).inter
    (isOpen_lt continuous_const ((continuous_apply k).comp continuous_snd))

theorem measurableSet_neumannCyl (k : Fin d) (T : WithBot ℝ) :
    MeasurableSet (neumannCyl k T) :=
  (isOpen_neumannCyl k T).measurableSet

theorem measurableSet_neumannCylNeg (k : Fin d) (T : WithBot ℝ) :
    MeasurableSet (neumannCylNeg k T) :=
  ((isOpen_halfSpace d T).inter
    (isOpen_lt ((continuous_apply k).comp continuous_snd) continuous_const)).measurableSet

/-- The hyperplane `{x^k = 0}` of `ℝ × ℝ^d` is Lebesgue-null. -/
theorem volume_coord_eq_zero (k : Fin d) :
    volume {z : ℝ × (Fin d → ℝ) | z.2 k = 0} = 0 := by
  have hx : volume {x : Fin d → ℝ | x k = 0} = 0 := by
    refine measure_mono_null (t := Set.pi univ fun i => if i = k then {0} else univ)
      (fun x hx i _ => ?_) ?_
    · by_cases hi : i = k
      · subst hi; simpa using hx
      · simp [hi]
    · rw [volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have he : {z : ℝ × (Fin d → ℝ) | z.2 k = 0} = univ ×ˢ {x : Fin d → ℝ | x k = 0} := by
    ext z; simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, hx, mul_zero]

theorem disjoint_neumannCyl (k : Fin d) (T : WithBot ℝ) :
    Disjoint (neumannCyl k T) (neumannCylNeg k T) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have h1' : 0 < z.2 k := h1.2
  have h2' : z.2 k < 0 := h2.2
  exact lt_asymm h1' h2'

/-- `vol|_{ℝ^{d+1}_T} = vol|_Q + vol|_{σ_k Q}`. -/
theorem restrict_halfSpace_eq (k : Fin d) (T : WithBot ℝ) :
    volume.restrict (halfSpace d T) =
      volume.restrict (neumannCyl k T) + volume.restrict (neumannCylNeg k T) := by
  rw [← Measure.restrict_union (disjoint_neumannCyl k T) (measurableSet_neumannCylNeg k T)]
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun z hz => ?_) (volume_coord_eq_zero k)
    obtain ⟨hzH, hzn⟩ := hz
    simp only [mem_union, neumannCyl, neumannCylNeg, mem_inter_iff, mem_ofPred_eq, not_or,
      not_and] at hzn
    exact le_antisymm (not_lt.1 (hzn.1 hzH)) (not_lt.1 (hzn.2 hzH))
  · rw [sdiff_eq_empty.2 (union_subset (neumannCyl_subset k T) (neumannCylNeg_subset k T)),
      measure_empty]

/-- Doubling of integrals of reflection-symmetric functions over `ℝ^{d+1}_T`. -/
theorem lintegral_halfSpace_eq_two_mul (k : Fin d) (T : WithBot ℝ)
    {F : ℝ × (Fin d → ℝ) → ℝ≥0∞}
    (hF : ∀ᵐ z ∂volume.restrict (halfSpace d T), F (reflZ k z) = F z) :
    ∫⁻ z in halfSpace d T, F z = 2 * ∫⁻ z in neumannCyl k T, F z := by
  rw [restrict_halfSpace_eq k T, lintegral_add_measure, two_mul]
  congr 1
  have h1 : ∫⁻ z in neumannCylNeg k T, F z = ∫⁻ z in neumannCylNeg k T, F (reflZ k z) :=
    lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (neumannCylNeg_subset k T)
      hF).mono fun z hz => hz.symm)
  rw [h1, ← preimage_reflZ_neumannCyl k T]
  exact (measurePreserving_reflZ k).setLIntegral_comp_preimage_emb
    (measurableEmbedding_reflZ k) F (neumannCyl k T)

/-- `‖g‖_{L_p(ℝ^{d+1}_T)} = 2^{1/p} ‖g‖_{L_p(Q)}` for `|g ∘ σ_k| = |g|` a.e. -/
theorem eLpNorm_halfSpace_eq (k : Fin d) (T : WithBot ℝ) {E : Type*} [NormedAddCommGroup E]
    {g : ℝ × (Fin d → ℝ) → E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (hg : AEStronglyMeasurable g (volume.restrict (halfSpace d T)))
    (hs : ∀ᵐ z ∂volume.restrict (halfSpace d T), ‖g (reflZ k z)‖ₑ = ‖g z‖ₑ) :
    eLpNorm g p (volume.restrict (halfSpace d T)) =
      2 ^ (1 / p.toReal) * eLpNorm g p (volume.restrict (neumannCyl k T)) := by
  have hgQ : AEStronglyMeasurable g (volume.restrict (neumannCyl k T)) :=
    hg.mono_measure (Measure.restrict_mono (neumannCyl_subset k T) le_rfl)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hgQ,
    lintegral_halfSpace_eq_two_mul k T (F := fun z => ‖g z‖ₑ ^ p.toReal)
      (hs.mono fun z hz => by simp only [hz]),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- Composition with `σ_k` preserves a.e. statements in `ℝ^{d+1}_T`. -/
theorem ae_comp_reflZ (k : Fin d) (T : WithBot ℝ) {P : ℝ × (Fin d → ℝ) → Prop}
    (h : ∀ᵐ z ∂volume.restrict (halfSpace d T), P z) :
    ∀ᵐ z ∂volume.restrict (halfSpace d T), P (reflZ k z) := by
  have hp := MeasurePreserving.restrict_preimage_emb (measurePreserving_reflZ k)
    (measurableEmbedding_reflZ k) (halfSpace d T)
  rw [preimage_reflZ_halfSpace] at hp
  exact hp.quasiMeasurePreserving.ae h

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann

end
