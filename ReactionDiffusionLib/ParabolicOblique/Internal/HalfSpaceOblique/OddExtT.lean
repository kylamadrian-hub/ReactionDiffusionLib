/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExt
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.BoundaryCutoffU
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.DistUniqT

/-!
# The odd extension of a weak solution on `ℝ^{n+1}_T`

Our own lemmas, the localised versions of `integral_oddExt_adjOp` and
`ae_eq_zero_of_weak_eq_strip`: the weak equation is assumed only for test functions supported in a
`σ_k`-invariant set `U` (`integral_oddExt_adjOp_U`); with `U = ℝ^{n+1}_T` and
`ae_eq_zero_of_weak_eq_T`, a weak solution in `Q ∩ {t > T}` vanishing on `{x^k = 0}` in the
averaged sense vanishes a.e. in `Q ∩ {t > T}` (`ae_eq_zero_of_weak_eq_strip_T`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

/-- **The odd extension solves the equation in the whole space.** -/
theorem integral_oddExt_adjOp_U {p : ℝ≥0∞} (hp : 1 ≤ p) (k : Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0) (lam : ℝ)
    (U : Set (ℝ × (Fin n → ℝ))) (hUσ : reflZ k ⁻¹' U = U)
    {z : ℝ × (Fin n → ℝ) → ℂ} (hz : MemLp z p (volume.restrict {x | 0 < x.2 k}))
    (h1 : ∀ ψ : ℝ × (Fin n → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ {x | 0 < x.2 k} →
      tsupport ψ ⊆ U → ∫ x in {x | 0 < x.2 k}, z x * (adjOp A lam ψ x : ℂ) = 0)
    (h2 : ∀ K : Set (ℝ × (Fin n → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖)
        (𝓝[>] 0) (𝓝 0))
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : IsTestR ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x, oddExt k z x * (adjOp A lam ψ x : ℂ) = 0 := by
  set Q : Set (ℝ × (Fin n → ℝ)) := {x | 0 < x.2 k}
  set Qn : Set (ℝ × (Fin n → ℝ)) := {x | x.2 k < 0}
  have hσc : ContDiff ℝ ∞ fun w => ψ (reflZ k w) := by
    have := hψ.1.comp (reflZL k).contDiff
    simpa [Function.comp_def, reflZL_apply] using this
  have hσ : IsTestR fun w => ψ (reflZ k w) := ⟨hσc, hψ.2.comp_homeomorph (reflZHomeo k)⟩
  set φ : ℝ × (Fin n → ℝ) → ℝ := fun w => ψ w - ψ (reflZ k w)
  have hφ : IsTestR φ := ⟨hψ.1.sub hσc, hψ.2.sub hσ.2⟩
  have hφ0 : ∀ x : ℝ × (Fin n → ℝ), x.2 k = 0 → φ x = 0 := fun x hx => by
    have : reflZ k x = x := by
      ext i
      · rfl
      · by_cases h : i = k
        · subst h; simp [reflZ, hx]
        · simp [reflZ, reflK_apply_of_ne h]
    simp [φ, this]
  have hφU : tsupport φ ⊆ U := by
    have hs : tsupport (fun w => ψ (reflZ k w)) ⊆ U := by
      have e : tsupport (fun w => ψ (reflZ k w)) = reflZ k ⁻¹' tsupport ψ :=
        tsupport_comp_eq_preimage ψ (reflZHomeo k)
      rw [e, ← hUσ]
      exact preimage_mono hψU
    refine (closure_mono (Function.support_sub _ _)).trans ?_
    rw [closure_union]
    exact union_subset hψU hs
  have hR := integral_adjOp_eq_zero_of_strip_U hp k A lam U hz h1 h2 hφ hφU hφ0
  have hadj : ∀ x, adjOp A lam φ x = adjOp A lam ψ x - adjOp A lam ψ (reflZ k x) := fun x => by
    rw [adjOp_sub lam hψ.1 hσc, adjOp_comp_reflZ hA lam hψ.1]
  -- decomposition of the measure
  have hvol : (volume : Measure (ℝ × (Fin n → ℝ))) =
      volume.restrict Q + volume.restrict Qn := by
    have h := restrict_halfSpace_eq k (⊥ : WithBot ℝ) (d := n)
    rwa [halfSpace_bot, Measure.restrict_univ, neumannCyl_bot, neumannCylNeg_bot] at h
  have hQm : MeasurableSet Q :=
    measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  have hQnm : MeasurableSet Qn :=
    measurableSet_lt ((measurable_pi_apply k).comp measurable_snd) measurable_const
  have hpre : reflZ k ⁻¹' Q = Qn := by
    have h := preimage_reflZ_neumannCyl k (⊥ : WithBot ℝ) (d := n)
    rwa [neumannCyl_bot, neumannCylNeg_bot] at h
  have hzn : MemLp (fun x => z (reflZ k x)) p (volume.restrict Qn) := by
    rw [← hpre]; exact (memLp_comp_reflZ_iff k Q).2 hz
  have hAd := IsTestR.adjOp hψ A lam
  have hAs := IsTestR.adjOp hσ A lam
  -- the two halves
  have eQ : ∫ x in Q, oddExt k z x * (adjOp A lam ψ x : ℂ) =
      ∫ x in Q, z x * (adjOp A lam ψ x : ℂ) :=
    setIntegral_congr_fun hQm fun x hx => by simp [oddExt, show 0 < x.2 k from hx]
  have eQn : ∫ x in Qn, oddExt k z x * (adjOp A lam ψ x : ℂ) =
      -∫ x in Q, z x * (adjOp A lam ψ (reflZ k x) : ℂ) := by
    rw [setIntegral_congr_fun hQnm (g := fun x => -(z (reflZ k x) *
      (adjOp A lam ψ (reflZ k (reflZ k x)) : ℂ))) fun x hx => by
        have : ¬ 0 < x.2 k := not_lt.2 (le_of_lt hx)
        simp [oddExt, this]]
    rw [integral_neg, ← hpre]
    congr 1
    exact (measurePreserving_reflZ k).setIntegral_preimage_emb (measurableEmbedding_reflZ k)
      (fun y => z y * (adjOp A lam ψ (reflZ k y) : ℂ)) Q
  have iQ : Integrable (fun x => oddExt k z x * (adjOp A lam ψ x : ℂ)) (volume.restrict Q) :=
    (integrable_mul_test hp hz hAd.continuous hAd.2).congr
      ((ae_restrict_mem hQm).mono fun x hx => by
        simp [oddExt, show 0 < x.2 k from hx])
  have iQn : Integrable (fun x => oddExt k z x * (adjOp A lam ψ x : ℂ))
      (volume.restrict Qn) :=
    ((integrable_mul_test hp hzn hAd.continuous hAd.2).neg).congr
      ((ae_restrict_mem hQnm).mono fun x hx => by
        have : ¬ 0 < x.2 k := not_lt.2 (le_of_lt hx)
        simp [oddExt, this])
  have iA := integrable_mul_test hp hz hAd.continuous hAd.2
  have iB := integrable_mul_test hp hz hAs.continuous hAs.2
  rw [hvol, integral_add_measure iQ iQn, eQ, eQn, ← sub_eq_add_neg]
  have e2 : ∫ x in Q, z x * (adjOp A lam ψ (reflZ k x) : ℂ) =
      ∫ x in Q, z x * (adjOp A lam (fun w => ψ (reflZ k w)) x : ℂ) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [adjOp_comp_reflZ hA lam hψ.1]
  rw [e2, ← integral_sub iA iB, ← hR]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hadj, adjOp_comp_reflZ hA lam hψ.1]
  push_cast; ring

/-- **Uniqueness for the Dirichlet-type weak problem on `ℝ^{n+1}_T`.** -/
theorem ae_eq_zero_of_weak_eq_strip_T {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ⊤) (k : Fin n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA4 : IsCh4Coeff κ fun _ : ℝ => A) (hA : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0)
    {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    {z : ℝ × (Fin n → ℝ) → ℂ} (hz : MemLp z p (volume.restrict {x | 0 < x.2 k}))
    (h1 : ∀ ψ : ℝ × (Fin n → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ {x | 0 < x.2 k} →
      tsupport ψ ⊆ halfSpace n (T : WithBot ℝ) →
      ∫ x in {x | 0 < x.2 k}, z x * (adjOp A lam ψ x : ℂ) = 0)
    (h2 : ∀ K : Set (ℝ × (Fin n → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖)
        (𝓝[>] 0) (𝓝 0)) :
    z =ᵐ[volume.restrict ({x | 0 < x.2 k} ∩ halfSpace n (T : WithBot ℝ))] 0 := by
  set Q : Set (ℝ × (Fin n → ℝ)) := {x | 0 < x.2 k}
  set Qn : Set (ℝ × (Fin n → ℝ)) := {x | x.2 k < 0}
  set H := halfSpace n (T : WithBot ℝ)
  have hvol : (volume : Measure (ℝ × (Fin n → ℝ))) =
      volume.restrict Q + volume.restrict Qn := by
    have h := restrict_halfSpace_eq k (⊥ : WithBot ℝ) (d := n)
    rwa [halfSpace_bot, Measure.restrict_univ, neumannCyl_bot, neumannCylNeg_bot] at h
  have hQm : MeasurableSet Q :=
    measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  have hQnm : MeasurableSet Qn :=
    measurableSet_lt ((measurable_pi_apply k).comp measurable_snd) measurable_const
  have hpre : reflZ k ⁻¹' Q = Qn := by
    have h := preimage_reflZ_neumannCyl k (⊥ : WithBot ℝ) (d := n)
    rwa [neumannCyl_bot, neumannCylNeg_bot] at h
  have hzn : MemLp (fun x => z (reflZ k x)) p (volume.restrict Qn) := by
    rw [← hpre]; exact (memLp_comp_reflZ_iff k Q).2 hz
  have hZQ : oddExt k z =ᵐ[volume.restrict Q] z :=
    (ae_restrict_mem hQm).mono fun x hx => by simp [oddExt, show 0 < x.2 k from hx]
  have hZ : MemLp (oddExt k z) p volume := by
    rw [hvol]
    refine (hz.ae_eq hZQ.symm).add_measure (hzn.neg.ae_eq ?_)
    exact (ae_restrict_mem hQnm).mono fun x hx => by
      have : ¬ 0 < x.2 k := not_lt.2 (le_of_lt hx)
      simp [oddExt, this]
  have hHσ : reflZ k ⁻¹' H = H := preimage_reflZ_halfSpace k _
  have h0 := ae_eq_zero_of_weak_eq_T hκ hp hp' hA4 hlam T (hZ.restrict H) fun φ hφ hφs hφH => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : adjOp A lam φ x = 0 := by
        by_contra h; exact hx (hφH (support_adjOp_subset A lam φ h))
      simp [this]]
    exact integral_oddExt_adjOp_U hp.le k hA lam H hHσ hz h1 h2 ⟨hφ, hφs⟩ hφH
  have hQH : volume.restrict (Q ∩ H) ≤ volume.restrict Q :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hQH' : volume.restrict (Q ∩ H) ≤ volume.restrict H :=
    Measure.restrict_mono inter_subset_right le_rfl
  filter_upwards [ae_mono hQH hZQ, ae_mono hQH' h0] with x e1 e2
  rw [← e1]
  exact e2

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
