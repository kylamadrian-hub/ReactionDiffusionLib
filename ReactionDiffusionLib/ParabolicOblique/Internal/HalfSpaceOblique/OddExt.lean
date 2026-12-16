/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.BoundaryCutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.DistUniqMain
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling

/-!
# The odd extension of a weak solution vanishing on the boundary

Our own lemmas (Step 2 (b) of the oblique model). Let `A` be a constant matrix with
`A^{kj} = A^{jk} = 0` for `j ≠ k`, so that `L* = −∂_t + A^{ij} D_{ij} − λ` commutes with the
reflection `σ_k` (`adjOp_comp_reflZ`). If `z ∈ L_p(Q)`, `Q = {x^k > 0}`, solves `L z = 0` weakly
in `Q` and vanishes on `{x^k = 0}` in the averaged sense of `integral_adjOp_eq_zero_of_strip`,
then its odd extension `Z = oddExt k z` solves `L Z = 0` weakly in all of `ℝ × ℝ^n`
(`integral_oddExt_adjOp`); if moreover `A` is a Chapter 4 coefficient, `λ > 0` and `1 < p < ∞`,
then `z = 0` a.e. in `Q` (`ae_eq_zero_of_weak_eq_strip`, by `ae_eq_zero_of_weak_eq`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

/-- The odd extension of `z` across `{x^k = 0}`. -/
noncomputable def oddExt (k : Fin n) (z : ℝ × (Fin n → ℝ) → ℂ) (x : ℝ × (Fin n → ℝ)) : ℂ :=
  if 0 < x.2 k then z x else -z (reflZ k x)

/-- The reflection `σ_k` as a continuous linear map. -/
noncomputable def reflZL (k : Fin n) : ℝ × (Fin n → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.pi fun i =>
    if i = k then -ContinuousLinearMap.proj i else ContinuousLinearMap.proj i)

theorem reflZL_apply (k : Fin n) (z : ℝ × (Fin n → ℝ)) : reflZL k z = reflZ k z := by
  ext i
  · rfl
  · by_cases h : i = k
    · subst h; simp [reflZL, reflZ]
    · simp [reflZL, reflZ, reflK_apply_of_ne h, h]

/-- The real sign `s_i`. -/
def sgnR (k i : Fin n) : ℝ := if i = k then -1 else 1

theorem reflZ_dirT (k : Fin n) : reflZ k (dirT : ℝ × (Fin n → ℝ)) = dirT := by
  ext i
  · rfl
  · simp [reflZ, reflK, dirT]

theorem reflZ_dirX (k i : Fin n) : reflZ k (dirX i) = sgnR k i • dirX i := by
  ext j
  · simp [reflZ, dirX]
  · by_cases hj : j = k
    · subst hj
      by_cases hi : i = j
      · subst hi; simp [reflZ, dirX, sgnR]
      · simp [reflZ, dirX, sgnR, Ne.symm hi, hi]
    · by_cases hi : i = k
      · subst hi; simp [reflZ, dirX, sgnR, reflK_apply_of_ne hj, hj]
      · simp [reflZ, dirX, sgnR, reflK_apply_of_ne hj, hi]

theorem fderiv_comp_reflZ {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : Differentiable ℝ ψ) (k : Fin n)
    (z v : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (fun w => ψ (reflZ k w)) z v = fderiv ℝ ψ (reflZ k z) (reflZ k v) := by
  have h : HasFDerivAt (fun w => ψ (reflZL k w)) ((fderiv ℝ ψ (reflZL k z)).comp (reflZL k)) z :=
    (hψ (reflZL k z)).hasFDerivAt.comp z (reflZL k).hasFDerivAt
  simp only [reflZL_apply] at h
  rw [h.fderiv]
  simp [reflZL_apply]

theorem dT_comp_reflZ {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : Differentiable ℝ ψ) (k : Fin n)
    (z : ℝ × (Fin n → ℝ)) : dT (fun w => ψ (reflZ k w)) z = dT ψ (reflZ k z) := by
  simp only [dT, fderiv_comp_reflZ hψ k, reflZ_dirT]

theorem dX_comp_reflZ {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : Differentiable ℝ ψ) (k i : Fin n) :
    dX (fun w => ψ (reflZ k w)) i = fun w => sgnR k i * dX ψ i (reflZ k w) := by
  funext w
  simp only [dX, fderiv_comp_reflZ hψ k, reflZ_dirX, map_smul, smul_eq_mul]

theorem dXX_comp_reflZ {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k i j : Fin n)
    (z : ℝ × (Fin n → ℝ)) :
    dXX (fun w => ψ (reflZ k w)) i j z = sgnR k i * sgnR k j * dXX ψ i j (reflZ k z) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hdx := differentiable_dX hψ i
  have hdx' : Differentiable ℝ fun w => dX ψ i (reflZ k w) := by
    have := hdx.comp (reflZL k).differentiable
    simpa [Function.comp_def, reflZL_apply] using this
  simp only [dXX, dX_comp_reflZ hd k i]
  rw [fderiv_const_mul (hdx' z)]
  simp only [smul_apply, smul_eq_mul]
  have e := fderiv_comp_reflZ hdx k z (dirX j)
  rw [e, reflZ_dirX, map_smul, smul_eq_mul]
  ring

/-- `L*` commutes with `σ_k` for block-diagonal `A`. -/
theorem adjOp_comp_reflZ {A : Matrix (Fin n) (Fin n) ℝ} {k : Fin n}
    (hA : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0) (lam : ℝ) {ψ : ℝ × (Fin n → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (z : ℝ × (Fin n → ℝ)) :
    adjOp A lam (fun w => ψ (reflZ k w)) z = adjOp A lam ψ (reflZ k z) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  simp only [adjOp, dT_comp_reflZ hd k, dXX_comp_reflZ hψ k]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i = k
  · by_cases hj : j = k
    · subst hi hj; simp [sgnR]
    · subst hi; simp [(hA j hj).1]
  · by_cases hj : j = k
    · subst hj; simp [(hA i hi).2]
    · simp [sgnR, hi, hj]

theorem adjOp_sub {A : Matrix (Fin n) (Fin n) ℝ} (lam : ℝ) {f g : ℝ × (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℝ × (Fin n → ℝ)) :
    adjOp A lam (fun w => f w - g w) z = adjOp A lam f z - adjOp A lam g z := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hX : ∀ i, dX (fun w => f w - g w) i = fun w => dX f i w - dX g i w := fun i => by
    funext w
    simp only [dX]
    rw [fderiv_fun_sub (hf1 w) (hg1 w)]
    rfl
  have hT : dT (fun w => f w - g w) z = dT f z - dT g z := by
    simp only [dT]
    rw [fderiv_fun_sub (hf1 z) (hg1 z)]
    rfl
  have hXX : ∀ i j, dXX (fun w => f w - g w) i j z = dXX f i j z - dXX g i j z := fun i j => by
    simp only [dXX, hX i]
    rw [fderiv_fun_sub (differentiable_dX hf i z) (differentiable_dX hg i z)]
    rfl
  simp only [adjOp, hT, hXX, mul_sub, Finset.sum_sub_distrib]
  ring

theorem neumannCyl_bot (k : Fin n) : neumannCyl k ⊥ = {x : ℝ × (Fin n → ℝ) | 0 < x.2 k} := by
  ext x; simp [neumannCyl, halfSpace]

theorem neumannCylNeg_bot (k : Fin n) :
    neumannCylNeg k ⊥ = {x : ℝ × (Fin n → ℝ) | x.2 k < 0} := by
  ext x; simp [neumannCylNeg, halfSpace]

/-- **The odd extension solves the equation in the whole space.** -/
theorem integral_oddExt_adjOp {p : ℝ≥0∞} (hp : 1 ≤ p) (k : Fin n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0) (lam : ℝ)
    {z : ℝ × (Fin n → ℝ) → ℂ} (hz : MemLp z p (volume.restrict {x | 0 < x.2 k}))
    (h1 : ∀ ψ : ℝ × (Fin n → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ {x | 0 < x.2 k} →
      ∫ x in {x | 0 < x.2 k}, z x * (adjOp A lam ψ x : ℂ) = 0)
    (h2 : ∀ K : Set (ℝ × (Fin n → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖)
        (𝓝[>] 0) (𝓝 0))
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : IsTestR ψ) :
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
  have hR := integral_adjOp_eq_zero_of_strip hp k A lam hz h1 h2 hφ hφ0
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

/-- **Uniqueness for the Dirichlet-type weak problem in the half-space**: a weak solution
`z ∈ L_p(Q)` of `z_t + A^{ij} D_{ij} z − λ z = 0` in `Q = {x^k > 0}` (block-diagonal Chapter 4
coefficient `A`, `λ > 0`, `1 < p < ∞`) that vanishes on `{x^k = 0}` in the averaged sense
vanishes a.e. in `Q`. -/
theorem ae_eq_zero_of_weak_eq_strip {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ⊤) (k : Fin n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA4 : IsCh4Coeff κ fun _ : ℝ => A) (hA : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0)
    {lam : ℝ} (hlam : 0 < lam)
    {z : ℝ × (Fin n → ℝ) → ℂ} (hz : MemLp z p (volume.restrict {x | 0 < x.2 k}))
    (h1 : ∀ ψ : ℝ × (Fin n → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ {x | 0 < x.2 k} →
      ∫ x in {x | 0 < x.2 k}, z x * (adjOp A lam ψ x : ℂ) = 0)
    (h2 : ∀ K : Set (ℝ × (Fin n → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖)
        (𝓝[>] 0) (𝓝 0)) :
    z =ᵐ[volume.restrict {x | 0 < x.2 k}] 0 := by
  set Q : Set (ℝ × (Fin n → ℝ)) := {x | 0 < x.2 k}
  set Qn : Set (ℝ × (Fin n → ℝ)) := {x | x.2 k < 0}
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
  have h0 := ae_eq_zero_of_weak_eq hκ hp hp' hA4 hlam hZ fun φ hφ hφs =>
    integral_oddExt_adjOp hp.le k hA lam hz h1 h2 ⟨hφ, hφs⟩
  exact hZQ.symm.trans (ae_restrict_of_ae h0)

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
