/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.DistUniq

/-!
# Uniqueness of `L_p` distributional solutions: the main statement

See `DistUniq` for the method. `ae_eq_zero_of_weak_eq`: for a constant Chapter 4 coefficient `A`,
`λ > 0`, `1 < p < ∞` and `Z ∈ L_p(ℝ × ℝ^n)` with `∫ Z · (−∂_t φ + A^{ij} D_{ij} φ − λ φ) = 0`
for all real `φ ∈ C_0^∞`, `Z = 0` a.e.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

attribute [local instance] volume_isAddHaarMeasure_prod

theorem halfSpace_bot : halfSpace n ⊥ = univ := by
  ext z; simp [halfSpace]

/-- The mollified function is in `W^{1,2}_p(ℝ^{n+1})`, with itself as defining sequence. -/
theorem isW12pSobolev_kconv {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    {Z : ℝ × (Fin n → ℝ) → ℂ} (hZ : MemLp Z p volume) {k : ℝ × (Fin n → ℝ) → ℝ}
    (hk : IsTestR k) :
    IsW12pSobolev p (halfSpace n ⊥) (kconv k Z) (dTcF (kconv k Z)) (dXcF (kconv k Z))
      (dXXcF (kconv k Z)) := by
  have hZl : LocallyIntegrable Z volume := hZ.locallyIntegrable hp.le
  have hs : ContDiff ℝ ∞ (kconv k Z) := contDiff_kconv hZl hk.1 hk.2
  have hd : Differentiable ℝ (kconv k Z) := hs.differentiable (by simp)
  have hdx : ∀ i, Differentiable ℝ (dXcF (kconv k Z) i) := fun i => by
    rw [dXcF_kconv hZl hk i]
    exact (contDiff_kconv hZl (hk.dX i).1 (hk.dX i).2).differentiable (by simp)
  have hmem : ∀ {g : ℝ × (Fin n → ℝ) → ℝ}, IsTestR g →
      MemLp (kconv g Z) p (volume.restrict (halfSpace n ⊥)) := fun hg =>
    (memLp_kconv hp hpt hZ hg.1 hg.2).restrict _
  have hbdd : ∀ {g : ℝ × (Fin n → ℝ) → ℝ}, IsTestR g →
      IsBddContExtendsToClosure (halfSpace n ⊥) (kconv g Z) := fun hg =>
    isBddContExtendsToClosure_of_continuous (contDiff_kconv hZl hg.1 hg.2).continuous
      (kconv_bdd hp hpt hZ hg.continuous hg.2)
  have hw : IsC12BarWitness (halfSpace n ⊥) (kconv k Z) (dTcF (kconv k Z)) (dXcF (kconv k Z))
      (dXXcF (kconv k Z)) := by
    refine ⟨fun z _ => hasDerivAt_timeLine_c hd z, fun i z _ => hasDerivAt_spaceLine_c hd z i,
      fun i j z _ => hasDerivAt_spaceLine_c (hdx i) z j, hbdd hk, ?_, fun i => ?_,
      fun i j => ?_⟩
    · rw [dTcF_kconv hZl hk]; exact hbdd hk.dT
    · rw [dXcF_kconv hZl hk]; exact hbdd (hk.dX i)
    · rw [dXXcF_kconv hZl hk]; exact hbdd (hk.dXX i j)
  have hm1 := hmem hk
  have hm2 : MemLp (dTcF (kconv k Z)) p (volume.restrict (halfSpace n ⊥)) := by
    rw [dTcF_kconv hZl hk]; exact hmem hk.dT
  have hm3 : ∀ i, MemLp (dXcF (kconv k Z) i) p (volume.restrict (halfSpace n ⊥)) := fun i => by
    rw [dXcF_kconv hZl hk]; exact hmem (hk.dX i)
  have hm4 : ∀ i j, MemLp (dXXcF (kconv k Z) i j) p (volume.restrict (halfSpace n ⊥)) :=
    fun i j => by rw [dXXcF_kconv hZl hk]; exact hmem (hk.dXX i j)
  exact ⟨hm1, hm2, hm3, hm4, fun _ => kconv k Z, fun _ => dTcF (kconv k Z),
    fun _ => dXcF (kconv k Z), fun _ => dXXcF (kconv k Z), fun _ => hw,
    fun _ => ⟨hm1, hm2, hm3, hm4⟩, by simp, by simp, fun i => by simp, fun i j => by simp⟩

/-- **Uniqueness of `L_p` distributional solutions** (constant coefficients, whole space). -/
theorem ae_eq_zero_of_weak_eq {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ⊤) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCh4Coeff κ fun _ : ℝ => A)
    {lam : ℝ} (hlam : 0 < lam) {Z : ℝ × (Fin n → ℝ) → ℂ} (hZ : MemLp Z p volume)
    (hw : ∀ φ : ℝ × (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, Z z * (adjOp A lam φ z : ℂ) = 0) :
    Z =ᵐ[volume] 0 := by
  have hpt : p ≠ ⊤ := hp'.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hZl : LocallyIntegrable Z volume := hZ.locallyIntegrable hp.le
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 n hκ hp hp').1
  have est := (hN _ hA lam hlam ⊥).2
  -- every mollification vanishes a.e.
  have hzero : ∀ {k : ℝ × (Fin n → ℝ) → ℝ}, IsTestR k → kconv k Z =ᵐ[volume] 0 := by
    intro k hk
    have hW := isW12pSobolev_kconv hp hpt hZ hk
    have h := est _ _ _ _ hW
    have hres : (fun z => modelOp (fun _ : ℝ => A) (dXXcF (kconv k Z)) z +
        dTcF (kconv k Z) z - (lam : ℂ) * kconv k Z z) = 0 := by
      funext x
      have e := resid_kconv hZl hk A lam x
      rw [hw _ (isTestR_reflect hk x).1 (isTestR_reflect hk x).2] at e
      simp only [modelOp, Pi.zero_apply]
      rw [← e]
      ring
    rw [hres, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero, add_eq_zero, mul_eq_zero] at h
    have h3 := h.2.resolve_left (by simpa using hlam)
    rw [eLpNorm_eq_zero_iff hp0, halfSpace_bot, Measure.restrict_univ] at h3
    exact h3
  -- the mollifier family
  let φb : ℕ → ContDiffBump (0 : ℝ × (Fin n → ℝ)) := fun i =>
    ⟨1 / ((i : ℝ) + 2), 2 / ((i : ℝ) + 2), by positivity, by
      apply div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
  have hrOut : Tendsto (fun i => (φb i).rOut) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa [φb] using h
  have hK : ∀ᶠ i in atTop, (φb i).rOut ≤ 2 * (φb i).rIn :=
    Eventually.of_forall fun i => by simp only [φb]; rw [mul_one_div]
  have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrOut hK hZl
  have hall : ∀ᵐ x ∂volume, ∀ i, kconv ((φb i).normed volume) Z x = 0 :=
    ae_all_iff.2 fun i => hzero ⟨(φb i).contDiff_normed, (φb i).hasCompactSupport_normed⟩
  filter_upwards [hconv, hall] with x hx1 hx2
  have he : ∀ i, convolution ((φb i).normed volume) Z (ContinuousLinearMap.lsmul ℝ ℝ)
      volume x = 0 := fun i => by
    rw [← convolution_flip]
    exact hx2 i
  simp only [he] at hx1
  exact (tendsto_nhds_unique tendsto_const_nhds hx1).symm

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
