/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.DistUniqMain
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half

/-!
# Uniqueness of `L_p` distributional solutions on `ℝ^{n+1}_T`

Our own lemma, the finite-`T` version of `ae_eq_zero_of_weak_eq`. Let `A` be a constant
Chapter 4 coefficient, `λ > 0`, `1 < p < ∞`, `T ∈ ℝ`, and `Z ∈ L_p(ℝ^{n+1}_T)` with
`∫_{ℝ^{n+1}_T} Z · (−∂_t φ + A^{ij} D_{ij} φ − λ φ) = 0` for every real test function `φ` with
support in `ℝ^{n+1}_T = {t > T}`. Then `Z = 0` a.e. in `ℝ^{n+1}_T` (`ae_eq_zero_of_weak_eq_T`).

Proof: the mollification `M = Z̃ ⋆ ρ` (`Z̃` the extension of `Z` by zero, `ρ` supported in the
ball of radius `r`) solves the homogeneous equation classically in `{t > T + r}` (the test
functions `ρ(x − ·)` are supported in `{t > T}` there), so `M = 0` a.e. in `{t > T + r}` by the
estimate of Krylov, Theorem 4.3.8 (i) on `ℝ^{n+1}_{T + r}`; letting `r → 0`, `Z = 0` a.e. in
`{t > T + ε}` for every `ε > 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

attribute [local instance] volume_isAddHaarMeasure_prod

theorem mem_halfSpace_coe {T : ℝ} {z : ℝ × (Fin n → ℝ)} :
    z ∈ halfSpace n (T : WithBot ℝ) ↔ T < z.1 := by
  simp [halfSpace]

theorem measurableSet_halfSpace_coe (T : ℝ) : MeasurableSet (halfSpace n (T : WithBot ℝ)) := by
  have : halfSpace n (T : WithBot ℝ) = {z : ℝ × (Fin n → ℝ) | T < z.1} := by
    ext z; exact mem_halfSpace_coe
  rw [this]
  exact measurableSet_lt measurable_const measurable_fst

/-- **Uniqueness of `L_p` distributional solutions on `ℝ^{n+1}_T`** (constant coefficients). -/
theorem ae_eq_zero_of_weak_eq_T {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ⊤) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCh4Coeff κ fun _ : ℝ => A)
    {lam : ℝ} (hlam : 0 < lam) (T : ℝ) {Z : ℝ × (Fin n → ℝ) → ℂ}
    (hZ : MemLp Z p (volume.restrict (halfSpace n (T : WithBot ℝ))))
    (hw : ∀ φ : ℝ × (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ halfSpace n (T : WithBot ℝ) →
      ∫ z in halfSpace n (T : WithBot ℝ), Z z * (adjOp A lam φ z : ℂ) = 0) :
    Z =ᵐ[volume.restrict (halfSpace n (T : WithBot ℝ))] 0 := by
  have hpt : p ≠ ⊤ := hp'.ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set H := halfSpace n (T : WithBot ℝ)
  have hHm : MeasurableSet H := measurableSet_halfSpace_coe T
  set Zt := H.indicator Z
  have hZt : MemLp Zt p volume := by
    rw [memLp_indicator_iff_restrict hHm.nullMeasurableSet]; exact hZ
  have hZl : LocallyIntegrable Zt volume := hZt.locallyIntegrable hp.le
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 n hκ hp hp').1
  -- mollifications vanish above `T + r`
  have hzero : ∀ {k : ℝ × (Fin n → ℝ) → ℝ} {r : ℝ}, IsTestR k →
      tsupport k ⊆ Metric.closedBall 0 r → 0 ≤ r →
      kconv k Zt =ᵐ[volume.restrict (halfSpace n ((T + r : ℝ) : WithBot ℝ))] 0 := by
    intro k r hk hkr hr
    have hW := IsW12pSobolev.mono (isW12pSobolev_kconv hp hpt hZt hk)
      (fun z _ => by simp [halfSpace] : halfSpace n ((T + r : ℝ) : WithBot ℝ) ⊆ halfSpace n ⊥)
    have h := (hN _ hA lam hlam ((T + r : ℝ) : WithBot ℝ)).2 _ _ _ _ hW
    have hres : ∀ x ∈ halfSpace n ((T + r : ℝ) : WithBot ℝ),
        modelOp (fun _ : ℝ => A) (dXXcF (kconv k Zt)) x + dTcF (kconv k Zt) x -
          (lam : ℂ) * kconv k Zt x = 0 := by
      intro x hx
      have hx' : T + r < x.1 := mem_halfSpace_coe.1 hx
      have e := resid_kconv hZl hk A lam x
      have hsupp : tsupport (fun s => k (x - s)) ⊆ H := by
        intro y hy
        have hy' : x - y ∈ tsupport k := by
          have h1 : tsupport (fun s => k (x - s)) = (fun s => x - s) ⁻¹' tsupport k := by
            have := tsupport_comp_eq_preimage k (Homeomorph.subLeft x)
            exact this
          rw [h1] at hy
          exact hy
        have hb := hkr hy'
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        have h1 : |(x - y).1| ≤ ‖x - y‖ := by
          have := norm_fst_le (x - y)
          rwa [Real.norm_eq_abs] at this
        have h2 : (x - y).1 = x.1 - y.1 := rfl
        rw [h2] at h1
        exact mem_halfSpace_coe.2 (by linarith [(abs_le.1 (h1.trans hb)).2])
      have hint : ∫ t, Zt t * (adjOp A lam (fun s => k (x - s)) t : ℂ) = 0 := by
        rw [show (fun t => Zt t * (adjOp A lam (fun s => k (x - s)) t : ℂ)) =
            H.indicator (fun t => Z t * (adjOp A lam (fun s => k (x - s)) t : ℂ)) from by
          funext t; by_cases ht : t ∈ H <;> simp [Zt, ht]]
        rw [integral_indicator hHm]
        exact hw _ (isTestR_reflect hk x).1 (isTestR_reflect hk x).2 hsupp
      rw [hint] at e
      simp only [modelOp]
      rw [← e]
      ring
    have hres0 : eLpNorm (fun z => modelOp (fun _ : ℝ => A) (dXXcF (kconv k Zt)) z +
        dTcF (kconv k Zt) z - (lam : ℂ) * kconv k Zt z) p
        (volume.restrict (halfSpace n ((T + r : ℝ) : WithBot ℝ))) = 0 := by
      rw [eLpNorm_eq_zero_iff hp0]
      filter_upwards [ae_restrict_mem (measurableSet_halfSpace_coe (T + r))] with z hz
      exact hres z hz
    rw [hres0, mul_zero, nonpos_iff_eq_zero, add_eq_zero, mul_eq_zero] at h
    have h3 := h.2.resolve_left (by simpa using hlam)
    rwa [eLpNorm_eq_zero_iff hp0] at h3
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
  -- `Zt = 0` a.e. above `T + 2/(m+2)` for every `m`
  have hm : ∀ m : ℕ, Zt =ᵐ[volume.restrict (halfSpace n ((T + 2 / ((m : ℝ) + 2) : ℝ) :
      WithBot ℝ))] 0 := by
    intro m
    have hall : ∀ᵐ x ∂volume.restrict (halfSpace n ((T + 2 / ((m : ℝ) + 2) : ℝ) : WithBot ℝ)),
        ∀ i, m ≤ i → kconv ((φb i).normed volume) Zt x = 0 := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : m ≤ i
      · have hr : (φb i).rOut ≤ 2 / ((m : ℝ) + 2) := by
          simp only [φb]
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact_mod_cast (by omega : m + 2 ≤ i + 2)
        have hsub : halfSpace n ((T + 2 / ((m : ℝ) + 2) : ℝ) : WithBot ℝ) ⊆
            halfSpace n ((T + (φb i).rOut : ℝ) : WithBot ℝ) := fun z hz => by
          rw [mem_halfSpace_coe] at hz ⊢; linarith
        have h := hzero (k := (φb i).normed volume) (r := (φb i).rOut)
          ⟨(φb i).contDiff_normed, (φb i).hasCompactSupport_normed⟩
          (by rw [(φb i).tsupport_normed_eq]) (φb i).rOut_pos.le
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h] with x hx _
        exact hx
      · exact Eventually.of_forall fun x h => absurd h hi
    filter_upwards [ae_restrict_of_ae hconv, hall] with x hx1 hx2
    have he : ∀ᶠ i in atTop, convolution ((φb i).normed volume) Zt
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x = 0 := by
      refine Filter.eventually_atTop.2 ⟨m, fun i hi => ?_⟩
      rw [← convolution_flip]
      exact hx2 i hi
    exact (tendsto_nhds_unique (tendsto_const_nhds.congr' (he.mono fun i hi => hi.symm)) hx1).symm
  -- union over `m`
  have hU : H ⊆ ⋃ m : ℕ, halfSpace n ((T + 2 / ((m : ℝ) + 2) : ℝ) : WithBot ℝ) := by
    intro z hz
    have hz' : 0 < z.1 - T := by have := mem_halfSpace_coe.1 hz; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / (z.1 - T))
    refine mem_iUnion.2 ⟨m, mem_halfSpace_coe.2 ?_⟩
    have : 2 / ((m : ℝ) + 2) < z.1 - T := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hz'] at hm
      nlinarith
    linarith
  have hZt0 : Zt =ᵐ[volume.restrict H] 0 :=
    ae_restrict_of_ae_restrict_of_subset hU ((ae_restrict_iUnion_iff _ _).2 hm)
  filter_upwards [hZt0, ae_restrict_mem hHm] with z h1 h2
  simpa [Zt, indicator_of_mem h2] using h1

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
