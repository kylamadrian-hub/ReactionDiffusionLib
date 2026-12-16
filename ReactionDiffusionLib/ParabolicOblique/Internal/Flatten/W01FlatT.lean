/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.LiftFlat
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl

/-!
# Flattening of `W̊` and of the class `G` on finite-time cylinders

Flattening layer of the bounded-domain assembly. `IsW01pZero.comp_flat` and
`IsLiftClassG.comp_flat` transport the zero-trace class `W̊` and the lift class `G` through a
flattening chart `Ψ` for time-invariant domains (`(t, Ψ y) ∈ Q ↔ y_k > 0` for every `t`). Here
the target is an arbitrary set `N` with `(t, Ψ y) ∈ Q ↔ (t, y) ∈ N` over the chart ball
(`IsW01pZero.comp_flatN`, `IsLiftClassG.comp_flatN`; same proof: change of variables, then a
spatial cut-off equal to `1` on `B_{r/3}(y₀)` and the change of domain over its support). Since
the time constraint `t > T` is the same on both sides, a spatial flattening of `Ω` flattens
`parabolicCyl Ω T` onto `neumannCyl k T` for every `T : WithBot ℝ`
(`flat_parabolicCyl_neumannCyl`), which gives the finite-time versions
`IsW01pZero.comp_flat_parabolicCyl` and `IsLiftClassG.comp_flat_parabolicCyl`. No time
translation is needed, since neither class involves a time derivative of the function
transported along the time boundary.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Section 2.2.
- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary flattening).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Flattening of `W̊` onto a general target.** If `h ∈ W̊(Q)` vanishes at the images
`(t, Ψ y)` of `|y − y₀| ≥ r/4`, and the global `C^{1,1}` antilipschitz chart `Ψ` maps
`N ∩ (ℝ × B_r(y₀))` onto `Q` over the ball (`(t, Ψ y) ∈ Q ↔ (t, y) ∈ N`), then
`h ∘ Ψ ∈ W̊(N)`. -/
theorem IsW01pZero.comp_flatN {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {N : Set (ℝ × (Fin d → ℝ))}
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : IsW01pZero p Q h) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ M)
    (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ (t, y) ∈ N)
    (hsupp : ∀ t y, r / 4 ≤ dist y y₀ → h (t, Ψ y) = 0) :
    IsW01pZero p N fun z => h (spaceMap Ψ z) := by
  have hg := ChangeOfVariables.IsW01pZero.comp_spaceMap hp1 hp hQ hh hΨ hDΨ hM hanti
  set ζ : (Fin d → ℝ) → ℝ := cutoffAt y₀ (r / 3) with hζ
  have hr3 : 0 < r / 3 := by positivity
  have hζs : tsupport ζ ⊆ closedBall y₀ (2 * (r / 3)) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra h1
    rw [mem_closedBall, not_le] at h1
    exact hy (cutoffAt_eq_zero hr3 h1.le)
  have hζc : HasCompactSupport ζ :=
    (isCompact_closedBall y₀ (2 * (r / 3))).of_isClosed_subset (isClosed_tsupport ζ) hζs
  have hball : ∀ y ∈ tsupport ζ, y ∈ ball y₀ r := fun y hy => by
    have := hζs hy
    rw [mem_closedBall] at this
    rw [mem_ball]; linarith
  have hQQ : spaceMap Ψ ⁻¹' Q ∩ {z | z.2 ∈ tsupport ζ} =
      N ∩ {z | z.2 ∈ tsupport ζ} := by
    ext z
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hflat z.1 z.2 (hball _ h2)).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hflat z.1 z.2 (hball _ h2)).2 h1, h2⟩
  have H := IsW01pZero.mul_spatial_transfer hp1 hg (contDiff_cutoffAt y₀ (r / 3)) hζc hQQ
  have e : (fun z => (ζ z.2 : ℂ) * h (spaceMap Ψ z)) = fun z => h (spaceMap Ψ z) := by
    funext z
    by_cases hz : dist z.2 y₀ ≤ r / 3
    · rw [hζ, cutoffAt_eq_one hr3 hz]; simp
    · have := hsupp z.1 z.2 (by linarith [not_le.1 hz])
      simp only [spaceMap, this, mul_zero]
  rw [e] at H
  exact H


/-- **Flattening of the class `G` onto a general target** (`(t, Ψ y) ∈ Q ↔ (t, y) ∈ N` over
the ball). -/
theorem IsLiftClassG.comp_flatN {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {N : Set (ℝ × (Fin d → ℝ))}
    {Q : Set (ℝ × (Fin d → ℝ))} (hQm : MeasurableSet Q) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hg : IsLiftClassG p Q g gt gx)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ M) (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ (t, y) ∈ N)
    (hsupp : ∀ t y, r / 4 ≤ dist y y₀ →
      g (t, Ψ y) = 0 ∧ gt (t, Ψ y) = 0 ∧ ∀ i, gx i (t, Ψ y) = 0) :
    IsLiftClassG p N (fun z => g (spaceMap Ψ z)) (fun z => gt (spaceMap Ψ z))
      (chainDX gx Ψ DΨ) := by
  have hG := ChangeOfVariables.IsLiftClassG.comp_spaceMap hp1 hp hQm hg hΨ hDΨ hM hanti
  obtain ⟨h0, h1, h2, ψ, hψ, l0, l1, l2⟩ := hG
  set G0 : ℝ × (Fin d → ℝ) → ℂ := fun z => g (spaceMap Ψ z) with hG0
  set G1 : ℝ × (Fin d → ℝ) → ℂ := fun z => gt (spaceMap Ψ z) with hG1
  set G2 : Fin d → ℝ × (Fin d → ℝ) → ℂ := chainDX gx Ψ DΨ with hG2
  -- the spatial cut-off
  set ζ : (Fin d → ℝ) → ℝ := cutoffAt y₀ (r / 3) with hζ
  have hr3 : 0 < r / 3 := by positivity
  have hζc' : ContDiff ℝ (⊤ : ℕ∞) ζ := contDiff_cutoffAt y₀ (r / 3)
  have hζs : tsupport ζ ⊆ closedBall y₀ (2 * (r / 3)) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra h1
    rw [mem_closedBall, not_le] at h1
    exact hy (cutoffAt_eq_zero hr3 h1.le)
  have hζc : HasCompactSupport ζ :=
    (isCompact_closedBall y₀ (2 * (r / 3))).of_isClosed_subset (isClosed_tsupport ζ) hζs
  have hball : ∀ y ∈ tsupport ζ, y ∈ ball y₀ r := fun y hy => by
    have := hζs hy
    rw [mem_closedBall] at this
    rw [mem_ball]; linarith
  set S : Set (ℝ × (Fin d → ℝ)) := {z | z.2 ∈ tsupport ζ} with hSdef
  have hS : MeasurableSet S := (isClosed_tsupport ζ).measurableSet.preimage measurable_snd
  have hQQ : spaceMap Ψ ⁻¹' Q ∩ S = N ∩ S := by
    ext z
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hflat z.1 z.2 (hball _ h2)).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hflat z.1 z.2 (hball _ h2)).2 h1, h2⟩
  have tr : ∀ {F : ℝ × (Fin d → ℝ) → ℂ}, (∀ z, z ∉ S → F z = 0) →
      eLpNorm F p (volume.restrict (N)) =
        eLpNorm F p (volume.restrict (spaceMap Ψ ⁻¹' Q)) := fun hF =>
    (eLpNorm_restrict_eq_of_vanish hS hQQ hF p).symm
  -- zeros
  have hfar : ∀ z : ℝ × (Fin d → ℝ), r / 3 < dist z.2 y₀ →
      G0 z = 0 ∧ G1 z = 0 ∧ ∀ i, G2 i z = 0 := fun z hz => by
    obtain ⟨e0, e1, e2⟩ := hsupp z.1 z.2 (by linarith)
    refine ⟨e0, e1, fun i => ?_⟩
    simp only [hG2, chainDX, spaceMap, e2, zero_mul, Finset.sum_const_zero]
  have hnotS : ∀ z, z ∉ S → r / 3 < dist z.2 y₀ := fun z hz => by
    by_contra h
    exact hz (subset_tsupport _ (by
      rw [mem_support, hζ, cutoffAt_eq_one hr3 (not_lt.1 h)]; exact one_ne_zero))
  have hζ1 : ∀ z : ℝ × (Fin d → ℝ), dist z.2 y₀ ≤ r / 3 → ζ z.2 = 1 := fun z hz =>
    cutoffAt_eq_one hr3 hz
  -- the cut-off as a function of `(t, x)`
  set f : ℝ × (Fin d → ℝ) → ℝ := fun z => ζ z.2 with hf
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f := hζc'.comp contDiff_snd
  have hd1 : Differentiable ℝ ζ := hζc'.differentiable (by simp)
  set dz : Fin d → ℝ × (Fin d → ℝ) → ℝ := fun i z => fderiv ℝ ζ z.2 (Pi.single i 1) with hdz
  obtain ⟨C0, hC0⟩ := hζc'.continuous.bounded_above_of_compact_support hζc
  obtain ⟨C1, hC1⟩ := (hζc'.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hζc.fderiv (𝕜 := ℝ))
  have hfB : ∀ z, |f z| ≤ C0.toNNReal := fun z =>
    (by simpa [hf] using hC0 z.2 : |f z| ≤ C0).trans (Real.le_coe_toNNReal _)
  have hdzB : ∀ i z, |dz i z| ≤ C1.toNNReal := fun i z => by
    rw [← Real.norm_eq_abs]
    exact (((fderiv ℝ ζ z.2).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_single_le i)).trans (hC1 z.2))).trans (Real.le_coe_toNNReal _)
  have hfm : Measurable f := hfc.continuous.measurable
  have hdzm : ∀ i, Measurable (dz i) := fun i =>
    (((hζc'.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
      continuous_const).measurable
  have hf0 : ∀ z, z ∉ S → f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport (f := ζ) hz
  have hdz0 : ∀ i z, z ∉ S → dz i z = 0 := fun i z hz => by
    simp [hdz, fderiv_of_notMem_tsupport ℝ (f := ζ) hz]
  have hdz1 : ∀ i z, dist z.2 y₀ ≤ r / 3 → dz i z = 0 := fun i z hz => by
    have hmax : IsLocalMax ζ z.2 := Eventually.of_forall fun y => by
      rw [hζ, cutoffAt_eq_one hr3 hz]; exact cutoffAt_le_one _ _ _
    simp [hdz, hmax.fderiv_eq_zero]
  -- the functions equal their cut-offs
  have eG0 : ∀ z, (f z : ℂ) * G0 z = G0 z := fun z => by
    by_cases hz : dist z.2 y₀ ≤ r / 3
    · simp [hf, hζ1 z hz]
    · simp [(hfar z (not_le.1 hz)).1]
  -- derivatives of the new approximants
  have hDψ : ∀ n z (v : ℝ × (Fin d → ℝ)), fderiv ℝ (fun z => (f z : ℂ) * ψ n z) z v =
      (f z : ℂ) * fderiv ℝ (ψ n) z v + (fderiv ℝ ζ z.2 v.2 : ℂ) * ψ n z := by
    intro n z v
    have h1 : HasFDerivAt (fun z => (f z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z ((hfc.differentiable (by simp)) z).hasFDerivAt
    have h2 := ((hψ n).differentiable (by simp) z).hasFDerivAt
    have h3 : HasFDerivAt (fun z => (f z : ℂ) * ψ n z) _ z := h1.mul h2
    rw [h3.fderiv]
    have hfd : fderiv ℝ f z v = fderiv ℝ ζ z.2 v.2 := by
      have : HasFDerivAt f ((fderiv ℝ ζ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))) z :=
        (hd1 z.2).hasFDerivAt.comp z hasFDerivAt_snd
      rw [this.fderiv]; rfl
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      hfd, smul_eq_mul]
    ring
  have mψ : ∀ n, AEStronglyMeasurable (ψ n) (volume.restrict (spaceMap Ψ ⁻¹' Q)) := fun n =>
    (hψ n).continuous.aestronglyMeasurable
  refine ⟨?_, ?_, fun i => ?_, fun n z => (f z : ℂ) * ψ n z,
    fun n => (Complex.ofRealCLM.contDiff.comp hfc).mul (hψ n), ?_, ?_, fun i => ?_⟩
  · rw [memLp_iff, tr fun z hz => (hfar z (hnotS z hz)).1]; exact h0
  · rw [memLp_iff, tr fun z hz => (hfar z (hnotS z hz)).2.1]; exact h1
  · rw [memLp_iff, tr fun z hz => (hfar z (hnotS z hz)).2.2 i]; exact h2 i
  · have e : ∀ n, eLpNorm ((fun z => (f z : ℂ) * ψ n z) - G0) p (volume.restrict (N)) =
        eLpNorm (fun z => (ψ n - G0) z * f z) p (volume.restrict (spaceMap Ψ ⁻¹' Q)) := by
      intro n
      rw [tr fun z hz => by simp [hf0 z hz, (hfar z (hnotS z hz)).1]]
      congr 1; funext z; simp only [Pi.sub_apply]; linear_combination eG0 z
    rw [funext e]
    exact tendsto_eLpNorm_mul_ofReal (fun n => (mψ n).sub h0.aestronglyMeasurable) l0 hfm hfB
  · have e : ∀ n, eLpNorm (fun z => fderiv ℝ (fun z => (f z : ℂ) * ψ n z) z (1, 0) - G1 z) p
        (volume.restrict (N)) = eLpNorm (fun z => (fderiv ℝ (ψ n) z (1, 0) - G1 z) *
          f z) p (volume.restrict (spaceMap Ψ ⁻¹' Q)) := by
      intro n
      rw [tr fun z hz => by simp [hDψ, hf0 z hz, (hfar z (hnotS z hz)).2.1]]
      congr 1; funext z
      rw [hDψ]
      by_cases hz : dist z.2 y₀ ≤ r / 3
      · simp [hf, hζ1 z hz]
      · simp [hf, (hfar z (not_le.1 hz)).2.1]
        ring
    rw [funext e]
    exact tendsto_eLpNorm_mul_ofReal (fun n => ((((hψ n).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable).sub h1.aestronglyMeasurable) l1 hfm hfB
  · have e : ∀ n, eLpNorm (fun z => fderiv ℝ (fun z => (f z : ℂ) * ψ n z) z (0, Pi.single i 1) -
        G2 i z) p (volume.restrict (N)) =
        eLpNorm ((fun z => (fderiv ℝ (ψ n) z (0, Pi.single i 1) - G2 i z) * f z) +
          fun z => (ψ n - G0) z * dz i z) p (volume.restrict (spaceMap Ψ ⁻¹' Q)) := by
      intro n
      rw [tr fun z hz => by
        have h0' := hdz0 i z hz
        simp only [hdz] at h0'
        simp [hDψ, hf0 z hz, h0', (hfar z (hnotS z hz)).2.2 i]]
      congr 1; funext z
      rw [hDψ]
      simp only [Pi.add_apply, Pi.sub_apply]
      by_cases hz : dist z.2 y₀ ≤ r / 3
      · have h1 := hζ1 z hz
        have h2 := hdz1 i z hz
        simp only [hdz] at h2
        simp only [hf, h1, h2, hdz]
        push_cast
        ring
      · obtain ⟨e0, -, e2⟩ := hfar z (not_le.1 hz)
        simp only [e0, e2 i, hdz]
        ring
    rw [funext e]
    have hm1 : ∀ n, AEStronglyMeasurable (fun z => fderiv ℝ (ψ n) z (0, Pi.single i 1) -
        G2 i z) (volume.restrict (spaceMap Ψ ⁻¹' Q)) := fun n =>
      ((((hψ n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).sub
        (h2 i).aestronglyMeasurable
    have t1 := tendsto_eLpNorm_mul_ofReal hm1 (l2 i) hfm hfB
    have t2 := tendsto_eLpNorm_mul_ofReal (fun n => (mψ n).sub h0.aestronglyMeasurable) l0
      (hdzm i) (hdzB i)
    have h := t1.add t2
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_add_le hp1

/-! ### Finite-time cylinders -/

/-- A spatial flattening of `Ω` on `B_r(y₀)` flattens `parabolicCyl Ω T` onto
`neumannCyl k T`, for every `T`. -/
theorem flat_parabolicCyl_neumannCyl {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {y₀ : Fin d → ℝ} {r : ℝ} {k : Fin d}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k) (T : WithBot ℝ) :
    ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ parabolicCyl Ω T ↔ (t, y) ∈ neumannCyl k T := by
  intro t y hy
  simp only [parabolicCyl, neumannCyl, mem_inter_iff, mem_ofPred_eq, hflat y hy]
  exact Iff.rfl

theorem isOpen_parabolicCyl_of {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (T : WithBot ℝ) : IsOpen (parabolicCyl Ω T) :=
  (isOpen_halfSpace d T).inter (hΩ.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd))

/-- **Flattening of `W̊` on `Q_T`.** If `h ∈ W̊(parabolicCyl Ω T)` vanishes at the images
`(t, Ψ y)` of `|y − y₀| ≥ r/4`, and `Ψ` flattens `Ω` on `B_r(y₀)`, then
`h ∘ Ψ ∈ W̊(neumannCyl k T)`; `T : WithBot ℝ` arbitrary. -/
theorem IsW01pZero.comp_flat_parabolicCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {T : WithBot ℝ}
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : IsW01pZero p (parabolicCyl Ω T) h)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ M) (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hsupp : ∀ t y, r / 4 ≤ dist y y₀ → h (t, Ψ y) = 0) :
    IsW01pZero p (neumannCyl k T) fun z => h (spaceMap Ψ z) :=
  IsW01pZero.comp_flatN hp1 hp (isOpen_parabolicCyl_of hΩ T) hh hΨ hDΨ hM hanti hr
    (flat_parabolicCyl_neumannCyl hflat T) hsupp

/-- **Flattening of the class `G` on `Q_T`**, `T : WithBot ℝ` arbitrary. -/
theorem IsLiftClassG.comp_flat_parabolicCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {T : WithBot ℝ}
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (parabolicCyl Ω T) g gt gx)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ M) (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hsupp : ∀ t y, r / 4 ≤ dist y y₀ →
      g (t, Ψ y) = 0 ∧ gt (t, Ψ y) = 0 ∧ ∀ i, gx i (t, Ψ y) = 0) :
    IsLiftClassG p (neumannCyl k T) (fun z => g (spaceMap Ψ z)) (fun z => gt (spaceMap Ψ z))
      (chainDX gx Ψ DΨ) :=
  IsLiftClassG.comp_flatN hp1 hp (isOpen_parabolicCyl_of hΩ T).measurableSet hg hΨ hDΨ hM
    hanti hr (flat_parabolicCyl_neumannCyl hflat T) hsupp

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
