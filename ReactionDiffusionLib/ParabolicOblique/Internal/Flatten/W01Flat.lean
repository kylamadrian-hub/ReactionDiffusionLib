/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.CutoffFlat
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.W01pZeroComp
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W2InftyMul
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.GlobalExtension

/-!
# Flattening the trace class `W̊`

Flattening layer of the bounded-domain assembly. The boundary
condition of the target theorem is encoded by `IsW01pZero p Q h` (`h` is the `L_p(Q)` limit,
with its spatial derivatives, of smooth functions with compact support in `Q`). For a chart
`Ψ` flattening `Q` on `B_r(y₀)` and `h` vanishing at the images of `|y − y₀| ≥ r/4`, the
transported function `h ∘ Ψ` is in `W̊` of the half-space `{y_k > 0}`
(`IsW01pZero.comp_flat`).

Proof: `ChangeOfVariables.IsW01pZero.comp_spaceMap` gives `h ∘ Ψ ∈ W̊(Ψ⁻¹ Q)`; multiplying the
approximants by a smooth spatial cut-off `ζ` (`= 1` on `B_{r/3}(y₀)`, supported in
`B_{2r/3}(y₀)`) moves their supports into `Ψ⁻¹ Q ∩ (ℝ × B_r(y₀)) ⊆ {y_k > 0}`, and all `L_p`
norms of functions vanishing off `ℝ × supp ζ` agree on `Ψ⁻¹ Q` and on `{y_k > 0}`
(`IsW01pZero.mul_spatial_transfer`).

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Section 2.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `L_p` norms of functions vanishing off `S` only see `A ∩ S`. -/
theorem eLpNorm_restrict_eq_of_vanish {A B S : Set (ℝ × (Fin d → ℝ))} (hS : MeasurableSet S)
    (hAB : A ∩ S = B ∩ S) {F : ℝ × (Fin d → ℝ) → ℂ} (hF : ∀ z, z ∉ S → F z = 0)
    (p : ℝ≥0∞) : eLpNorm F p (volume.restrict A) = eLpNorm F p (volume.restrict B) := by
  have hFS : S.indicator F = F := indicator_eq_self.2 fun z hz => by
    by_contra h; exact hz (hF z h)
  rw [← hFS, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    Measure.restrict_restrict hS, Measure.restrict_restrict hS, inter_comm S A,
    inter_comm S B, hAB]

/-- **Spatial cut-off of a `W̊` function, with a change of domain.** If `h ∈ W̊(Q)` and `ζ` is
a smooth compactly supported function of `x`, then `ζ h ∈ W̊(Q₂)` for every `Q₂` that agrees
with `Q` over the support of `ζ`. -/
theorem IsW01pZero.mul_spatial_transfer {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Q Q₂ : Set (ℝ × (Fin d → ℝ))} {h : ℝ × (Fin d → ℝ) → ℂ} (h0 : IsW01pZero p Q h)
    {ζ : (Fin d → ℝ) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hQQ : Q ∩ {z | z.2 ∈ tsupport ζ} = Q₂ ∩ {z | z.2 ∈ tsupport ζ}) :
    IsW01pZero p Q₂ fun z => (ζ z.2 : ℂ) * h z := by
  obtain ⟨hh, hx, φ, hxL, hφ, hc, hcx⟩ := h0
  set S : Set (ℝ × (Fin d → ℝ)) := {z | z.2 ∈ tsupport ζ} with hSdef
  have hS : MeasurableSet S := (isClosed_tsupport ζ).measurableSet.preimage measurable_snd
  -- the spatial cut-off as a function of `(t, x)`
  set f : ℝ × (Fin d → ℝ) → ℝ := fun z => ζ z.2 with hf
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f := hζ.comp contDiff_snd
  have hd1 : Differentiable ℝ ζ := hζ.differentiable (by simp)
  set dz : Fin d → ℝ × (Fin d → ℝ) → ℝ := fun i z => fderiv ℝ ζ z.2 (Pi.single i 1) with hdz
  obtain ⟨C0, hC0⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨C1, hC1⟩ := (hζ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hζc.fderiv (𝕜 := ℝ))
  have hfB : ∀ z, |f z| ≤ C0 := fun z => by simpa [hf] using hC0 z.2
  have hdzB : ∀ i z, |dz i z| ≤ C1 := fun i z => by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ ζ z.2).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_single_le i)).trans (hC1 z.2))
  have hfm : Measurable f := hfc.continuous.measurable
  have hdzm : ∀ i, Measurable (dz i) := fun i =>
    (((hζ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const).measurable
  -- vanishing off `S`
  have hf0 : ∀ z, z ∉ S → f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport (f := ζ) hz
  have hdz0 : ∀ i z, z ∉ S → dz i z = 0 := fun i z hz => by
    simp [hdz, fderiv_of_notMem_tsupport ℝ (f := ζ) hz]
  have tr : ∀ {F : ℝ × (Fin d → ℝ) → ℂ}, (∀ z, z ∉ S → F z = 0) →
      eLpNorm F p (volume.restrict Q₂) = eLpNorm F p (volume.restrict Q) := fun hF =>
    (eLpNorm_restrict_eq_of_vanish hS hQQ hF p).symm
  have van : ∀ {c : ℝ × (Fin d → ℝ) → ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}, (∀ z, z ∉ S → c z = 0) →
      ∀ z, z ∉ S → (c z : ℂ) * g z = 0 := fun hc z hz => by simp [hc z hz]
  -- derivative of the approximants
  have hDψ : ∀ n z i, fderiv ℝ (fun z => (f z : ℂ) * φ n z) z (0, Pi.single i 1) =
      (f z : ℂ) * fderiv ℝ (φ n) z (0, Pi.single i 1) + (dz i z : ℂ) * φ n z := by
    intro n z i
    have h1 : HasFDerivAt (fun z => (f z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z ((hfc.differentiable (by simp)) z).hasFDerivAt
    have h2 := ((hφ n).1.differentiable (by simp) z).hasFDerivAt
    have h3 : HasFDerivAt (fun z => (f z : ℂ) * φ n z) _ z := h1.mul h2
    rw [h3.fderiv]
    have hfd : fderiv ℝ f z (0, Pi.single i 1) = dz i z := by
      have : HasFDerivAt f ((fderiv ℝ ζ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))) z :=
        (hd1 z.2).hasFDerivAt.comp z hasFDerivAt_snd
      rw [this.fderiv]; rfl
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, hfd, smul_eq_mul]
    ring
  refine ⟨?_, fun i z => (f z : ℂ) * hx i z + (dz i z : ℂ) * h z,
    fun n z => (f z : ℂ) * φ n z, fun i => ?_, fun n => ⟨?_, ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [memLp_iff, tr (van hf0)]
    have := memLp_mul_ofReal hh hfm.aestronglyMeasurable (Eventually.of_forall hfB)
    exact memLp_iff.1 (by simpa only [mul_comm] using this)
  · rw [memLp_iff, tr fun z hz => by simp [hf0 z hz, hdz0 i z hz]]
    have h1 := memLp_mul_ofReal (hxL i) hfm.aestronglyMeasurable (Eventually.of_forall hfB)
    have h2 := memLp_mul_ofReal hh (hdzm i).aestronglyMeasurable
      (Eventually.of_forall (hdzB i))
    refine memLp_iff.1 ?_
    convert h1.add h2 using 1
    funext z
    simp only [Pi.add_apply]
    ring
  · exact (Complex.ofRealCLM.contDiff.comp hfc).mul (hφ n).1
  · exact (hφ n).2.1.mul_left
  · intro z hz
    have hz1 : z ∈ tsupport (φ n) := tsupport_mul_subset_right hz
    have hz2 : z ∈ S := by
      have h3 : z ∈ tsupport fun z => (f z : ℂ) := tsupport_mul_subset_left hz
      have h4 : tsupport (fun z => (f z : ℂ)) ⊆ S := by
        refine closure_minimal (fun w hw => ?_) ((isClosed_tsupport ζ).preimage continuous_snd)
        by_contra h5
        exact hw (by simp [hf0 w h5])
      exact h4 h3
    have hzQ : z ∈ Q ∩ S := ⟨(hφ n).2.2 hz1, hz2⟩
    rw [hQQ] at hzQ
    exact hzQ.1
  · have e : ∀ n, eLpNorm ((fun z => (f z : ℂ) * φ n z) - fun z => (f z : ℂ) * h z) p
        (volume.restrict Q₂) = eLpNorm (fun z => (φ n - h) z * f z) p (volume.restrict Q) := by
      intro n
      rw [tr fun z hz => by simp [hf0 z hz]]
      congr 1; funext z; simp only [Pi.sub_apply]; ring
    rw [funext e]
    exact tendsto_eLpNorm_mul_ofReal (fun n => ((hφ n).1.continuous.aestronglyMeasurable.sub
      hh.aestronglyMeasurable)) hc hfm (B := C0.toNNReal)
      fun z => (hfB z).trans (Real.le_coe_toNNReal _)
  · have e : ∀ n, eLpNorm (fun z => fderiv ℝ (fun z => (f z : ℂ) * φ n z) z (0, Pi.single i 1) -
        ((f z : ℂ) * hx i z + (dz i z : ℂ) * h z)) p (volume.restrict Q₂) =
        eLpNorm ((fun z => (fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) * f z) +
          fun z => (φ n - h) z * dz i z) p (volume.restrict Q) := by
      intro n
      rw [tr fun z hz => by simp [hDψ, hf0 z hz, hdz0 i z hz]]
      congr 1; funext z; simp only [hDψ, Pi.sub_apply, Pi.add_apply]; ring
    simp only [e]
    have hm1 : ∀ n, AEStronglyMeasurable (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) -
        hx i z) (volume.restrict Q) := fun n =>
      ((((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).sub
        (hxL i).aestronglyMeasurable
    have t1 := tendsto_eLpNorm_mul_ofReal hm1 (hcx i) hfm (B := C0.toNNReal)
      fun z => (hfB z).trans (Real.le_coe_toNNReal _)
    have t2 := tendsto_eLpNorm_mul_ofReal (fun n => ((hφ n).1.continuous.aestronglyMeasurable.sub
      hh.aestronglyMeasurable)) hc (hdzm i) (B := C1.toNNReal)
      fun z => (hdzB i z).trans (Real.le_coe_toNNReal _)
    have h := t1.add t2
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => eLpNorm_add_le hp1

/-- **Flattening of `W̊`.** If `h ∈ W̊(Q)` vanishes at the images `(t, Ψ y)` of
`|y − y₀| ≥ r/4`, and the global `C^{1,1}` antilipschitz chart `Ψ` flattens `Q` on
`ℝ × B_r(y₀)`, then `h ∘ Ψ ∈ W̊({y_k > 0})`. -/
theorem IsW01pZero.comp_flat {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : IsW01pZero p Q h) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ M)
    (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (hflat : ∀ t, ∀ y ∈ ball y₀ r, (t, Ψ y) ∈ Q ↔ 0 < y k)
    (hsupp : ∀ t y, r / 4 ≤ dist y y₀ → h (t, Ψ y) = 0) :
    IsW01pZero p (halfCyl k) fun z => h (spaceMap Ψ z) := by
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
      halfCyl k ∩ {z | z.2 ∈ tsupport ζ} := by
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

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
