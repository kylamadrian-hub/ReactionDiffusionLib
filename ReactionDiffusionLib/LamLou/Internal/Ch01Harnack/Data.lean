/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Translate

/-!
# Hypotheses of the global Harnack inequality and time translation (internal)

`HData` bundles the hypotheses of Lam–Lou, Theorem 1.2.6 on `Ω × (0, T)` (continuous
coefficients, ellipticity `λ`, bound `Λ`, obliqueness `κ`, modulus `ω`, a nonnegative strong
solution with `B u = 0` classically). `HData.shift` translates them to a time window
`[τ, τ + W] ⊆ [0, T]`. The remaining lemmas convert the bundle into the hypotheses of the local
boundary estimates (strong subsolutions, boundary inequalities on `Ω ∩ V` with the boundary
operator extended by `0` off `∂Ω`, measurability from continuity).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.HData`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.HData.shift`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

open MeasureTheory Set Filter TauCeti TauCeti.PDE

/-- The hypotheses of the global Harnack inequality on `Ω × (0, T)`. -/
structure HData {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T lam Λ κ : ℝ) (ω : ℝ → ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop where
  ha : ContinuousOn a (closure Ω ×ˢ Icc 0 T)
  hb : ContinuousOn b (closure Ω ×ˢ Icc 0 T)
  hc : ContinuousOn c (closure Ω ×ˢ Icc 0 T)
  hell : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
    lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j
  hbd : ∀ X ∈ Ω ×ˢ Ioc 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ
  hobl : ∀ X ∈ frontier Ω ×ˢ Icc 0 T,
    κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
      0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)
  hmod : ∀ X ∈ frontier Ω ×ˢ Icc 0 T, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
    ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)
  hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T)
  hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
    closure Q' ⊆ Ω ×ˢ Ioo 0 T →
    IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u
  hpos : ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ u X
  hBsub : IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u
  hBsup : IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u

/-- **Translation of strong solutions.** -/
theorem strongSol_comp_add_right {N : ℕ} {q : ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hQ : MeasurableSet Q)
    (h : EuclideanSpace ℝ (Fin N) × ℝ)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsParabolicStrongSolution q Q a b c f u) :
    IsParabolicStrongSolution q ((· + h) ⁻¹' Q) (fun X => a (X + h))
      (fun X => b (X + h)) (fun X => c (X + h)) (fun X => f (X + h)) (fun X => u (X + h)) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu
  refine ⟨fun X => ut (X + h), fun i X => ux i (X + h), fun i j X => uxx i j (X + h),
    Ch01Huska.isW21pSobolev_comp_add_right hQ h hW, ?_⟩
  exact (Ch01Huska.measurePreserving_add_right_restrict hQ h).quasiMeasurePreserving.ae heq

/-- A strong solution is a strong subsolution. -/
theorem strongSol_sub {N : ℕ} {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsParabolicStrongSolution q Q a b c f u) :
    IsParabolicStrongSubsolution q Q a b c f u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu
  exact ⟨ut, ux, uxx, hW, heq.mono fun X hX => hX.le⟩

theorem mem_shift {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ} {τ : ℝ}
    (hIJ : ∀ t ∈ I, t + τ ∈ J) {X : EuclideanSpace ℝ (Fin N) × ℝ} (hX : X ∈ S ×ˢ I) :
    X + ((0 : EuclideanSpace ℝ (Fin N)), τ) ∈ S ×ˢ J :=
  ⟨by simpa using hX.1, by simpa using hIJ _ hX.2⟩

/-- **Time translation of the hypotheses** to a window `[τ, τ + W] ⊆ [0, T]`. -/
theorem HData.shift {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T lam Λ κ : ℝ}
    {ω : ℝ → ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hd : HData Ω T lam Λ κ ω a b p c p0 u) {τ W : ℝ} (hτ : 0 ≤ τ) (hW : τ + W ≤ T) :
    HData Ω W lam Λ κ ω (fun X => a (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
      (fun X => b (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
      (fun X => p (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
      (fun X => c (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
      (fun X => p0 (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)))
      (fun X => u (X + ((0 : EuclideanSpace ℝ (Fin N)), τ))) := by
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), τ) with hh
  have hIcc : ∀ t ∈ Icc 0 W, t + τ ∈ Icc 0 T := fun t ht => ⟨by linarith [ht.1], by
    linarith [ht.2]⟩
  have hIoc : ∀ t ∈ Ioc 0 W, t + τ ∈ Ioc 0 T := fun t ht => ⟨by linarith [ht.1], by
    linarith [ht.2]⟩
  have hIoo : ∀ t ∈ Ioo 0 W, t + τ ∈ Ioo 0 T := fun t ht => ⟨by linarith [ht.1], by
    linarith [ht.2]⟩
  have hcont : ∀ {β : Type} [TopologicalSpace β] {f : EuclideanSpace ℝ (Fin N) × ℝ → β},
      ContinuousOn f (closure Ω ×ˢ Icc 0 T) →
      ContinuousOn (fun X => f (X + h)) (closure Ω ×ˢ Icc 0 W) := fun hf =>
    hf.comp (continuous_id.add continuous_const).continuousOn fun X hX => mem_shift hIcc hX
  refine ⟨hcont hd.ha, hcont hd.hb, hcont hd.hc, fun X hX => hd.hell _ (mem_shift hIoc hX),
    fun X hX => hd.hbd _ (mem_shift hIoc hX), fun X hX => ?_, fun X hX Y hY => ?_,
    hcont hd.hu, ?_, fun X hX => hd.hpos _ (mem_shift hIoc hX), ?_, ?_⟩
  · have := hd.hobl _ (mem_shift hIcc hX)
    simpa [hh] using this
  · have := hd.hmod _ (mem_shift hIcc hX) _ (mem_shift hIcc hY)
    rwa [dist_add_right] at this
  · intro Q' hQo hQc hQs
    set Q'' := (· + -h) ⁻¹' Q' with hQ''
    have hcl : closure Q'' = (· + -h) ⁻¹' closure Q' :=
      ((Homeomorph.addRight (-h)).preimage_closure Q').symm
    have hQ''o : IsOpen Q'' := hQo.preimage (continuous_id.add continuous_const)
    have hQ''c : IsCompact (closure Q'') := by
      rw [hcl]; exact (Homeomorph.addRight (-h)).isCompact_preimage.2 hQc
    have hQ''s : closure Q'' ⊆ Ω ×ˢ Ioo 0 T := by
      rw [hcl]
      intro Z hZ
      have h1 := mem_shift (τ := τ) hIoo (hQs hZ)
      simpa [hh] using h1
    have hsol := strongSol_comp_add_right hQ''o.measurableSet h (hd.hsol Q'' hQ''o hQ''c hQ''s)
    have hpre : (· + h) ⁻¹' Q'' = Q' := by
      ext Z; simp [hQ'']
    rwa [hpre] at hsol
  · obtain ⟨hc, Du, hDc, hDd, hBi⟩ := hd.hBsub
    refine ⟨hcont hc, fun X => Du (X + h), hcont hDc, fun X hX => ?_, fun X hX =>
      hBi _ (mem_shift hIoc hX)⟩
    have := hDd _ (mem_shift hIcc hX)
    simpa [hh] using this
  · obtain ⟨hc, Du, hDc, hDd, hBi⟩ := hd.hBsup
    refine ⟨hcont hc, fun X => Du (X + h), hcont hDc, fun X hX => ?_, fun X hX =>
      hBi _ (mem_shift hIoc hX)⟩
    have := hDd _ (mem_shift hIcc hX)
    simpa [hh] using this

/-- Restriction of a boundary subsolution to smaller time sets. -/
theorem bsub_mono {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J I' J' : Set ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 g u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hI : I' ⊆ I) (hJ : J' ⊆ J)
    (h : IsParabolicClassicalBoundarySubsolution Ω I J p p0 g u) :
    IsParabolicClassicalBoundarySubsolution Ω I' J' p p0 g u := by
  obtain ⟨hc, Du, hDc, hDd, hBi⟩ := h
  exact ⟨hc.mono (prod_mono le_rfl hI), Du, hDc.mono (prod_mono le_rfl hI),
    fun X hX => hDd X ⟨hX.1, hI hX.2⟩, fun X hX => hBi X ⟨hX.1, hJ hX.2⟩⟩

/-- A boundary subsolution on `Ω` gives one on `Ω ∩ V`, with `(p, p⁰)` extended by `0` off
`∂Ω`. -/
theorem bsub_local {N : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin N))} {I J I' : Set ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hI : I' ⊆ I) (hJ : I' ⊆ J)
    (h : IsParabolicClassicalBoundarySubsolution Ω I J p p0 (fun _ => 0) u) :
    IsParabolicClassicalBoundarySubsolution (Ω ∩ V) I' I'
      ((frontier Ω ×ˢ univ).indicator p) ((frontier Ω ×ˢ univ).indicator p0)
      (fun _ => 0) u := by
  obtain ⟨hc, Du, hDc, hDd, hBi⟩ := h
  have hcl : closure (Ω ∩ V) ×ˢ I' ⊆ closure Ω ×ˢ I :=
    prod_mono (closure_mono inter_subset_left) hI
  refine ⟨hc.mono hcl, Du, hDc.mono hcl, fun X hX => hDd X ⟨hX.1.1, hI hX.2⟩,
    fun X hX => ?_⟩
  by_cases hX1 : X.1 ∈ frontier Ω
  · have hm : X ∈ frontier Ω ×ˢ (univ : Set ℝ) := ⟨hX1, trivial⟩
    rw [indicator_of_mem hm, indicator_of_mem hm]
    exact hBi X ⟨hX1, hJ hX.2⟩
  · have hm : X ∉ frontier Ω ×ˢ (univ : Set ℝ) := fun h' => hX1 h'.1
    rw [indicator_of_notMem hm, indicator_of_notMem hm]
    simp

/-- A boundary supersolution on `Ω` gives one on `Ω ∩ V`, with `(p, p⁰)` extended by `0` off
`∂Ω`. -/
theorem bsup_local {N : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin N))} {I J I' : Set ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hI : I' ⊆ I) (hJ : I' ⊆ J)
    (h : IsParabolicClassicalBoundarySupersolution Ω I J p p0 (fun _ => 0) u) :
    IsParabolicClassicalBoundarySupersolution (Ω ∩ V) I' I'
      ((frontier Ω ×ˢ univ).indicator p) ((frontier Ω ×ˢ univ).indicator p0)
      (fun _ => 0) u := by
  obtain ⟨hc, Du, hDc, hDd, hBi⟩ := h
  have hcl : closure (Ω ∩ V) ×ˢ I' ⊆ closure Ω ×ˢ I :=
    prod_mono (closure_mono inter_subset_left) hI
  refine ⟨hc.mono hcl, Du, hDc.mono hcl, fun X hX => hDd X ⟨hX.1.1, hI hX.2⟩,
    fun X hX => ?_⟩
  by_cases hX1 : X.1 ∈ frontier Ω
  · have hm : X ∈ frontier Ω ×ˢ (univ : Set ℝ) := ⟨hX1, trivial⟩
    rw [indicator_of_mem hm, indicator_of_mem hm]
    exact hBi X ⟨hX1, hJ hX.2⟩
  · have hm : X ∉ frontier Ω ×ˢ (univ : Set ℝ) := fun h' => hX1 h'.1
    rw [indicator_of_notMem hm, indicator_of_notMem hm]
    simp

/-- Measurability of the matrix entries from continuity. -/
theorem aesm_a {N : ℕ} {S S' : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ} (ha : ContinuousOn a S)
    (hS' : MeasurableSet S') (hSS : S' ⊆ S) (i j : Fin N) :
    AEStronglyMeasurable (fun X => a X i j) (volume.restrict S') := by
  have hij : Continuous fun A : Matrix (Fin N) (Fin N) ℝ => A i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hij.comp_continuousOn (ha.mono hSS)).aestronglyMeasurable hS'

/-- Measurability of the vector entries from continuity. -/
theorem aesm_b {N : ℕ} {S S' : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)} (hb : ContinuousOn b S)
    (hS' : MeasurableSet S') (hSS : S' ⊆ S) (i : Fin N) :
    AEStronglyMeasurable (fun X => b X i) (volume.restrict S') :=
  ((EuclideanSpace.proj i).continuous.comp_continuousOn (hb.mono hSS)).aestronglyMeasurable hS'

/-- Measurability of a scalar coefficient from continuity. -/
theorem aesm_c {N : ℕ} {S S' : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hc : ContinuousOn c S)
    (hS' : MeasurableSet S') (hSS : S' ⊆ S) :
    AEStronglyMeasurable c (volume.restrict S') :=
  (hc.mono hSS).aestronglyMeasurable hS'

/-- The closure of a local cylinder lies in `Ω̄ × [0, T]`. -/
theorem closure_cyl_subset {N : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin N))} {α β T : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ T) :
    closure ((Ω ∩ V) ×ˢ Ioo α β) ⊆ closure Ω ×ˢ Icc 0 T := by
  rw [closure_prod_eq]
  exact prod_mono (closure_mono inter_subset_left)
    (closure_minimal (fun t ht => ⟨hα.trans ht.1.le, ht.2.le.trans hβ⟩) isClosed_Icc)

end ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

end
