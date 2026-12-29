/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Translation of strong (sub)solutions (internal)

Translating `(x, t) ↦ (x, t) + h` preserves the `W^{2,1}_p` structure
(`isW21pSobolev_comp_add_right`, from `TauCeti`'s `HasWeakLineDerivOn.comp_add_right` and the
translation invariance of Lebesgue measure) and strong subsolutions with the translated
coefficients (`IsParabolicStrongSubsolution.comp_add_right`). Used to move statements with time
origin `0` (as the boundary point lemma `hopf_barrier_le`) to an arbitrary time, towards
Húska 2006, Proposition 3.6, and Lam–Lou, Theorem 1.2.6 (windows `(t₁, t₁ + T)`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.isW21pSobolev_comp_add_right`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.IsParabolicStrongSubsolution.comp_add_right`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Function MeasureTheory Set Topology TauCeti ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

variable {n : ℕ}

/-- Lebesgue measure on `ℝⁿ × ℝ` is translation invariant (activated locally). -/
theorem volume_isAddRightInvariant_eprod :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).IsAddRightInvariant :=
  inferInstanceAs ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    (volume : Measure ℝ)).IsAddRightInvariant

/-- Lebesgue measure on `ℝⁿ × ℝ` is an additive Haar measure (activated locally). -/
theorem volume_isAddHaarMeasure_eprod :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    (volume : Measure ℝ)).IsAddHaarMeasure

attribute [local instance] volume_isAddRightInvariant_eprod volume_isAddHaarMeasure_eprod

theorem measurePreserving_add_right_restrict {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hQ : MeasurableSet Q) (h : EuclideanSpace ℝ (Fin n) × ℝ) :
    MeasurePreserving (· + h) (volume.restrict ((· + h) ⁻¹' Q)) (volume.restrict Q) :=
  (measurePreserving_add_right volume h).restrict_preimage hQ

theorem memLp_comp_add_right {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hQ : MeasurableSet Q)
    (h : EuclideanSpace ℝ (Fin n) × ℝ) {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hf : MemLp f p (volume.restrict Q)) :
    MemLp (fun X => f (X + h)) p (volume.restrict ((· + h) ⁻¹' Q)) :=
  hf.comp_measurePreserving (measurePreserving_add_right_restrict hQ h)

theorem interior_preimage_add_right (Q : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (h : EuclideanSpace ℝ (Fin n) × ℝ) :
    interior ((· + h) ⁻¹' Q) = (· + h) ⁻¹' interior Q :=
  ((Homeomorph.addRight h).preimage_interior Q).symm

/-- **Translation preserves `W^{2,1}_p`.** -/
theorem isW21pSobolev_comp_add_right {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (hQ : MeasurableSet Q) (h : EuclideanSpace ℝ (Fin n) × ℝ)
    {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hu : IsW21pSobolev p Q u ut ux uxx) :
    IsW21pSobolev p ((· + h) ⁻¹' Q) (fun X => u (X + h)) (fun X => ut (X + h))
      (fun i X => ux i (X + h)) (fun i j X => uxx i j (X + h)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hu
  have hmaps : MapsTo (· + h)
      ((⟨interior ((· + h) ⁻¹' Q), isOpen_interior⟩ : TopologicalSpace.Opens _) : Set _)
      ((⟨interior Q, isOpen_interior⟩ : TopologicalSpace.Opens _) : Set _) := by
    intro X hX
    change X ∈ interior ((· + h) ⁻¹' Q) at hX
    rw [interior_preimage_add_right] at hX
    exact hX
  exact ⟨memLp_comp_add_right hQ h h1, fun i => memLp_comp_add_right hQ h (h2 i),
    fun i j => memLp_comp_add_right hQ h (h3 i j), memLp_comp_add_right hQ h h4,
    fun i => (h5 i).comp_add_right hmaps, fun i j => (h6 i j).comp_add_right hmaps,
    h7.comp_add_right hmaps⟩

/-- **Translation of strong subsolutions.** -/
theorem IsParabolicStrongSubsolution.comp_add_right {q : ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hQ : MeasurableSet Q)
    (h : EuclideanSpace ℝ (Fin n) × ℝ)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c f u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : LamLou.IsParabolicStrongSubsolution q Q a b c f u) :
    LamLou.IsParabolicStrongSubsolution q ((· + h) ⁻¹' Q) (fun X => a (X + h))
      (fun X => b (X + h)) (fun X => c (X + h)) (fun X => f (X + h)) (fun X => u (X + h)) := by
  obtain ⟨ut, ux, uxx, hW, hineq⟩ := hu
  refine ⟨fun X => ut (X + h), fun i X => ux i (X + h), fun i j X => uxx i j (X + h),
    isW21pSobolev_comp_add_right hQ h hW, ?_⟩
  exact (measurePreserving_add_right_restrict hQ h).quasiMeasurePreserving.ae hineq

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
