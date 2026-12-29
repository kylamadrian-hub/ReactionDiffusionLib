/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.TraceKrylov
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WeakToStrong
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# From the `W̊^{0,1}_q` boundary condition to the classical one (internal)

Glue for item MI-1(b) of the Ch. 2–3 plan. A solution of the sealed oblique parabolic problem
satisfies `B u − g ∈ W̊^{0,1}_q` with Krylov's (weak) derivatives `ux`; Lam–Lou's classical
boundary condition uses a gradient `Du` continuous up to `∂Ω` (Definition 1.1.1(2)). This file
provides:

* `ae_eq_of_comp_toTimeFirst`: a.e. equality transports back from space-first to time-first
  coordinates;
* `weak_ae_eq_classical`: a weak spatial derivative agrees a.e. with a continuous classical one;
* `eqOn_lateral_zero_of_ae_eq`: if `B u − g ∈ W̊^{0,1}_q` (`q > N + 1`) agrees a.e. with a function
  `h̃` continuous on `Ω̄ × (0, T)` (e.g. `B u − g` written with the classical `Du`), then `h̃ = 0`
  on `∂Ω × (0, T)`.

## Main statements

* `weak_ae_eq_classical`
* `eqOn_lateral_zero_of_ae_eq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **A.e. equality transports back to time-first coordinates.** If
`f ∘ toTimeFirst = f' ∘ toTimeFirst` a.e. on `toTimeFirst ⁻¹' Q`, then `f = f'` a.e. on `Q`. -/
theorem ae_eq_of_comp_toTimeFirst {Q : Set (ℝ × (Fin n → ℝ))} (hQ : MeasurableSet Q)
    {f f' : ℝ × (Fin n → ℝ) → ℂ}
    (h : f ∘ toTimeFirst =ᵐ[volume.restrict (toTimeFirst ⁻¹' Q)] f' ∘ toTimeFirst) :
    f =ᵐ[volume.restrict Q] f' := by
  have hpre : Bounded.toSpaceFirst ⁻¹' (toTimeFirst ⁻¹' Q) = Q := by
    ext z; simp [Bounded.toSpaceFirst, toTimeFirst]
  have hmp := (Bounded.measurePreserving_toSpaceFirst (n := n)).restrict_preimage
    (hQ.preimage continuous_toTimeFirst.measurable)
  rw [hpre] at hmp
  have := hmp.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [this] with z hz
  simpa [Bounded.toSpaceFirst, toTimeFirst] using hz

/-- **Weak = classical spatial derivative.** On an open set `U ⊆ ℝ^N × ℝ`, if `ux` is a weak
derivative of `U ↦ (w : ℂ)` in the direction `(e_i, 0)` and `w(·, t)` has the derivative `Dw X`
at every point of `U`, with `Dw` continuous on `U`, then `ux = Dw · e_i` a.e. on `U`. -/
theorem weak_ae_eq_classical {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n) × ℝ)}
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {Dw : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {ux : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} (i : Fin n)
    (hW : HasWeakLineDerivOn volume U (fun X => (w X : ℂ)) ux (EuclideanSpace.single i 1, 0))
    (hDc : ContinuousOn Dw U)
    (hDd : ∀ X ∈ (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      HasFDerivAt (fun y => w (y, X.2)) (Dw X) X.1) :
    ux =ᵐ[volume.restrict U] fun X => ((Dw X (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
  have hc : ContinuousOn (fun X => ((Dw X (EuclideanSpace.single i 1) : ℝ) : ℂ)) U :=
    Complex.continuous_ofReal.comp_continuousOn (hDc.clm_apply continuousOn_const)
  have hline : ∀ X ∈ (U : Set (EuclideanSpace ℝ (Fin n) × ℝ)), HasLineDerivAt ℝ
      (fun X => (w X : ℂ)) ((Dw X (EuclideanSpace.single i 1) : ℝ) : ℂ) X
      (EuclideanSpace.single i 1, 0) := by
    intro X hX
    have h1 := ((hDd X hX).hasLineDerivAt (EuclideanSpace.single i 1)).ofReal_comp
    unfold HasLineDerivAt at h1 ⊢
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Prod.smul_mk, smul_zero]
    congr 2
    exact Prod.ext rfl (add_zero _)
  have hweak := hasWeakLineDerivOn_of_hasLineDerivAt hW.locallyIntegrableOn
    (hc.locallyIntegrableOn U.isOpen.measurableSet) hline
  exact hW.ae_eq hweak

/-- **The boundary condition holds for a continuous representative** (`C^{2,α}` domains).
If `h ∈ W̊^{0,1}_q((0, T) × Ω)`, `N + 1 < q < ∞`, and `h ∘ toTimeFirst = h̃` a.e. on
`Ω × (0, T)` for a function `h̃` continuous on `Ω̄ × (0, T)`, then `h̃ = 0` on `∂Ω × (0, T)`. -/
theorem eqOn_lateral_zero_of_ae_eq {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {T : ℝ} {q : ℝ≥0∞} (hqN : (n : ℝ≥0∞) + 1 < q)
    (hqt : q ≠ ∞) {h : ℝ × (Fin n → ℝ) → ℂ}
    (hW : IsW01pZero q (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) h)
    {ht : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hae : h ∘ toTimeFirst =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] ht)
    (hc : ContinuousOn ht (closure Ω ×ˢ Ioo 0 T)) :
    ∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, ht (x, t) = 0 := by
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin n → ℝ) | z.1 < T} with hQdef
  have hQ : MeasurableSet Q := measurableSet_cyl hΩ.isOpen T
  set f : ℝ × (Fin n → ℝ) → ℂ := fun z => ht (WithLp.toLp 2 z.2, z.1) with hf
  have hft : f ∘ toTimeFirst = ht := by funext X; simp [hf, toTimeFirst]
  have hW' : IsW01pZero q Q f := by
    refine hW.congr_ae (ae_eq_of_comp_toTimeFirst hQ ?_)
    rw [hft, preimage_toTimeFirst_cyl]; exact hae
  have key := eqOn_lateral_zero_of_isW01pZero hΩ hqN hqt hW' (by rw [hft]; exact hc)
  intro x hx t htt
  simpa [hf] using key x hx t htt

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
