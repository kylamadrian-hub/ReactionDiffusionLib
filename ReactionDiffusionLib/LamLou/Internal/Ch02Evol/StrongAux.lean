/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21

/-!
# Auxiliary lemmas on strong solutions and `W̊^{0,1}_p` (internal)

* `IsW01pZero.re`: the real part (as a complex function) of a `W̊^{0,1}_p(Q)` function is in
  `W̊^{0,1}_p(Q)`.
* `strongSol_congr_ae`: strong solutions only depend on the a.e. class of the function.
* `strongSol_restrict`: restriction to a subset of finite measure and a smaller exponent.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

/-- `eLpNorm` convergence passes to real parts (taken as complex numbers). -/
theorem tendsto_eLpNorm_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {v : ℕ → α → ℂ} {u : α → ℂ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hu : AEStronglyMeasurable u μ)
    (h : Tendsto (fun n => eLpNorm (v n - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => ((v n x).re : ℂ)) - fun x => ((u x).re : ℂ)) p μ)
      atTop (𝓝 0) := by
  have hcre : Continuous fun z : ℂ => ((z.re : ℂ)) :=
    Complex.continuous_ofReal.comp Complex.continuous_re
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => eLpNorm_mono ((hcre.comp_aestronglyMeasurable (hv n)).sub
      (hcre.comp_aestronglyMeasurable hu)) fun x => ?_
  simp only [Pi.sub_apply]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-- The real part of a `W̊^{0,1}_p(Q)` function is in `W̊^{0,1}_p(Q)`. -/
theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.re {d : ℕ} {p : ℝ≥0∞}
    {Q : Set (ℝ × (Fin d → ℝ))} {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : ParabolicOblique.IsW01pZero p Q h) :
    ParabolicOblique.IsW01pZero p Q (fun z => ((h z).re : ℂ)) := by
  obtain ⟨hm, Dh, φ, hDh, hφ, h1, h2⟩ := hh
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM with hL
  have hfd : ∀ n z e, fderiv ℝ (fun y => ((φ n y).re : ℂ)) z e =
      ((fderiv ℝ (φ n) z e).re : ℂ) := fun n z e => by
    have hd : HasFDerivAt (fun y => L (φ n y)) (L.comp (fderiv ℝ (φ n) z)) z :=
      L.hasFDerivAt.comp z (((hφ n).1.differentiable (by simp)) z).hasFDerivAt
    exact congrArg (fun T : (ℝ × (Fin d → ℝ)) →L[ℝ] ℂ => T e) hd.fderiv
  refine ⟨hm.re.ofReal, fun i z => ((Dh i z).re : ℂ), fun n z => ((φ n z).re : ℂ),
    fun i => (hDh i).re.ofReal, fun n => ⟨?_, ?_, ?_⟩,
    tendsto_eLpNorm_re (fun n => (hφ n).1.continuous.aestronglyMeasurable)
      hm.aestronglyMeasurable h1, fun i => ?_⟩
  · exact L.contDiff.comp (hφ n).1
  · exact (hφ n).2.1.comp_left (g := fun z : ℂ => ((z.re : ℂ))) (by simp)
  · exact (tsupport_comp_subset (g := fun z : ℂ => ((z.re : ℂ))) (by simp) (φ n)).trans
      (hφ n).2.2
  · simp only [hfd]
    exact tendsto_eLpNorm_re (v := fun n z => fderiv ℝ (φ n) z _)
      (fun n => (((hφ n).1.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable) (hDh i).aestronglyMeasurable (h2 i)

variable {N : ℕ}

/-- Strong solutions only depend on the a.e. class (on `Q`) of the function. -/
theorem strongSol_congr_ae {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c f u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : LamLou.IsParabolicStrongSolution q Q a b c f u)
    (huv : u =ᵐ[volume.restrict Q] v) :
    LamLou.IsParabolicStrongSolution q Q a b c f v := by
  obtain ⟨ut, ux, uxx, ⟨h1, h2, h3, h4, h5, h6, h7⟩, heq⟩ := hu
  have hC : (fun X => (u X : ℂ)) =ᵐ[volume.restrict Q] fun X => (v X : ℂ) :=
    huv.mono fun X hX => by simp [hX]
  have hI : (fun X => (u X : ℂ)) =ᵐ[volume.restrict (interior Q)] fun X => (v X : ℂ) :=
    ae_restrict_of_ae_restrict_of_subset interior_subset hC
  refine ⟨ut, ux, uxx, ⟨h1.ae_eq hC, h2, h3, h4, fun i => (h5 i).congr_ae hI, h6,
    h7.congr_ae hI⟩, ?_⟩
  filter_upwards [heq, huv] with X hX hX'
  rw [← hX']
  exact hX

/-- Restriction of a strong solution to a subset of finite measure, with a smaller exponent. -/
theorem strongSol_restrict {q r : ℝ} {Q Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hQ : Q' ⊆ Q) (hfin : volume Q' ≠ ∞) (hrq : r ≤ q)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : LamLou.IsParabolicStrongSolution q Q a b c f u) :
    LamLou.IsParabolicStrongSolution r Q' a b c f u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu
  have hW' := Ch01KS.isW21pSobolev_mono hQ hW
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hW'
  have : IsFiniteMeasure (volume.restrict Q') := isFiniteMeasure_restrict.2 hfin
  have hle : ENNReal.ofReal r ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hrq
  exact ⟨ut, ux, uxx, ⟨h1.mono_exponent hle, fun i => (h2 i).mono_exponent hle,
    fun i j => (h3 i j).mono_exponent hle, h4.mono_exponent hle, h5, h6, h7⟩,
    ae_restrict_of_ae_restrict_of_subset hQ heq⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
