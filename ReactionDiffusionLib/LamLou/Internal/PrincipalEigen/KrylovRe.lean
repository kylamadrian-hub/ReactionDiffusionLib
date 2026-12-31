/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pSobolevOn
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovToGT
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Real parts and exponents in Krylov's Sobolev classes

Helper lemmas for the resolvent of Lam–Lou, proof of Theorem 1.3.6 (p. 16), built on the
oblique `W^{2,p}` solver `EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier`, whose classes
(`IsW2pSobolevOn`, `IsW1pZeroOn`, Krylov, Definitions 1.3.1–1.3.2 and 8.1.1) are complex:
* the real part (as a complex function) of a member is a member, with the real parts of the
  derivatives;
* on a set of finite measure, membership passes to smaller exponents;
* `IsW1pZeroOn` only depends on the a.e. class of the function.

## Main statements

* `isW2pSobolevOn_re`, `IsW2pSobolevOn.mono_exponent`
* `isW1pZeroOn_re`, `IsW1pZeroOn.mono_exponent`
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.EllipticOblique

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {p q : ℝ≥0∞}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `‖Re z − Re w‖ ≤ ‖z − w‖`, real parts taken as complex numbers. -/
theorem norm_ofReal_re_sub_le (z w : ℂ) : ‖((z.re : ℂ) - (w.re : ℂ))‖ ≤ ‖z - w‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-- `eLpNorm` convergence passes to real parts. -/
theorem tendsto_eLpNorm_ofReal_re {μ : Measure E} {v : ℕ → E → ℂ} {u : E → ℂ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hu : AEStronglyMeasurable u μ)
    (h : Tendsto (fun n => eLpNorm (v n - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => ((v n x).re : ℂ)) - fun x => ((u x).re : ℂ)) p μ)
      atTop (𝓝 0) := by
  have hcre : Continuous fun z : ℂ => ((z.re : ℂ)) :=
    Complex.continuous_ofReal.comp Complex.continuous_re
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => eLpNorm_mono ((hcre.comp_aestronglyMeasurable (hv n)).sub
      (hcre.comp_aestronglyMeasurable hu)) fun x => by
        simpa using norm_ofReal_re_sub_le (v n x) (u x)

theorem isBddContExtendsToClosureOn_re {g : E → ℂ} (h : IsBddContExtendsToClosureOn Ω g) :
    IsBddContExtendsToClosureOn Ω (fun x => ((g x).re : ℂ)) := by
  obtain ⟨⟨C, hC⟩, hc, G, hG, hGe⟩ := h
  have hcont : Continuous fun z : ℂ => ((z.re : ℂ)) :=
    Complex.continuous_ofReal.comp Complex.continuous_re
  refine ⟨⟨C, fun x hx => ?_⟩, hcont.comp_continuousOn hc, fun x => ((G x).re : ℂ),
    hcont.comp_continuousOn hG, fun x hx => by simp [hGe hx]⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (hC x hx)

theorem hasDerivAt_ofReal_re_line {v : E → ℂ} {x e : E} {D : ℂ}
    (h : HasDerivAt (fun s : ℝ => v (x + s • e)) D 0) :
    HasDerivAt (fun s : ℝ => ((v (x + s • e)).re : ℂ)) (D.re : ℂ) 0 :=
  HasDerivAt.ofReal_comp (hasDerivAt_re_line h)

theorem isC2BarWitnessOn_re {v : E → ℂ} {vx : Fin d → E → ℂ} {vxx : Fin d → Fin d → E → ℂ}
    (h : IsC2BarWitnessOn Ω v vx vxx) :
    IsC2BarWitnessOn Ω (fun x => ((v x).re : ℂ)) (fun i x => ((vx i x).re : ℂ))
      (fun i j x => ((vxx i j x).re : ℂ)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun i x hx => hasDerivAt_ofReal_re_line (h1 i x hx),
    fun i j x hx => hasDerivAt_ofReal_re_line (h2 i j x hx), isBddContExtendsToClosureOn_re h3,
    fun i => isBddContExtendsToClosureOn_re (h4 i),
    fun i j => isBddContExtendsToClosureOn_re (h5 i j)⟩

/-- The real part of a `W^2_p(Ω)` function is in `W^2_p(Ω)`, with the real parts of the
derivatives. -/
theorem isW2pSobolevOn_re {u : E → ℂ} {Du : Fin d → E → ℂ} {D2u : Fin d → Fin d → E → ℂ}
    (h : IsW2pSobolevOn p Ω u Du D2u) :
    IsW2pSobolevOn p Ω (fun x => ((u x).re : ℂ)) (fun i x => ((Du i x).re : ℂ))
      (fun i j x => ((D2u i j x).re : ℂ)) := by
  obtain ⟨hu, hDu, hD2u, v, vx, vxx, hw, hm, h1, h2, h3⟩ := h
  exact ⟨hu.re.ofReal, fun i => (hDu i).re.ofReal, fun i j => (hD2u i j).re.ofReal,
    fun n x => ((v n x).re : ℂ), fun n i x => ((vx n i x).re : ℂ),
    fun n i j x => ((vxx n i j x).re : ℂ), fun n => isC2BarWitnessOn_re (hw n),
    fun n => ⟨(hm n).1.re.ofReal, fun i => ((hm n).2.1 i).re.ofReal,
      fun i j => ((hm n).2.2 i j).re.ofReal⟩,
    tendsto_eLpNorm_ofReal_re (fun n => (hm n).1.aestronglyMeasurable) hu.aestronglyMeasurable h1,
    fun i => tendsto_eLpNorm_ofReal_re (fun n => ((hm n).2.1 i).aestronglyMeasurable)
      (hDu i).aestronglyMeasurable (h2 i),
    fun i j => tendsto_eLpNorm_ofReal_re (fun n => ((hm n).2.2 i j).aestronglyMeasurable)
      (hD2u i j).aestronglyMeasurable (h3 i j)⟩

/-- `eLpNorm` convergence passes to smaller exponents on a finite measure space. -/
theorem tendsto_eLpNorm_mono_exponent {μ : Measure E} [IsFiniteMeasure μ] (hp : 1 ≤ p)
    (hpq : p ≤ q) (hq : q ≠ ∞) {f : ℕ → E → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n) q μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (by positivity) (ne_top_of_le_ne_top hq hpq)
  have hle : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hexp : 0 ≤ 1 / p.toReal - 1 / q.toReal :=
    sub_nonneg.2 (one_div_le_one_div_of_le hp0 hle)
  have hc : μ univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ univ)
  have h2 := ENNReal.Tendsto.mul_const h (Or.inr hc)
  rw [zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (hf n)

/-- `W^2_q(Ω) ⊆ W^2_p(Ω)` for `1 ≤ p ≤ q < ∞` and `|Ω| < ∞`. -/
theorem IsW2pSobolevOn.mono_exponent (hΩ : volume Ω ≠ ∞) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hq : q ≠ ∞) {u : E → ℂ} {Du : Fin d → E → ℂ} {D2u : Fin d → Fin d → E → ℂ}
    (h : IsW2pSobolevOn q Ω u Du D2u) : IsW2pSobolevOn p Ω u Du D2u := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨hu, hDu, hD2u, v, vx, vxx, hw, hm, h1, h2, h3⟩ := h
  exact ⟨hu.mono_exponent hpq, fun i => (hDu i).mono_exponent hpq,
    fun i j => (hD2u i j).mono_exponent hpq, v, vx, vxx, hw,
    fun n => ⟨(hm n).1.mono_exponent hpq, fun i => ((hm n).2.1 i).mono_exponent hpq,
      fun i j => ((hm n).2.2 i j).mono_exponent hpq⟩,
    tendsto_eLpNorm_mono_exponent hp hpq hq (fun n => ((hm n).1.sub hu).aestronglyMeasurable) h1,
    fun i => tendsto_eLpNorm_mono_exponent hp hpq hq
      (fun n => (((hm n).2.1 i).sub (hDu i)).aestronglyMeasurable) (h2 i),
    fun i j => tendsto_eLpNorm_mono_exponent hp hpq hq
      (fun n => (((hm n).2.2 i j).sub (hD2u i j)).aestronglyMeasurable) (h3 i j)⟩

/-- The real part of a `W̊^1_p(Ω)` function is in `W̊^1_p(Ω)`. -/
theorem isW1pZeroOn_re {h : E → ℂ} (hh : IsW1pZeroOn p Ω h) :
    IsW1pZeroOn p Ω (fun x => ((h x).re : ℂ)) := by
  obtain ⟨hm, Dh, φ, hDh, hφ, h1, h2⟩ := hh
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM with hL
  have hLx : ∀ z, L z = (z.re : ℂ) := fun z => rfl
  have hfd : ∀ n x e, fderiv ℝ (fun y => ((φ n y).re : ℂ)) x e = ((fderiv ℝ (φ n) x e).re : ℂ) :=
    fun n x e => by
      have hd : HasFDerivAt (fun y => L (φ n y)) (L.comp (fderiv ℝ (φ n) x)) x :=
        L.hasFDerivAt.comp x (((hφ n).1.differentiable (by simp)) x).hasFDerivAt
      exact congrArg (fun T : E →L[ℝ] ℂ => T e) hd.fderiv
  refine ⟨hm.re.ofReal, fun i x => ((Dh i x).re : ℂ), fun n x => ((φ n x).re : ℂ),
    fun i => (hDh i).re.ofReal, fun n => ⟨?_, ?_, ?_⟩,
    tendsto_eLpNorm_ofReal_re (fun n => (hφ n).1.continuous.aestronglyMeasurable)
      hm.aestronglyMeasurable h1, fun i => ?_⟩
  · exact L.contDiff.comp (hφ n).1
  · exact (hφ n).2.1.comp_left (g := fun z : ℂ => ((z.re : ℂ))) (by simp)
  · exact (tsupport_comp_subset (g := fun z : ℂ => ((z.re : ℂ))) (by simp) (φ n)).trans
      (hφ n).2.2
  · simp only [hfd]
    exact tendsto_eLpNorm_ofReal_re (v := fun n x => fderiv ℝ (φ n) x _)
      (fun n => (((hφ n).1.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable) (hDh i).aestronglyMeasurable (h2 i)

/-- `W̊^1_q(Ω) ⊆ W̊^1_p(Ω)` for `1 ≤ p ≤ q < ∞` and `|Ω| < ∞`. -/
theorem IsW1pZeroOn.mono_exponent (hΩ : volume Ω ≠ ∞) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hq : q ≠ ∞) {h : E → ℂ} (hh : IsW1pZeroOn q Ω h) : IsW1pZeroOn p Ω h := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  obtain ⟨hm, Dh, φ, hDh, hφ, h1, h2⟩ := hh
  have hφm : ∀ n, AEStronglyMeasurable (φ n) (volume.restrict Ω) := fun n =>
    (hφ n).1.continuous.aestronglyMeasurable
  have hdm : ∀ n i, AEStronglyMeasurable
      (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) (volume.restrict Ω) :=
    fun n i => (((hφ n).1.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
  exact ⟨hm.mono_exponent hpq, Dh, φ, fun i => (hDh i).mono_exponent hpq, hφ,
    tendsto_eLpNorm_mono_exponent hp hpq hq (fun n => (hφm n).sub hm.aestronglyMeasurable) h1,
    fun i => tendsto_eLpNorm_mono_exponent hp hpq hq
      (fun n => (hdm n i).sub (hDh i).aestronglyMeasurable) (h2 i)⟩

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
