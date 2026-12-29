/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Time-first and space-first coordinates on parabolic cylinders (internal)

The sealed oblique parabolic theory (`ParabolicOblique.parabolic_obliqueRobin_ivp`) works in
Krylov's coordinates `(t, x) ∈ ℝ × (Fin d → ℝ)`, whereas Lam–Lou's strong solutions
(`LamLou.IsParabolicStrongSolution`, Chen's `IsW21pSobolev`) live on `ℝ^N × ℝ` with the Euclidean
norm, space first. This file records the change of coordinates
`toTimeFirst : (x, t) ↦ (t, x)` and its basic properties: it preserves Lebesgue measure, maps the
open cylinder `Ω × (0, T)` onto Krylov's `parabolicCyl Ω 0 ∩ {t < T}`, transports `L_p` norms, and
turns Krylov's coordinate derivatives (`Function.update`) into line derivatives.

## Main statements

* `toTimeFirst`, `measurePreserving_toTimeFirst`, `preimage_toTimeFirst_cyl`
* `memLp_comp_toTimeFirst`, `eLpNorm_comp_toTimeFirst`
* `hasLineDerivAt_time_of_hasDerivAt`, `hasLineDerivAt_space_of_hasDerivAt`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {n : ℕ}

/-- `(x, t) ↦ (t, x)`: Chen's (Lam–Lou's) space-first coordinates to Krylov's time-first ones. -/
def toTimeFirst (X : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ × (Fin n → ℝ) :=
  (X.2, WithLp.ofLp X.1)

@[simp] theorem toTimeFirst_fst (X : EuclideanSpace ℝ (Fin n) × ℝ) :
    (toTimeFirst X).1 = X.2 := rfl

@[simp] theorem toTimeFirst_snd (X : EuclideanSpace ℝ (Fin n) × ℝ) :
    (toTimeFirst X).2 = WithLp.ofLp X.1 := rfl

theorem continuous_toTimeFirst : Continuous (toTimeFirst (n := n)) :=
  continuous_snd.prodMk ((PiLp.continuous_ofLp 2 _).comp continuous_fst)

/-- `toTimeFirst` preserves Lebesgue measure. -/
theorem measurePreserving_toTimeFirst :
    MeasurePreserving (toTimeFirst (n := n)) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map (WithLp.ofLp (p := 2)) id : EuclideanSpace ℝ (Fin n) × ℝ → (Fin n → ℝ) × ℝ)
      volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving (Prod.swap : (Fin n → ℝ) × ℝ → ℝ × (Fin n → ℝ)) volume volume :=
    Measure.measurePreserving_swap
  exact h2.comp h1

/-- The restricted form of `measurePreserving_toTimeFirst`. -/
theorem measurePreserving_toTimeFirst_restrict {Q : Set (ℝ × (Fin n → ℝ))}
    (hQ : MeasurableSet Q) :
    MeasurePreserving (toTimeFirst (n := n)) (volume.restrict (toTimeFirst ⁻¹' Q))
      (volume.restrict Q) :=
  measurePreserving_toTimeFirst.restrict_preimage hQ

/-- Krylov's cylinder `(0, T) × Ω` in space-first coordinates is `Ω × (0, T)`. -/
theorem preimage_toTimeFirst_cyl (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    toTimeFirst ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) = Ω ×ˢ Ioo 0 T := by
  ext X
  simp only [parabolicCyl, halfSpace, mem_preimage, mem_inter_iff, mem_ofPred_eq,
    toTimeFirst_fst, toTimeFirst_snd, WithLp.toLp_ofLp, mem_prod, mem_Ioo]
  rw [show ((0 : ℝ) : WithBot ℝ) < (X.2 : WithBot ℝ) ↔ 0 < X.2 from WithBot.coe_lt_coe]
  tauto

theorem measurableSet_cyl {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (T : ℝ) :
    MeasurableSet (parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin n → ℝ) | z.1 < T}) := by
  have : parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin n → ℝ) | z.1 < T} =
      {z | 0 < z.1 ∧ z.1 < T} ∩ (fun z : ℝ × (Fin n → ℝ) => WithLp.toLp 2 z.2) ⁻¹' Ω := by
    ext z
    simp only [parabolicCyl, halfSpace, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    rw [show ((0 : ℝ) : WithBot ℝ) < (z.1 : WithBot ℝ) ↔ 0 < z.1 from WithBot.coe_lt_coe]
    tauto
  rw [this]
  refine MeasurableSet.inter ?_ (hΩ.measurableSet.preimage ?_)
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  · exact ((PiLp.continuous_toLp 2 _).comp continuous_snd).measurable

/-- `L_p` membership transports to space-first coordinates. -/
theorem memLp_comp_toTimeFirst {Q : Set (ℝ × (Fin n → ℝ))} (hQ : MeasurableSet Q)
    {p : ℝ≥0∞} {f : ℝ × (Fin n → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) :
    MemLp (f ∘ toTimeFirst) p (volume.restrict (toTimeFirst ⁻¹' Q)) :=
  hf.comp_measurePreserving (measurePreserving_toTimeFirst_restrict hQ)

/-- `L_p` norms transport to space-first coordinates. -/
theorem eLpNorm_comp_toTimeFirst {Q : Set (ℝ × (Fin n → ℝ))} (hQ : MeasurableSet Q)
    {p : ℝ≥0∞} {f : ℝ × (Fin n → ℝ) → ℂ} (hf : AEStronglyMeasurable f (volume.restrict Q)) :
    eLpNorm (f ∘ toTimeFirst) p (volume.restrict (toTimeFirst ⁻¹' Q)) =
      eLpNorm f p (volume.restrict Q) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_toTimeFirst_restrict hQ)

/-- Krylov's time derivative is the line derivative in the direction `(0, 1)`. -/
theorem hasLineDerivAt_time_of_hasDerivAt {v : ℝ × (Fin n → ℝ) → ℂ} {v' : ℂ}
    {X : EuclideanSpace ℝ (Fin n) × ℝ}
    (h : HasDerivAt (fun s : ℝ => v (s, (toTimeFirst X).2)) v' (toTimeFirst X).1) :
    HasLineDerivAt ℝ (v ∘ toTimeFirst) v' X (0, 1) := by
  have h' := HasDerivAt.comp_const_add X.2 0 (by simpa using h)
  refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_) :)
  simp [toTimeFirst, add_comm]

/-- Krylov's spatial derivative `D_i` is the line derivative in the direction `(e_i, 0)`. -/
theorem hasLineDerivAt_space_of_hasDerivAt {v : ℝ × (Fin n → ℝ) → ℂ} {v' : ℂ}
    {X : EuclideanSpace ℝ (Fin n) × ℝ} (i : Fin n)
    (h : HasDerivAt (fun s : ℝ => v ((toTimeFirst X).1,
      Function.update (toTimeFirst X).2 i s)) v' ((toTimeFirst X).2 i)) :
    HasLineDerivAt ℝ (v ∘ toTimeFirst) v' X (EuclideanSpace.single i 1, 0) := by
  have h' := HasDerivAt.comp_const_add (X.1 i) 0 (by simpa using h)
  refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_) :)
  simp only [Function.comp_apply, toTimeFirst, Prod.smul_mk, smul_zero]
  refine congrArg v (Prod.ext (by simp) (funext fun j => ?_))
  by_cases hj : j = i
  · subst hj; simp [add_comm]
  · simp [hj]

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
