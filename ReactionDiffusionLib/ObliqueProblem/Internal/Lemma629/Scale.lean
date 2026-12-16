/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Derivatives under a dilation `y ↦ ρ y + t`

For `v y = f (ρ y + t)` with `ρ ≠ 0`: `Dv(y) = ρ Df(ρ y + t)` and
`D²v(y)(v₁, v₂) = ρ² D²f(ρ y + t)(v₁, v₂)`, with no regularity assumption on `f` (both sides are
junk values together).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.fderiv_dilate`
* `ReactionDiffusionLib.ObliqueProblem.Lemma629.iteratedFDeriv_two_dilate`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dilate_eq_comp (f : E → ℝ) (t : E) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (fun y ↦ f (ρ • y + t)) =
      (fun z ↦ f (z + t)) ∘ (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 ρ hρ) :
        E ≃L[ℝ] E) := by
  ext y
  simp

/-- **First derivative under a dilation.** -/
theorem fderiv_dilate (f : E → ℝ) (t : E) {ρ : ℝ} (hρ : ρ ≠ 0) (y : E) :
    fderiv ℝ (fun y ↦ f (ρ • y + t)) y = ρ • fderiv ℝ f (ρ • y + t) := by
  rw [dilate_eq_comp f t hρ, ContinuousLinearEquiv.comp_right_fderiv,
    fderiv_comp_add_right]
  ext v
  simp

/-- **Second derivative under a dilation.** -/
theorem iteratedFDeriv_two_dilate (f : E → ℝ) (t : E) {ρ : ℝ} (hρ : ρ ≠ 0) (y v w : E) :
    iteratedFDeriv ℝ 2 (fun y ↦ f (ρ • y + t)) y ![v, w] =
      ρ ^ 2 * iteratedFDeriv ℝ 2 f (ρ • y + t) ![v, w] := by
  rw [dilate_eq_comp f t hρ, ← iteratedFDerivWithin_univ,
    ← Set.preimage_univ (f := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 ρ hρ) :
        E ≃L[ℝ] E)),
    ContinuousLinearEquiv.iteratedFDerivWithin_comp_right _ _ uniqueDiffOn_univ
      (Set.mem_univ _),
    iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_right']
  have h : (fun i ↦ (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 ρ hρ) : E ≃L[ℝ] E)
      (![v, w] i)) = fun i ↦ (fun _ ↦ ρ) i • ![v, w] i := by
    ext i
    simp
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [h, ContinuousMultilinearMap.map_smul_univ]
  simp [sq]

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
