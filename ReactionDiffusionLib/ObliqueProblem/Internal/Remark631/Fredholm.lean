/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The Fredholm alternative for compact perturbations of isomorphisms

If `A : X → Y` is a bijective bounded linear map between Banach spaces and `J : X → Y` is a
compact operator, then `A + J` is onto as soon as it is one-to-one. This is the form of the
Riesz–Schauder theory used in Gilbarg–Trudinger's proof of Theorem 6.15 (p. 107) and in the
remark after Theorem 6.31 (p. 130): writing `A + J = A (1 + A⁻¹ J)` with `A⁻¹ J` compact, it is
Mathlib's `IsCompactOperator.hasEigenvalue_or_mem_resolventSet` at the eigenvalue `-1`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Remark631.surjective_add_of_injective`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Remark631

open Module End

/-- **Fredholm alternative.** A one-to-one compact perturbation `A + J` of a bijective bounded
linear map `A` between Banach spaces is onto. -/
theorem surjective_add_of_injective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A J : X →L[ℝ] Y} (hA : Function.Bijective A) (hJ : IsCompactOperator J)
    (hinj : Function.Injective (A + J)) : Function.Surjective (A + J) := by
  let e : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.2 hA.1) (LinearMap.range_eq_top.2 hA.2)
  have he : ∀ x, e x = A x := fun _ ↦ rfl
  let K : X →L[ℝ] X := (e.symm : Y →L[ℝ] X).comp J
  have hK : IsCompactOperator K := hJ.clm_comp (e.symm : Y →L[ℝ] X)
  have hdec : ∀ x, (A + J) x = A (x + K x) := fun x ↦ by
    rw [_root_.add_apply, map_add, ← he (K x)]
    simp [K]
  have hne : ¬ HasEigenvalue (K : End ℝ X) (-1) := fun h ↦ by
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    refine hx.2 (hinj ?_)
    have h1 : K x = -x := by simpa using hx.apply_eq_smul
    rw [hdec, h1, add_neg_cancel, map_zero, map_zero]
  rcases hK.hasEigenvalue_or_mem_resolventSet (μ := (-1 : ℝ)) (by norm_num) with h | h
  · exact absurd h hne
  rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at h
  intro y
  obtain ⟨x, hx⟩ := h.2 (-e.symm y)
  refine ⟨x, ?_⟩
  have hx' : x + K x = e.symm y := by
    have : -x - K x = -e.symm y := by simpa [Algebra.algebraMap_eq_smul_one] using hx
    linear_combination (norm := module) -this
  rw [hdec, hx', ← he, e.apply_symm_apply]

end ReactionDiffusionLib.ObliqueProblem.Remark631
