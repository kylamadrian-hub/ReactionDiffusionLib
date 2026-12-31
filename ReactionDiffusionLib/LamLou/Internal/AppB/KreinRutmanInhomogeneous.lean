/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppB.KreinRutmanStrong
import PaperLib.Analysis.Normed.KreinRutman.ResolventPositivity

/-!
# The inhomogeneous equation `λx − Tx = h` under the strong Krein–Rutman hypotheses

Lam–Lou, Theorem B.3.4. Under the hypotheses of Theorem B.3.2, for `h ∈ K \ {0}`:
1. if `λ > r(T)`, (B.4) has exactly one solution `x`, and `x ∈ Int K`;
2. if `λ ≤ r(T)`, (B.4) has no solution in `K`;
3. if `λ ≥ r(T)`, (B.4) has no solution in `X \ K`.
Here (B.4) is `λx − Tx = h`.

Assertion 1 uses PaperLib's positive resolvent
`ContinuousLinearMap.exists_positive_resolvent_of_gelfandRadius_lt` (Neumann series) and strong
monotonicity; assertions 2 and 3 use the strictly positive dual eigenvector `φ`, `φ ∘ T = r(T) φ`,
of `ContinuousLinearMap.kreinRutman_stronglyPositive`: `φ(λx − Tx) = (λ − r(T)) φ(x)`.

## Main results

* `ReactionDiffusionLib.LamLou.kreinRutman_inhomogeneous`
* `ReactionDiffusionLib.LamLou.kreinRutman_inhomogeneous_one_real` (non-vacuity)

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem B.3.4.
* H. Amann, *Fixed point equations and nonlinear eigenvalue problems in ordered Banach spaces*,
  SIAM Rev. 18 (1976), Theorem 3.2.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The strictly positive dual eigenvector of the strong Krein–Rutman theorem, in the form used
below: on a nontrivial real Banach space, `r(T) > 0` and some `φ` is nonnegative on `K`, strictly
positive on `K \ {0}`, and satisfies `φ (T w) = r(T) φ w`. -/
theorem exists_dual_eigenvector_strong [CompleteSpace X] [Nontrivial X] {K : Set X}
    (hK : IsSolidCone K) {T : X →L[ℝ] X} (hT : IsCompactOperator T)
    (hTK : T '' (K \ {0}) ⊆ interior K) :
    0 < gelfandRadius T ∧ ∃ φ : StrongDual ℝ X, (∀ w ∈ K, 0 ≤ φ w) ∧
      (∀ w ∈ K, w ≠ 0 → 0 < φ w) ∧ ∀ w, φ (T w) = gelfandRadius T * φ w := by
  obtain ⟨hr, -, ⟨φ, hφK, hφpos, hφT⟩, -⟩ :=
    ContinuousLinearMap.kreinRutman_stronglyPositive hK.isSolidCone hT
      (isStronglyPositiveOp_of_image_subset hTK)
  refine ⟨hr, φ, hφK, hφpos, fun w => ?_⟩
  have h := congrArg (fun f : StrongDual ℝ X => f w) hφT
  simpa [ContinuousLinearMap.precomp_apply] using h

/-- **Lam–Lou, Theorem B.3.4**, in the form of the statement: for a compact strongly
monotone operator on a real Banach space with a solid cone, (1) for `λ > r(T)` and
`h ∈ K \ {0}` the equation `λx − Tx = h` has a unique solution and it lies in `Int K`; (2) for
`λ ≤ r(T)` it has no solution in `K`; (3) for `λ ≥ r(T)` it has no solution outside `K`. -/
theorem kreinRutman_inhomogeneous [CompleteSpace X] {K : Set X} (hK : IsSolidCone K)
    {T : X →L[ℝ] X} (hT : IsCompactOperator T) (hTK : T '' (K \ {0}) ⊆ interior K) :
    (∀ lam : ℝ, gelfandRadius T < lam → ∀ h ∈ K \ {0},
      (∃! x : X, lam • x - T x = h) ∧ ∀ x : X, lam • x - T x = h → x ∈ interior K) ∧
    (∀ lam : ℝ, lam ≤ gelfandRadius T → ∀ h ∈ K \ {0}, ∀ x ∈ K, lam • x - T x ≠ h) ∧
    (∀ lam : ℝ, gelfandRadius T ≤ lam → ∀ h ∈ K \ {0}, ∀ x : X, x ∉ K →
      lam • x - T x ≠ h) := by
  have hsp := isStronglyPositiveOp_of_image_subset hTK
  have hpos : MapsTo T K K := hsp.mapsTo hK.isSolidCone.1.zero_mem
  -- assertion 1
  have h1 : ∀ lam : ℝ, gelfandRadius T < lam → ∀ h ∈ K \ {0},
      (∃! x : X, lam • x - T x = h) ∧ ∀ x : X, lam • x - T x = h → x ∈ interior K := by
    intro lam hlam h hh
    have hlam0 : 0 < lam := (gelfandRadius_nonneg T).trans_lt hlam
    obtain ⟨R, hRl, hRr, hRK⟩ :=
      ContinuousLinearMap.exists_positive_resolvent_of_gelfandRadius_lt hK.isSolidCone.1 hpos
        hlam
    have happ : ∀ x : X, (lam • (1 : X →L[ℝ] X) - T) x = lam • x - T x := fun x => by simp
    have hsol : ∀ x : X, lam • x - T x = h → x = R h := by
      intro x hx
      have := congrArg (fun L : X →L[ℝ] X => L x) hRl
      simp only [mul_apply_eq_comp, happ, hx, one_apply_eq_self] at this
      exact this.symm
    have hex : lam • R h - T (R h) = h := by
      have := congrArg (fun L : X →L[ℝ] X => L h) hRr
      simpa only [mul_apply_eq_comp, happ, one_apply_eq_self] using this
    refine ⟨⟨R h, hex, hsol⟩, fun x hx => ?_⟩
    have hxK : x ∈ K := hsol x hx ▸ hRK hh.1
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [smul_zero, map_zero, sub_zero] at hx
      exact hh.2 hx.symm
    have hTx : T x ∈ interior K := hsp x hxK hx0
    have hlx : lam • x = h + T x := by rw [← hx, sub_add_cancel]
    have hlxi : lam • x ∈ interior K := hlx ▸ hK.isSolidCone.add_mem_interior hh.1 hTx
    have := hK.isSolidCone.smul_mem_interior (inv_pos.2 hlam0) hlxi
    rwa [smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul] at this
  refine ⟨h1, ?_, ?_⟩
  · -- assertion 2
    rintro lam hlam h ⟨hhK, hh0⟩ x hxK hx
    have : Nontrivial X := ⟨⟨h, 0, hh0⟩⟩
    obtain ⟨-, φ, hφK, hφpos, hφT⟩ := exists_dual_eigenvector_strong hK hT hTK
    have hφh := hφpos h hhK hh0
    rw [← hx, map_sub, map_smul, hφT, smul_eq_mul, ← sub_mul] at hφh
    nlinarith [hφK x hxK]
  · -- assertion 3
    rintro lam hlam h ⟨hhK, hh0⟩ x hxK hx
    rcases hlam.lt_or_eq with hlt | heq
    · exact hxK (interior_subset ((h1 lam hlt h ⟨hhK, hh0⟩).2 x hx))
    · have : Nontrivial X := ⟨⟨h, 0, hh0⟩⟩
      obtain ⟨-, φ, -, hφpos, hφT⟩ := exists_dual_eigenvector_strong hK hT hTK
      have hφh := hφpos h hhK hh0
      rw [← hx, map_sub, map_smul, hφT, smul_eq_mul, ← heq, sub_self] at hφh
      exact lt_irrefl 0 hφh

/-- Non-vacuity: for the identity of `ℝ` and the solid cone `[0, ∞)`, the equation
`λx − x = h` has a unique solution, in `(0, ∞)`, for `λ > r(1)` and `h > 0`. -/
theorem kreinRutman_inhomogeneous_one_real (lam : ℝ)
    (hlam : gelfandRadius (1 : ℝ →L[ℝ] ℝ) < lam) :
    (∃! x : ℝ, lam • x - (1 : ℝ →L[ℝ] ℝ) x = 1) ∧
      ∀ x : ℝ, lam • x - (1 : ℝ →L[ℝ] ℝ) x = 1 → x ∈ interior (Ici 0) := by
  have hK : IsSolidCone (Ici (0 : ℝ)) :=
    ⟨isTotalCone_Ici_zero.1, by rw [interior_Ici]; exact ⟨1, mem_Ioi.2 one_pos⟩⟩
  have hT : IsCompactOperator (1 : ℝ →L[ℝ] ℝ) :=
    (isCompactOperator_id_iff_locallyCompactSpace.2 inferInstance :
      IsCompactOperator (id : ℝ → ℝ))
  have hTK : (1 : ℝ →L[ℝ] ℝ) '' (Ici 0 \ {0}) ⊆ interior (Ici 0) := by
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [interior_Ici]
    exact lt_of_le_of_ne (mem_Ici.1 hx) (Ne.symm hx0)
  exact (kreinRutman_inhomogeneous hK hT hTK).1 lam hlam 1 ⟨zero_le_one, one_ne_zero⟩

end ReactionDiffusionLib.LamLou
