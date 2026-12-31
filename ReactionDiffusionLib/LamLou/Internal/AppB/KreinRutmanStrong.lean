/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
public import ReactionDiffusionLib.LamLou.Internal.AppB.ConeBridge

/-!
# Krein–Rutman theorem, strong form: the parts given by PaperLib

For a compact operator `T` on a real Banach space with a solid cone `K` (Lam–Lou,
Definition B.2.1(3)) that is strongly monotone, `T(K \ {0}) ⊂ Int K`, PaperLib's
`ContinuousLinearMap.kreinRutman_stronglyPositive` gives: `r(T) > 0`, `r(T)` is an algebraically
simple eigenvalue with an eigenvector in `Int K`, and it is the only eigenvalue with an
eigenvector in `K \ {0}`. These are assertions 1 and 3 of Lam–Lou, Theorem B.3.2, and
assertion 1 of Theorem 1.3.4.

Assertion 2 of these theorems (a spectral gap `|λ| < r(T) − ε` for the other complex
eigenvalues) is not covered here.

## Main results

* `ReactionDiffusionLib.LamLou.IsSolidCone.isSolidCone`
* `ReactionDiffusionLib.LamLou.isStronglyPositiveOp_of_image_subset`
* `ReactionDiffusionLib.LamLou.kreinRutman_strong_simple`
* `ReactionDiffusionLib.LamLou.kreinRutman_strong_unique_positive`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition B.2.1, Theorems 1.3.4 and B.3.2.
* H. Amann, *Fixed point equations and nonlinear eigenvalue problems in ordered Banach spaces*,
  SIAM Rev. 18 (1976), Theorem 3.2.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A solid cone in the sense of Lam–Lou, Definition B.2.1(3), is a PaperLib solid cone. -/
theorem IsSolidCone.isSolidCone {K : Set X} (hK : IsSolidCone K) : _root_.IsSolidCone K :=
  ⟨hK.1.isProperConvexCone, hK.2⟩

/-- Strong monotonicity in the form of Lam–Lou (`T(K \ {0}) ⊂ Int K`) is PaperLib's strong
positivity. -/
theorem isStronglyPositiveOp_of_image_subset {K : Set X} {T : X →L[ℝ] X}
    (hTK : T '' (K \ {0}) ⊆ interior K) : IsStronglyPositiveOp K T :=
  fun x hx hx0 => hTK ⟨x, ⟨hx, hx0⟩, rfl⟩

/-- **Krein–Rutman, strong form, assertion 1** (Lam–Lou, Theorem 1.3.4(1), and Theorem B.3.2(1)):
on a nontrivial real Banach space, `r(T) > 0`, the eigenspace and the generalized eigenspace of
`r(T)` have dimension one, `r(T)` has an eigenvector in `Int K`, and no other real eigenvalue has
an eigenvector in `K \ {0}`. -/
theorem kreinRutman_strong_simple [CompleteSpace X] [Nontrivial X] {K : Set X}
    (hK : IsSolidCone K) {T : X →L[ℝ] X} (hT : IsCompactOperator T)
    (hTK : T '' (K \ {0}) ⊆ interior K) :
    0 < gelfandRadius T ∧
      Module.finrank ℝ (Module.End.eigenspace (T : X →ₗ[ℝ] X) (gelfandRadius T)) = 1 ∧
      Module.finrank ℝ (Module.End.maxGenEigenspace (T : X →ₗ[ℝ] X) (gelfandRadius T)) = 1 ∧
      (∃ v ∈ interior K, T v = gelfandRadius T • v) ∧
      ∀ lam : ℝ, (∃ w ∈ K \ {0}, T w = lam • w) → lam = gelfandRadius T := by
  obtain ⟨hr, ⟨u, hu, hTu, -, huniq⟩, -, hdim, -, hgdim⟩ :=
    ContinuousLinearMap.kreinRutman_stronglyPositive hK.isSolidCone hT
      (isStronglyPositiveOp_of_image_subset hTK)
  exact ⟨hr, hdim, hgdim, ⟨u, hu, hTu⟩,
    fun lam ⟨w, ⟨hwK, hw0⟩, hTw⟩ => (huniq lam w hwK hw0 hTw).1⟩

/-- **Krein–Rutman, strong form, assertion 3** (Lam–Lou, Theorem B.3.2(3)): a positive real
eigenvalue with an eigenvector in `K \ {0}` equals `r(T)` (on any real Banach space; for
`X = {0}` the hypothesis is void). -/
theorem kreinRutman_strong_unique_positive [CompleteSpace X] {K : Set X}
    (hK : IsSolidCone K) {T : X →L[ℝ] X} (hT : IsCompactOperator T)
    (hTK : T '' (K \ {0}) ⊆ interior K) :
    ∀ lam : ℝ, 0 < lam → (∃ v ∈ K \ {0}, T v = lam • v) → lam = gelfandRadius T := by
  rintro lam - ⟨v, ⟨hvK, hv0⟩, hTv⟩
  have : Nontrivial X := ⟨⟨v, 0, hv0⟩⟩
  exact (kreinRutman_strong_simple hK hT hTK).2.2.2.2 lam ⟨v, ⟨hvK, hv0⟩, hTv⟩

/-- **Krein–Rutman, strong form, assertion 1 of Lam–Lou, Theorem B.3.2**: on a nontrivial real
Banach space, `r(T) > 0` and `r(T)` is a geometrically simple eigenvalue. -/
theorem kreinRutman_strong_geomSimple [CompleteSpace X] [Nontrivial X] {K : Set X}
    (hK : IsSolidCone K) {T : X →L[ℝ] X} (hT : IsCompactOperator T)
    (hTK : T '' (K \ {0}) ⊆ interior K) :
    0 < gelfandRadius T ∧
      Module.End.HasEigenvalue (T : X →ₗ[ℝ] X) (gelfandRadius T) ∧
      Module.finrank ℝ (Module.End.eigenspace (T : X →ₗ[ℝ] X) (gelfandRadius T)) = 1 := by
  obtain ⟨hr, hdim, -⟩ := kreinRutman_strong_simple hK hT hTK
  refine ⟨hr, Module.End.hasEigenvalue_iff.2 fun hbot => ?_, hdim⟩
  rw [hbot, finrank_bot] at hdim
  exact zero_ne_one hdim

/-- Non-vacuity: `[0, ∞)` is a solid cone in `ℝ`, and the identity of `ℝ` (compact, as `ℝ` is
finite dimensional) maps `(0, ∞)` into the interior `(0, ∞)`; so `r(1) = 1` has an eigenvector
in `(0, ∞)` by `kreinRutman_strong_simple`. -/
theorem kreinRutman_strong_simple_one_real :
    ∃ v ∈ interior (Ici (0 : ℝ)), (1 : ℝ →L[ℝ] ℝ) v = gelfandRadius (1 : ℝ →L[ℝ] ℝ) • v := by
  have hK : IsSolidCone (Ici (0 : ℝ)) :=
    ⟨isTotalCone_Ici_zero.1, by rw [interior_Ici]; exact ⟨1, mem_Ioi.2 one_pos⟩⟩
  have hT : IsCompactOperator (1 : ℝ →L[ℝ] ℝ) :=
    (isCompactOperator_id_iff_locallyCompactSpace.2 inferInstance :
      IsCompactOperator (id : ℝ → ℝ))
  have hTK : (1 : ℝ →L[ℝ] ℝ) '' (Ici 0 \ {0}) ⊆ interior (Ici 0) := by
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [interior_Ici]
    exact lt_of_le_of_ne (mem_Ici.1 hx) (Ne.symm hx0)
  exact (kreinRutman_strong_simple hK hT hTK).2.2.2.1

end ReactionDiffusionLib.LamLou
