/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import ReactionDiffusionLib.LamLou.AppB.IsTotalCone

/-!
# Cones of Lam–Lou, Definition B.2.1, and the Krein–Rutman cones of PaperLib

A cone in the sense of Lam–Lou, Definition B.2.1(1) (closed, convex, invariant under
nonnegative scalings, `K ∩ (−K) = {0}`) is a proper convex cone in the sense of PaperLib
(`IsProperConvexCone`: closed, convex, contains `0`, invariant under nonnegative scalings,
pointed), and conversely. The same holds for total cones (Definition B.2.1(2)).

As a consequence, the weak Krein–Rutman theorem of PaperLib
(`ContinuousLinearMap.kreinRutman_totalCone`) gives Lam–Lou, Theorems B.3.1 and 1.3.3 with the
cone and dual-cone notation of the book.

## Main results

* `ReactionDiffusionLib.LamLou.IsCone.isProperConvexCone`
* `ReactionDiffusionLib.LamLou.isCone_iff_isProperConvexCone`
* `ReactionDiffusionLib.LamLou.IsTotalCone.isTotalCone`
* `ReactionDiffusionLib.LamLou.exists_eigenvector_gelfandRadius_of_isTotalCone`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition B.2.1 and Theorem B.3.1.
* M. G. Krein and M. A. Rutman, *Linear operators leaving invariant a cone in a Banach space*,
  Uspekhi Mat. Nauk 3 (1948).
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set
open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A cone in the sense of Lam–Lou, Definition B.2.1(1), is a PaperLib proper convex cone. -/
theorem IsCone.isProperConvexCone {K : Set X} (hK : IsCone K) : IsProperConvexCone K := by
  obtain ⟨⟨hcl, hcv⟩, hsm, hpt⟩ := hK
  have h0 : (0 : X) ∈ K := by
    have : (0 : X) ∈ K ∩ -K := by rw [hpt]; rfl
    exact this.1
  refine ⟨hcl, hcv, h0, fun c hc x hx => hsm c hc (smul_mem_smul_set hx), fun x hx hnx => ?_⟩
  have : x ∈ K ∩ -K := ⟨hx, by simpa using hnx⟩
  rw [hpt] at this
  exact this

/-- A PaperLib proper convex cone is a cone in the sense of Lam–Lou, Definition B.2.1(1). -/
theorem IsCone.of_isProperConvexCone {K : Set X} (hK : IsProperConvexCone K) : IsCone K := by
  obtain ⟨hcl, hcv, h0, hsm, hpt⟩ := hK
  refine ⟨⟨hcl, hcv⟩, ?_, ?_⟩
  · rintro μ hμ _ ⟨x, hx, rfl⟩
    exact hsm μ hμ x hx
  · ext x
    simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff]
    refine ⟨fun h => hpt x h.1 h.2, ?_⟩
    rintro rfl
    simpa using h0

/-- Lam–Lou cones (Definition B.2.1(1)) and PaperLib proper convex cones coincide. -/
theorem isCone_iff_isProperConvexCone {K : Set X} : IsCone K ↔ IsProperConvexCone K :=
  ⟨IsCone.isProperConvexCone, IsCone.of_isProperConvexCone⟩

/-- A total cone in the sense of Lam–Lou, Definition B.2.1(2), is a PaperLib total cone. -/
theorem IsTotalCone.isTotalCone {K : Set X} (hK : IsTotalCone K) : _root_.IsTotalCone K :=
  ⟨hK.1.isProperConvexCone, hK.2⟩

/-- Lam–Lou total cones (Definition B.2.1(2)) and PaperLib total cones coincide. -/
theorem isTotalCone_iff_isTotalCone {K : Set X} : IsTotalCone K ↔ _root_.IsTotalCone K :=
  ⟨IsTotalCone.isTotalCone, fun h => ⟨IsCone.of_isProperConvexCone h.1, h.2⟩⟩

/-- **Weak Krein–Rutman theorem** in the notation of Lam–Lou, Theorem B.3.1: for a compact
operator `T` on a real Banach space leaving a total cone `K` invariant with `r(T) > 0`, there are
`x₀ ∈ K \ {0}` and `f₀ ∈ K* \ {0}` with `T x₀ = r(T) x₀` and `f₀ ∘ T = r(T) f₀`.
This is `ContinuousLinearMap.kreinRutman_totalCone` (PaperLib) after the cone bridge. -/
theorem exists_eigenvector_gelfandRadius_of_isTotalCone [CompleteSpace X] {K : Set X}
    {T : X →L[ℝ] X} (hT : IsCompactOperator T) (hTK : T '' K ⊆ K) (hr : 0 < gelfandRadius T)
    (hK : IsTotalCone K) :
    ∃ x₀ ∈ K \ {0}, ∃ f₀ ∈ {f : StrongDual ℝ X | ∀ x ∈ K, 0 ≤ f x} \ {0},
      T x₀ = gelfandRadius T • x₀ ∧ f₀.comp T = gelfandRadius T • f₀ := by
  obtain ⟨⟨u, huK, hu0, hTu⟩, ⟨φ, hφK, hφ0, hTφ⟩⟩ :=
    ContinuousLinearMap.kreinRutman_totalCone hK.isTotalCone hT (mapsTo_iff_image_subset.2 hTK)
      hr
  exact ⟨u, ⟨huK, hu0⟩, φ, ⟨hφK, hφ0⟩, hTu, hTφ⟩

/-- Non-vacuity: the half-line `[0, ∞)` is a total cone in `ℝ` in the sense of Lam–Lou,
Definition B.2.1(2). -/
theorem isTotalCone_Ici_zero : IsTotalCone (Ici (0 : ℝ)) := by
  refine ⟨IsCone.of_isProperConvexCone ⟨isClosed_Ici, convex_Ici 0, le_refl _,
    fun c hc x hx => mul_nonneg hc hx, fun x hx hnx => le_antisymm (by simpa using hnx) hx⟩, ?_⟩
  have : {z : ℝ | ∃ x ∈ Ici (0 : ℝ), ∃ y ∈ Ici (0 : ℝ), z = x - y} = univ := by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, mem_univ, iff_true]
    exact ⟨max z 0, le_max_right _ _, max (-z) 0, le_max_right _ _, by
      rcases le_total z 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring⟩
  rw [this]
  exact dense_univ

/-- Non-vacuity of `exists_eigenvector_gelfandRadius_of_isTotalCone`: the identity of `ℝ`
leaves `[0, ∞)` invariant, is compact (finite dimension) and has spectral radius `1`. -/
theorem exists_eigenvector_gelfandRadius_one_real :
    ∃ x₀ ∈ Ici (0 : ℝ) \ {0}, ∃ f₀ ∈ {f : StrongDual ℝ ℝ | ∀ x ∈ Ici (0 : ℝ), 0 ≤ f x} \ {0},
      (1 : ℝ →L[ℝ] ℝ) x₀ = gelfandRadius (1 : ℝ →L[ℝ] ℝ) • x₀ ∧
      f₀.comp (1 : ℝ →L[ℝ] ℝ) = gelfandRadius (1 : ℝ →L[ℝ] ℝ) • f₀ :=
  exists_eigenvector_gelfandRadius_of_isTotalCone
    (isCompactOperator_id_iff_locallyCompactSpace.2 inferInstance :
      IsCompactOperator (id : ℝ → ℝ))
    (by simp)
    (by rw [gelfandRadius_one]; exact one_pos) isTotalCone_Ici_zero

end ReactionDiffusionLib.LamLou
