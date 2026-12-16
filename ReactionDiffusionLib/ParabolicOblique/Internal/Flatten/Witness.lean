/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Cover

/-!
# Non-vacuity of the flattening layer

The hypotheses of the flattening results are satisfiable: for the unit ball of `ℝ^d`
(`TauCeti.PDE.isC11Domain_ball`) and the boundary point `e_0`, `exists_flat_chart` applies
(`exists_flat_chart_ball`), and the boundary has a finite cover by flattening neighbourhoods
(`exists_flat_cover_ball`, through `exists_flatten_parabolicCyl`).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open Metric Set
open scoped ENNReal

variable {d : ℕ}

theorem single_mem_frontier_ball (hd : 0 < d) :
    EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈
      frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right, PiLp.norm_single]
  simp

/-- The unit ball has a global flattening chart at `e_0`. -/
theorem exists_flat_chart_ball (hd : 0 < d) :
    ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
      (K L : NNReal) (M : ℝ) (y₀ : Fin d → ℝ) (r : ℝ) (W : Set (EuclideanSpace ℝ (Fin d))),
      0 < r ∧ (∀ y, HasFDerivAt Ψ (DΨ y) y) ∧ LipschitzWith K DΨ ∧ (∀ y, ‖DΨ y‖ ≤ M) ∧
      AntilipschitzWith L Ψ ∧
      WithLp.toLp 2 (Ψ y₀) = EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∧
      (∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↔
        0 < y ⟨0, hd⟩) ∧
      IsOpen W ∧ EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ W ∧
      ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4) :=
  exists_flat_chart hd (TauCeti.PDE.isC11Domain_ball hd 0 one_pos)
    (single_mem_frontier_ball hd)

/-- The boundary of the unit ball has a finite flattening cover (`p = 2`). -/
theorem exists_flat_cover_ball (hd : 0 < d) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) →
        Set (EuclideanSpace ℝ (Fin d))),
      (∀ x ∈ s, x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧ IsOpen (W x) ∧
        Bornology.IsBounded (W x) ∧ IsFlatNbhd 2 hd (ball 0 1) (W x)) ∧
      frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ⊆ ⋃ x ∈ s, W x :=
  exists_finite_flat_cover (by norm_num) (by norm_num) hd
    (TauCeti.PDE.isC11Domain_ball hd 0 one_pos)

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
