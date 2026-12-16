/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Package

/-!
# Finite chart cover of the boundary with boundary centres

A variant of `exists_finite_flatPair_cover`: every chart neighbourhood `W_x` of the finite
cover of `∂Ω` contains its centre `x ∈ ∂Ω`, so `W_x ∩ ∂Ω ≠ ∅`
(`exists_finite_flatPair_cover_centre`). The centres come from `exists_isFlatChartPair`,
which puts the given boundary point into its neighbourhood.

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- **Finite cover of `∂Ω` by flattening chart pairs, each containing its boundary centre.** -/
theorem exists_finite_flatPair_cover_centre {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) →
        Set (EuclideanSpace ℝ (Fin d))),
      (∀ x ∈ s, x ∈ frontier Ω ∧ x ∈ W x ∧ IsOpen (W x) ∧ Bornology.IsBounded (W x) ∧
        IsFlatChartPair p hd Ω (W x)) ∧ frontier Ω ⊆ ⋃ x ∈ s, W x := by
  classical
  have hW : ∀ x, ∃ W : Set (EuclideanSpace ℝ (Fin d)), x ∈ frontier Ω → IsOpen W ∧ x ∈ W ∧
      Bornology.IsBounded W ∧ IsFlatChartPair p hd Ω W := by
    intro x
    by_cases hx : x ∈ frontier Ω
    · obtain ⟨W, h⟩ := exists_isFlatChartPair hp1 hp hd hΩ hx
      exact ⟨W, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose W hW using hW
  have hcpt : IsCompact (frontier Ω) := isCompact_of_isClosed_isBounded isClosed_frontier
    (hΩ.isBounded.closure.subset frontier_subset_closure)
  obtain ⟨s, hs⟩ := hcpt.elim_finite_subcover (fun x : frontier Ω => W x)
    (fun x => (hW x x.2).1) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hW x hx).2.1⟩
  refine ⟨s.image Subtype.val, W, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨y.2, (hW y y.2).2.1, (hW y y.2).1, (hW y y.2).2.2.1, (hW y y.2).2.2.2⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨y, Finset.mem_image_of_mem _ hy, hxy⟩

/-- Non-vacuity: the boundary of the unit ball has a nonempty finite cover by flattening
chart pairs with boundary centres (`p = 2`). -/
theorem exists_finite_flatPair_cover_centre_ball (hd : 0 < d) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) →
        Set (EuclideanSpace ℝ (Fin d))),
      s.Nonempty ∧
      (∀ x ∈ s, x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧ x ∈ W x ∧
        IsOpen (W x) ∧ Bornology.IsBounded (W x) ∧
        IsFlatChartPair 2 hd (Metric.ball 0 1) (W x)) ∧
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ⊆ ⋃ x ∈ s, W x := by
  obtain ⟨s, W, hW, hcov⟩ := exists_finite_flatPair_cover_centre (p := 2) (by norm_num)
    (by norm_num) hd (TauCeti.PDE.isC11Domain_ball hd 0 one_pos)
  refine ⟨s, W, ?_, hW, hcov⟩
  obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hcov (single_mem_frontier_ball hd))
  exact ⟨x, hx⟩

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
