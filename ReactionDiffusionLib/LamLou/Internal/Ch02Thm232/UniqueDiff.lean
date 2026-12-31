/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Unique differentiability on the closure of a smooth domain (internal)

Lam–Lou, Theorem 2.3.2 assumes `m ∈ C²(Ω̄ × ℝ)`, encoded as `ContDiffOn ℝ 2 m (closure Ω ×ˢ univ)`
on a non-open set. To extract derivatives of `m` up to the boundary we need unique
differentiability of `Ω̄` and `Ω̄ × ℝ`. At a boundary point `z`, the interior ball
`B_R(z + R ν(z)) ⊆ Ω` is convex, has nonempty interior and contains `z` in its closure.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.uniqueDiffOn_closure_smooth`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.uniqueDiffOn_closure_prod_univ`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

open Set Metric TauCeti.PDE

variable {N : ℕ}

/-- The closure of a bounded smooth connected domain is a set of unique differentiability. -/
theorem uniqueDiffOn_closure_smooth {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) : UniqueDiffOn ℝ (closure Ω) := by
  have hΩs := (isSmoothConnectedDomain_iff.1 hΩ).1
  have hΩo : IsOpen Ω := hΩs.isOpen
  intro z hz
  by_cases hzΩ : z ∈ Ω
  · exact uniqueDiffWithinAt_of_mem_nhds
      (Filter.mem_of_superset (hΩo.mem_nhds hzΩ) subset_closure)
  have hzf : z ∈ frontier Ω := ⟨hz, by rwa [hΩo.interior_eq]⟩
  obtain ⟨hν, R, hR, hball⟩ := Internal.exists_ball_subset_of_isSmoothBoundedDomain hΩs hzf
  have hcl : z ∈ closure (ball (z + R • inwardUnitNormal Ω z) R) := by
    rw [closure_ball _ hR.ne', mem_closedBall, dist_eq_norm, sub_add_cancel_left, norm_neg,
      norm_smul, hν, mul_one, Real.norm_of_nonneg hR.le]
  exact (uniqueDiffWithinAt_convex (convex_ball _ _) (by
    rw [isOpen_ball.interior_eq]; exact nonempty_ball.2 hR) hcl).mono
    (hball.trans subset_closure)

/-- `Ω̄ × ℝ` is a set of unique differentiability. -/
theorem uniqueDiffOn_closure_prod_univ {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    UniqueDiffOn ℝ (closure Ω ×ˢ (Set.univ : Set ℝ)) :=
  (uniqueDiffOn_closure_smooth hΩ).prod uniqueDiffOn_univ

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

end
