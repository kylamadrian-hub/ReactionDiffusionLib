/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ExteriorBall
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TraceZero

/-!
# Boundary values of `W̊^1_q` functions on `C^{2,α}` domains

On a `C^{2,α}` domain every boundary point has an interior ball
(`ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain`) and an exterior ball
(`exists_ball_disjoint_of_isC2AlphaDomain`) centred on the normal line, so
`eq_zero_of_isW1pZeroOn_of_balls` applies at every boundary point: a function in `W̊^1_q(Ω)`,
`q > N`, continuous on `Ω̄`, vanishes on `∂Ω`. This turns the boundary condition
`B u − g ∈ W̊^1_q(Ω)` of the oblique solver into the pointwise condition of
`IsObliqueStrongSolution` (Lam–Lou, p. 15).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.eqOn_frontier_zero_of_isW1pZeroOn`
-/

public section

open Set Metric TauCeti.PDE
open scoped ENNReal NNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.EllipticOblique

variable {n : ℕ}

/-- **`W̊^1_q ∩ C(Ω̄)` functions vanish on `∂Ω`** (`Ω` a `C^{2,α}` domain, `N < q < ∞`). -/
theorem eqOn_frontier_zero_of_isW1pZeroOn {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {q : ℝ≥0∞} (hqN : (n : ℝ≥0∞) < q) (hqt : q ≠ ∞)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hW : IsW1pZeroOn q Ω h)
    (hc : ContinuousOn h (closure Ω)) : ∀ x ∈ frontier Ω, h x = 0 := by
  intro x hx
  obtain ⟨hν, R₁, hR₁, hin⟩ := ObliqueProblem.exists_ball_subset_of_isC2AlphaDomain hΩ hx
  obtain ⟨R₂, hR₂, hout⟩ := exists_ball_disjoint_of_isC2AlphaDomain hΩ hx
  set ν := inwardUnitNormal Ω x
  set R := min R₁ R₂ with hR
  have hRpos : 0 < R := lt_min hR₁ hR₂
  have hdist : ∀ R' : ℝ, R ≤ R' → ∀ s : ℝ, s = 1 ∨ s = -1 →
      dist (x + (s * R) • ν) (x + (s * R') • ν) + R ≤ R' := by
    intro R' hRR' s hs
    rw [dist_eq_norm, show x + (s * R) • ν - (x + (s * R') • ν) = (s * (R - R')) • ν by
      rw [mul_sub, sub_smul]; abel, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_mul]
    rcases hs with rfl | rfl <;> simp [abs_of_nonpos (sub_nonpos.mpr hRR')]
  have hin' : ball (x + R • ν) R ⊆ Ω := by
    refine (ball_subset_ball' ?_).trans hin
    rw [add_comm]
    simpa using hdist R₁ (min_le_left _ _) 1 (Or.inl rfl)
  have hout' : ∀ y ∈ ball (x - R • ν) R, y ∉ Ω := by
    intro y hy
    refine hout y (ball_subset_ball' ?_ hy)
    have := hdist R₂ (min_le_right _ _) (-1) (Or.inr rfl)
    rw [add_comm]
    simpa [sub_eq_add_neg, neg_smul] using this
  exact eq_zero_of_isW1pZeroOn_of_balls hΩ.isOpen hqN hqt hW
    ((hc x (frontier_subset_closure hx)).mono subset_closure) hν hRpos hin' hout'

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
