/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import Mathlib.Order.Filter.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.BoundaryPoint

/-!
# Provider of Lam–Lou, Theorem 1.1.7

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_7`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_1_1_7` with exactly the type of that statement.

Proof: the coefficients are bounded on the compact set `P̄_R`; then
`Internal.Ch01Hopf.boundary_point_lemma` (Gaussian barrier on a smaller paraboloid tangent at
`X₁`, after G. M. Lieberman, *Second Order Parabolic Differential Equations*, 1996, Lemma 2.8,
with the growth lemma for the top points of `P̄_R`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.7, pp. 7–8.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology Metric ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

/-- **Lam–Lou, Theorem 1.1.7** (provider). -/
theorem lamlou_thm_1_1_7 {N : ℕ} {R : ℝ} (hR : 0 < R) (y : EuclideanSpace ℝ (Fin N)) (s : ℝ)
    {P : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hP : P = {X | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s})
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha : ContinuousOn a (closure P))
    (hb : ContinuousOn b (closure P))
    (hc : ContinuousOn c (closure P))
    (hell : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ X ∈ P,
      ∀ ξ : EuclideanSpace ℝ (Fin N), lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu_cont : ContinuousOn u (closure P))
    (hu : IsParabolicGenSubsolution P a b c (fun _ _ _ => 0) u)
    (x₁ : EuclideanSpace ℝ (Fin N)) (hx₁ : ‖x₁ - y‖ = R)
    (hmax : ∀ X ∈ P, u X < u (x₁, s))
    (hcu : ∀ X ∈ P, c X * u (x₁, s) ≤ 0)
    (β : EuclideanSpace ℝ (Fin N)) (hβ : 0 < inner ℝ β (x₁ - y)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), δ ≤ (u (x₁, s) - u (x₁ - h • β, s)) / h := by
  subst hP
  obtain ⟨lam0, hlam0, hell⟩ := hell
  set P := {X : EuclideanSpace ℝ (Fin N) × ℝ | ‖X.1 - y‖ ^ 2 + (s - X.2) < R ^ 2 ∧ X.2 < s}
  have hsub : P ⊆ closedBall y R ×ˢ Icc (s - R ^ 2) s := by
    intro X hX
    have h1 : ‖X.1 - y‖ ^ 2 < R ^ 2 := by nlinarith [hX.1, hX.2]
    refine ⟨?_, ?_, hX.2.le⟩
    · rw [mem_closedBall, dist_eq_norm]
      exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 h1).le
    · nlinarith [sq_nonneg ‖X.1 - y‖, hX.1]
  have hclc : IsCompact (closure P) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (isClosed_closedBall.prod isClosed_Icc))
  obtain ⟨Λ, Λ₁, Λ₂, hΛ₁, hΛ₂, hbd⟩ := exists_coeff_bounds hclc ha hb hc
  exact boundary_point_lemma hR y s hlam0 hΛ₁ hΛ₂ hell
    (fun X hX => (hbd X (subset_closure hX)).1) (fun X hX => (hbd X (subset_closure hX)).2.1)
    (fun X hX => (hbd X (subset_closure hX)).2.2) hu_cont hu x₁ hx₁ hmax hcu β hβ

end ReactionDiffusionLib.Proof

end
