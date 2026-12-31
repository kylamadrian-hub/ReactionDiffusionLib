/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Provider of Lam–Lou, Lemma 1.1.8

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_1_1_8`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_1_1_8` with exactly the type of that statement.

Proof: the coefficients are bounded on the compact set `Q̄`; the growth lemma on a general
cylinder (`Internal.Ch01Hopf.growth_lemma`, a comparison with the power barrier of G. M.
Lieberman, *Second Order Parabolic Differential Equations*, 1996, Lemma 2.6) gives
`κ = 2k + 2`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Lemma 1.1.8, p. 8.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Metric ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

/-- **Lam–Lou, Lemma 1.1.8** (provider). -/
theorem lamlou_lem_1_1_8 {N : ℕ} {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hQ : Q = {X | ‖X.1‖ < R ∧ -α * R ^ 2 < X.2 ∧ X.2 < 0})
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha : ContinuousOn a (closure Q))
    (hb : ContinuousOn b (closure Q))
    (hc : ContinuousOn c (closure Q))
    (hell : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ X ∈ Q,
      ∀ ξ : EuclideanSpace ℝ (Fin N), lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Q) →
      (∀ X ∈ Q, 0 ≤ u X) →
      IsParabolicGenSupersolution Q a b c (fun _ _ _ => 0) u →
      ∀ h ε : ℝ, 0 < h → 0 < ε → ε ≤ 1 / 2 →
        (∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ < ε * R → h ≤ u (x, -α * R ^ 2)) →
        ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ < R / 2 → ε ^ κ * h / 2 ≤ u (x, 0) := by
  obtain ⟨lam0, hlam0, hell⟩ := hell
  have hQeq : Q = ball (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Ioo (-α * R ^ 2) 0 := by
    rw [hQ]; ext X; simp
  have hlt : -α * R ^ 2 < 0 := by nlinarith [sq_pos_of_pos hR]
  have hcl : closure Q = closedBall (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Icc (-α * R ^ 2) 0 := by
    rw [hQeq, closure_prod_eq, closure_ball _ hR.ne', closure_Ioo hlt.ne]
  have hclc : IsCompact (closure Q) := by
    rw [hcl]; exact (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨Λ, Λ₁, Λ₂, -, hΛ₂, hbd⟩ := exists_coeff_bounds hclc ha hb hc
  have hQ0 : {X : EuclideanSpace ℝ (Fin N) × ℝ | ‖X.1 - 0‖ < R ∧ 0 - α * R ^ 2 < X.2 ∧ X.2 < 0}
      = Q := by
    rw [hQ]; ext X; simp
  have hQc0 : {X : EuclideanSpace ℝ (Fin N) × ℝ | ‖X.1 - 0‖ ≤ R ∧ 0 - α * R ^ 2 ≤ X.2 ∧ X.2 ≤ 0}
      = closure Q := by
    rw [hcl]; ext X; simp
  obtain ⟨k, hk⟩ := growth_lemma (a := a) (b := b) (c := c) (x₀ := 0) (t₀ := 0) (lam := lam0)
    (Λ := Λ) (Λ₁ := Λ₁) (Λ₂ := Λ₂) hR hα hlam0 hΛ₂
    (by rw [hQ0]; exact hell)
    (by rw [hQ0]; exact fun X hX => (hbd X (subset_closure hX)).1)
    (by rw [hQ0]; exact fun X hX => (hbd X (subset_closure hX)).2.1)
    (by rw [hQ0]; exact fun X hX => (hbd X (subset_closure hX)).2.2)
  refine ⟨((2 * k + 2 : ℕ) : ℝ), by positivity, ?_⟩
  intro u hu_cont hu_nonneg hu h ε hh hε hε2 hbot x hx
  rw [Real.rpow_natCast]
  rw [hQ0, hQc0] at hk
  have := hk u hu_cont hu_nonneg hu h ε hh hε hε2
    (fun x' hx' => by simpa using hbot x' (by simpa using hx')) x (by simpa using hx.le)
  simpa using this

end ReactionDiffusionLib.Proof

end
