/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Statement
import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShiftExistence.Existence
import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.Estimate
import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShift.SupBound
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Weighted

/-!
# Unique solvability for a large shift, from Theorem 6.30 and the base problem

`exists_unique_of_large_shift_of_base` has the type of the statement
`ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift` (binder and conclusion text
copied by script from the statement file), with the statement of Gilbarg–Trudinger Theorem 6.30 and
the base problem as hypotheses. `μ₀` is the largest of the three thresholds of

* existence,
  `ReactionDiffusionLib.ObliqueProblem.LargeShiftExistence.exists_solution_of_large_shift`;
* the `C^{2,α}` estimate,
  `ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_estimate_of_thm_6_30`;
* uniqueness, `ReactionDiffusionLib.ObliqueProblem.LargeShift.exists_eqOn_of_abs_inner`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.LargeShiftExistence.exists_unique_of_large_shift_of_base`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.LargeShiftExistence

open Set TauCeti.PDE Thm631
open scoped NNReal InnerProductSpace

/-- **Unique solvability for a large shift**, assuming Theorem 6.30 and the base problem. -/
theorem exists_unique_of_large_shift_of_base (h630 : Statement630) (hbase : BaseProblem)
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam) (_hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff)
    (hκ : 0 < κ) :
    ∃ μ₀ : ℝ, ∀ μ : ℝ, μ₀ ≤ μ → ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c γ f φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mf Mφ : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        ContinuousOn β (closure Ω) → ContDiffOn ℝ 1 β Ω →
        (∀ x ∈ Ω, ‖β x‖ ≤ M_coeff ∧ ‖fderiv ℝ β x‖ ≤ M_coeff) →
        HolderOnWith M_coeff.toNNReal α (fderiv ℝ β) Ω →
        ContinuousOn γ (closure Ω) → ContDiffOn ℝ 1 γ Ω →
        (∀ x ∈ Ω, |γ x| ≤ M_coeff ∧ ‖fderiv ℝ γ x‖ ≤ M_coeff) →
        HolderOnWith M_coeff.toNNReal α (fderiv ℝ γ) Ω →
        (∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
        0 ≤ Mf → 0 ≤ Mφ →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
        ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
            ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
            (∀ x ∈ Ω, |u x| ≤ C * (Mf + Mφ) ∧ ‖fderiv ℝ u x‖ ≤ C * (Mf + Mφ) ∧
              ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + Mφ)) ∧
            HolderOnWith (C * (Mf + Mφ)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω ∧
            (∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) u x = f x) ∧
            (∀ z ∈ frontier Ω, Du z (β z) + γ z * u z = φ z)) ∧
          ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ)
            (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
            ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
            ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
            (∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) v x = f x) →
            (∀ z ∈ frontier Ω, Dv z (β z) + γ z * v z = φ z) →
            EqOn v u (closure Ω) := by
  obtain ⟨μ₁, hex⟩ := exists_solution_of_large_shift h630 hbase hn hα hα1 hΩ (Lam := Lam) hlam
    hM hκ
  obtain ⟨μ₂, hest⟩ := LargeShift.exists_estimate_of_thm_6_30 h630 hn hα hα1 hΩ (Lam := Lam)
    hlam hM hκ
  obtain ⟨μ₃, huniq⟩ := LargeShift.exists_eqOn_of_abs_inner hΩ hM hκ
  refine ⟨max (max μ₁ μ₂) μ₃, fun μ hμ ↦ ?_⟩
  have hμ₁ : μ₁ ≤ μ := ((le_max_left _ _).trans (le_max_left _ _)).trans hμ
  have hμ₂ : μ₂ ≤ μ := ((le_max_right _ _).trans (le_max_left _ _)).trans hμ
  have hμ₃ : μ₃ ≤ μ := (le_max_right _ _).trans hμ
  obtain ⟨C, hC, hCest⟩ := hest μ hμ₂
  refine ⟨C, hC, ?_⟩
  intro a b β c γ f φ Mf Mφ hell ha hb hc hβc hβ1 hβb hβh hγc hγ1 hγb hγh hobl hMf hMφ
    hf hfh hφc hφ1 hφb hφh
  obtain ⟨u, Du, hu, hu2, hDu, hDuEq, hKu, hLu, hNu⟩ := hex μ hμ₁ hell ha hb hc hβc hβ1 hβb hβh
    hγc hγ1 hγb hγh hobl hMf hMφ hf hfh hφc hφ1 hφb hφh
  obtain ⟨hbd, hH⟩ := hCest hell ha hb hc hβc hβ1 hβb hβh hγc hγ1 hγb hγh hobl hMf hMφ hf hfh
    hφc hφ1 hφb hφh hu hu2 hKu hDu hDuEq hLu hNu
  refine ⟨u, Du, ⟨hu, hu2, hDu, hDuEq, hbd, hH, hLu, hNu⟩, ?_⟩
  intro v Dv hv hv2 hDv hDvEq hLv hNv
  have hpsd : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j := fun x hx ξ ↦ by
    rw [← toQuadraticForm'_eq_sum]
    exact (mul_nonneg hlam.le (sq_nonneg _)).trans (((uniformlyEllipticOn_iff.1 hell).2.2 hx).1 ξ)
  have hγcl := LargeShift.abs_le_of_continuousOn_closure hγc (fun x hx ↦ (hγb x hx).1)
  exact huniq hμ₃ hpsd (fun x hx i j ↦ (ha i j).1 x hx) hb.1
    (fun x hx ↦ (abs_le.1 (hc.1 x hx)).2) (fun z hz ↦ hγcl z (frontier_subset_closure hz)) hobl
    hu hu2 hDu hDuEq hv hv2 hDv hDvEq hLu hNu hLv hNv

end ReactionDiffusionLib.ObliqueProblem.LargeShiftExistence
