/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Thm6_30
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseBridge.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Unconditional
import ReactionDiffusionLib.ObliqueProblem.Internal.LargeShiftExistence.Main

/-!
# Provider of the unique solvability of the oblique derivative problem for a large shift

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift`; it exports
`ReactionDiffusionLib.Proof.exists_unique_of_large_shift` with exactly the type of that
statement (binder and conclusion text copied by script from the statement file).

The proof applies
`ReactionDiffusionLib.ObliqueProblem.LargeShiftExistence.exists_unique_of_large_shift_of_base`
to Gilbarg–Trudinger Theorem 6.30,
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_30`, and to the base problem
`ReactionDiffusionLib.ObliqueProblem.BaseBridge.thm631BaseProblem_of_normalLift`
with the normal lift `ReactionDiffusionLib.ObliqueProblem.BaseProblem.normalLiftStatement`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

/-- Unique `C^{2,α}` solvability of the oblique derivative problem for a large shift
(provider). -/
theorem exists_unique_of_large_shift
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff)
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
            EqOn v u (closure Ω) :=
  ObliqueProblem.LargeShiftExistence.exists_unique_of_large_shift_of_base
    GilbargTrudinger.gt_thm_6_30
    (ObliqueProblem.BaseBridge.thm631BaseProblem_of_normalLift
      ObliqueProblem.BaseProblem.normalLiftStatement)
    hn hα hα1 hΩ hlam hlamLam hM hκ

end ReactionDiffusionLib.Proof
