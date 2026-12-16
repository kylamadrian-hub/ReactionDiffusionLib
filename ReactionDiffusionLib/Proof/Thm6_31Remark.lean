/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Thm6_30
import ReactionDiffusionLib.ObliqueProblem.Internal.Remark631.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseBridge.Main
import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Unconditional

/-!
# Provider of Gilbarg–Trudinger, remark after Theorem 6.31

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_31_remark`; it exports
`ReactionDiffusionLib.Proof.gt_thm_6_31_remark` with exactly the type of that statement.

The proof applies `ReactionDiffusionLib.ObliqueProblem.Remark631.gt_thm_6_31_remark_of_base`
(the Fredholm alternative for `(L, N) = (L - μ, N) + μ (u ↦ (u, 0))`, with the compact embedding
`C^{2,α}(Ω̄) → C^α(Ω̄)` and the uniqueness lemma) to Theorem 6.30,
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_30`, and to the base problem
`ReactionDiffusionLib.ObliqueProblem.BaseBridge.thm631BaseProblem_of_normalLift`, applied to the
normal lift `ReactionDiffusionLib.ObliqueProblem.BaseProblem.normalLiftStatement`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

/-- Gilbarg–Trudinger, remark after Theorem 6.31 (provider). -/
theorem gt_thm_6_31_remark
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩconn : IsPreconnected Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ f φ : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, ∃ K : ℝ≥0, (∀ x ∈ Ω, |a x i j| ≤ K) ∧ HolderOnWith K α (fun x ↦ a x i j) Ω)
    (hb : ∀ i, ∃ K : ℝ≥0, (∀ x ∈ Ω, |b x i| ≤ K) ∧ HolderOnWith K α (fun x ↦ b x i) Ω)
    (hc : ∃ K : ℝ≥0, (∀ x ∈ Ω, |c x| ≤ K) ∧ HolderOnWith K α c Ω)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (hβ : ∃ (β' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      EqOn β' β (frontier Ω) ∧ ContinuousOn β' (closure Ω) ∧ ContDiffOn ℝ 1 β' Ω ∧
        (∀ x ∈ Ω, ‖β' x‖ ≤ K ∧ ‖fderiv ℝ β' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ β') Ω)
    (hγ : ∃ (γ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn γ' γ (frontier Ω) ∧ ContinuousOn γ' (closure Ω) ∧ ContDiffOn ℝ 1 γ' Ω ∧
        (∀ x ∈ Ω, |γ' x| ≤ K ∧ ‖fderiv ℝ γ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ γ') Ω)
    (hobl : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0)
    (hγ_sign : ∀ z ∈ frontier Ω, 0 ≤ γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hnondeg : (∃ x ∈ Ω, c x ≠ 0) ∨ (∃ z ∈ frontier Ω, γ z ≠ 0))
    (hf : ∃ K : ℝ≥0, (∀ x ∈ Ω, |f x| ≤ K) ∧ HolderOnWith K α f Ω)
    (hφ : ∃ (φ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn φ' φ (frontier Ω) ∧ ContinuousOn φ' (closure Ω) ∧ ContDiffOn ℝ 1 φ' Ω ∧
        (∀ x ∈ Ω, |φ' x| ≤ K ∧ ‖fderiv ℝ φ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ φ') Ω) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
        (∃ M_u : ℝ, ∀ x ∈ Ω, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
        (∀ x ∈ Ω, nonDivergenceOp a b c u x = f x) ∧
        (∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = φ z)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
        (∀ x ∈ Ω, nonDivergenceOp a b c v x = f x) →
        (∀ z ∈ frontier Ω, γ z * v z + Dv z (β z) = φ z) →
        EqOn v u (closure Ω) :=
  ReactionDiffusionLib.ObliqueProblem.Remark631.gt_thm_6_31_remark_of_base
    ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_30
    (ReactionDiffusionLib.ObliqueProblem.BaseBridge.thm631BaseProblem_of_normalLift
      ReactionDiffusionLib.ObliqueProblem.BaseProblem.normalLiftStatement)
    hn hα hα1 hΩ hΩconn hlam hell ha hb hc hc_nonpos hβ hγ hobl hγ_sign hnondeg hf hφ

end ReactionDiffusionLib.Proof
