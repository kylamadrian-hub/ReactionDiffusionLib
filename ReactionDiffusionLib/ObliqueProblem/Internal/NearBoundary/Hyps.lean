/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Hypotheses of the Schauder estimate near a boundary portion

`NearBoundary.Hyps` bundles the hypotheses on the data `a, b, β, c, γ, u, φ, Du, M₀, Mφ, Mf` of
the Schauder estimate near a `C^{2,α}` boundary portion `T` of `Ω` for the oblique derivative
problem, in the order and form of the statement
`ReactionDiffusionLib.ObliqueProblem.schauder_estimate_near_boundary_portion`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.NearBoundary

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

/-- The hypotheses on the data of the Schauder estimate near a boundary portion `T` of `Ω`. -/
structure Hyps {n : ℕ} (Ω T : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0)
    (lam Lam M_coeff κ : ℝ)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c γ u φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (M₀ Mφ Mf : ℝ) :
    Prop where
  hell : UniformlyEllipticOn Ω a lam Lam
  ha : ∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
    HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω
  hb : (∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω
  hc : (∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω
  hβc : ContinuousOn β (Ω ∪ T)
  hβ1 : ContDiffOn ℝ 1 β Ω
  hβb : ∀ x ∈ Ω, ‖β x‖ ≤ M_coeff ∧ ‖fderiv ℝ β x‖ ≤ M_coeff
  hβh : HolderOnWith M_coeff.toNNReal α (fderiv ℝ β) Ω
  hγc : ContinuousOn γ (Ω ∪ T)
  hγ1 : ContDiffOn ℝ 1 γ Ω
  hγb : ∀ x ∈ Ω, |γ x| ≤ M_coeff ∧ ‖fderiv ℝ γ x‖ ≤ M_coeff
  hγh : HolderOnWith M_coeff.toNNReal α (fderiv ℝ γ) Ω
  hobl : ∀ z ∈ T, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|
  hM₀ : 0 ≤ M₀
  hMφ : 0 ≤ Mφ
  hMf : 0 ≤ Mf
  huc : ContinuousOn u (Ω ∪ T)
  hu2 : ContDiffOn ℝ 2 u Ω
  huh : ∀ K ⊆ Ω ∪ T, IsCompact K →
    ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (K ∩ Ω)
  hDuc : ContinuousOn Du (Ω ∪ T)
  hDu : EqOn Du (fderiv ℝ u) Ω
  hu0 : ∀ x ∈ Ω, |u x| ≤ M₀
  hφc : ContinuousOn φ (Ω ∪ T)
  hφ1 : ContDiffOn ℝ 1 φ Ω
  hφb : ∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ
  hφh : HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω
  hbc : ∀ z ∈ T, Du z (β z) + γ z * u z = φ z
  hf0 : ∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf
  hfh : HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω

end ReactionDiffusionLib.ObliqueProblem.NearBoundary
