/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

/-!
# The statement of Gilbarg–Trudinger Theorem 6.30 as a proposition

`ReactionDiffusionLib.ObliqueProblem.LargeShift.Thm630Statement` is the type of
`ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_30`, copied verbatim with its leading binders
turned into a `∀`. It is the hypothesis of the conditional results of this folder; the
statement file itself is not imported.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.LargeShift

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

/-- The type of `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_30` (GT Theorem 6.30, the global
estimate (6.77) for the oblique derivative problem), leading binders as a `∀`. -/
@[expose] def Thm630Statement : Prop :=
    ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (_hα : 0 < α) (_hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (_hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam κ : ℝ} (_hlam : 0 < lam) (_hLam : 0 ≤ Lam) (_hκ : 0 < κ),
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c γ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
        {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω) →
        (∀ i, (∀ x ∈ Ω, |b x i| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ b x i) Ω) →
        ((∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω) →
        ContinuousOn β (closure Ω) → ContDiffOn ℝ 1 β Ω →
        (∀ i, (∀ x ∈ Ω, |β x i| ≤ Lam) ∧
          ∀ j, (∀ x ∈ Ω, |fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)| ≤ Lam) ∧
            HolderOnWith Lam.toNNReal α
              (fun x ↦ fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)) Ω) →
        ContinuousOn γ (closure Ω) → ContDiffOn ℝ 1 γ Ω →
        (∀ x ∈ Ω, |γ x| ≤ Lam) →
        (∀ j, (∀ x ∈ Ω, |fderiv ℝ γ x (EuclideanSpace.single j 1)| ≤ Lam) ∧
          HolderOnWith Lam.toNNReal α (fun x ↦ fderiv ℝ γ x (EuclideanSpace.single j 1)) Ω) →
        (∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) →
        ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ) →
        (∀ j, (∀ x ∈ Ω, |fderiv ℝ φ x (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) Ω) →
        (∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = φ z) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ i, ∀ x ∈ Ω, |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ C * (M₀ + Mφ + Mf)) ∧
              HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α
                (fun x ↦ iteratedFDeriv ℝ 2 u x
                  ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) Ω

end ReactionDiffusionLib.ObliqueProblem.LargeShift
