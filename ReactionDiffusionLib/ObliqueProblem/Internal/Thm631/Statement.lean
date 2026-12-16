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

/-!
# Statements used by the proof of Gilbarg–Trudinger Theorem 6.31 from Theorem 6.30

Text copies, with the leading binders written as `∀ binders,` (binder and conclusion text
copied verbatim by script from the statement files), of the types of

* `Statement630`: the statement `gt_thm_6_30` (Gilbarg–Trudinger, §6.7, Theorem 6.30,
  p. 127);
* `Statement631`: the statement `gt_thm_6_31` (Gilbarg–Trudinger, §6.7, Theorem 6.31,
  p. 128);

and `BaseProblem`, the hypothesis of the conditional proof (solvability of `Δu - μu = f`,
`β₀ · Du = φ`), which is not a statement of the book.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Thm631

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

/-- The statement of Gilbarg–Trudinger Theorem 6.30 (the type of `gt_thm_6_30`). -/
@[expose] def Statement630 : Prop :=
    ∀ {n : ℕ}
      (hn : 0 < n)
      {α : ℝ≥0},
    0 < α →
    α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},
    IsC2AlphaDomain hn Ω α →
    ∀ {lam Lam κ : ℝ},
    0 < lam →
    0 ≤ Lam →
    0 < κ →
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

/-- The statement of Gilbarg–Trudinger Theorem 6.31 (the type of `gt_thm_6_31`). -/
@[expose] def Statement631 : Prop :=
    ∀ {n : ℕ}
      (hn : 0 < n)
      {α : ℝ≥0},
    0 < α →
    α < 1 →
    ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},
    IsC2AlphaDomain hn Ω α →
    ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c γ f φ : EuclideanSpace ℝ (Fin n) → ℝ}
      {lam : ℝ},
    0 < lam →
    (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
    (∀ i j, ∃ K : ℝ≥0, (∀ x ∈ Ω, |a x i j| ≤ K) ∧ HolderOnWith K α (fun x ↦ a x i j) Ω) →
    (∀ i, ∃ K : ℝ≥0, (∀ x ∈ Ω, |b x i| ≤ K) ∧ HolderOnWith K α (fun x ↦ b x i) Ω) →
    (∃ K : ℝ≥0, (∀ x ∈ Ω, |c x| ≤ K) ∧ HolderOnWith K α c Ω) →
    (∀ x ∈ Ω, c x ≤ 0) →
    (∃ (β' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      EqOn β' β (frontier Ω) ∧ ContinuousOn β' (closure Ω) ∧ ContDiffOn ℝ 1 β' Ω ∧
        (∀ x ∈ Ω, ‖β' x‖ ≤ K ∧ ‖fderiv ℝ β' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ β') Ω) →
    (∃ (γ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn γ' γ (frontier Ω) ∧ ContinuousOn γ' (closure Ω) ∧ ContDiffOn ℝ 1 γ' Ω ∧
        (∀ x ∈ Ω, |γ' x| ≤ K ∧ ‖fderiv ℝ γ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ γ') Ω) →
    (∀ z ∈ frontier Ω, 0 < γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) →
    (∃ K : ℝ≥0, (∀ x ∈ Ω, |f x| ≤ K) ∧ HolderOnWith K α f Ω) →
    (∃ (φ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn φ' φ (frontier Ω) ∧ ContinuousOn φ' (closure Ω) ∧ ContDiffOn ℝ 1 φ' Ω ∧
        (∀ x ∈ Ω, |φ' x| ≤ K ∧ ‖fderiv ℝ φ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ φ') Ω) →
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
        EqOn v u (closure Ω)

/-- **The base problem** (hypothesis of the conditional proof of Theorem 6.31; not a statement of
the book). On a `C^{2,α}` domain there is a `C^{1,α}(Ω̄)` field `β₀` with `β₀ · ν > 0` on `∂Ω`
(e.g. an extension of the outward normal) and `μ_B` such that for every `μ ≥ μ_B` the problem
`Δu - μ u = f` in `Ω`, `β₀ · Du = φ` on `∂Ω` has a `C^{2,α}(Ω̄)` solution for all `f ∈ C^α(Ω̄)`
and `φ ∈ C^{1,α}(∂Ω)` (encoded as in `gt_thm_6_31`). `Δu - μ u` is written
`nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) u`. -/
@[expose] def BaseProblem : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) {α : ℝ≥0}, 0 < α → α < 1 →
  ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsC2AlphaDomain hn Ω α →
  ∃ β₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContinuousOn β₀ (closure Ω) ∧ ContDiffOn ℝ 1 β₀ Ω ∧
    (∃ K : ℝ≥0, (∀ x ∈ Ω, ‖β₀ x‖ ≤ K ∧ ‖fderiv ℝ β₀ x‖ ≤ K) ∧
      HolderOnWith K α (fderiv ℝ β₀) Ω) ∧
    (∀ z ∈ frontier Ω, 0 < ⟪β₀ z, -inwardUnitNormal Ω z⟫_ℝ) ∧
    ∃ μB : ℝ, ∀ μ : ℝ, μB ≤ μ → ∀ {f φ : EuclideanSpace ℝ (Fin n) → ℝ},
      (∃ K : ℝ≥0, (∀ x ∈ Ω, |f x| ≤ K) ∧ HolderOnWith K α f Ω) →
      (∃ (φ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
        EqOn φ' φ (frontier Ω) ∧ ContinuousOn φ' (closure Ω) ∧ ContDiffOn ℝ 1 φ' Ω ∧
          (∀ x ∈ Ω, |φ' x| ≤ K ∧ ‖fderiv ℝ φ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ φ') Ω) →
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
        (∃ M_u : ℝ, ∀ x ∈ Ω, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
        (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) u x = f x) ∧
        (∀ z ∈ frontier Ω, Du z (β₀ z) = φ z)

end ReactionDiffusionLib.ObliqueProblem.Thm631
