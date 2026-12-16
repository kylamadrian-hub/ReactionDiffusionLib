/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.IsC2AlphaBoundaryPortion
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import ReactionDiffusionLib.GilbargTrudinger.Ch06_Schauder.Lemma6_29
import ReactionDiffusionLib.ObliqueProblem.Internal.NearBoundary.Cover

/-!
# Provider of the Schauder estimate near a `C^{2,α}` boundary portion

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.ObliqueProblem.schauder_estimate_near_boundary_portion`; it exports
`ReactionDiffusionLib.Proof.schauder_estimate_near_boundary_portion` with exactly the type of
that statement.

The proof applies `ReactionDiffusionLib.ObliqueProblem.NearBoundary.exists_estimate_of_isCompact`
(charts of the boundary portion, Lemma 6.29 in each chart and on interior balls, and a finite
covering of the compact set `closure Ω'`) to Lemma 6.29,
`ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_29`.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal InnerProductSpace

/-- The Schauder estimate near a `C^{2,α}` boundary portion (provider). -/
theorem schauder_estimate_near_boundary_portion
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω T Ω' : Set (EuclideanSpace ℝ (Fin n))} (hT : IsC2AlphaBoundaryPortion hn Ω T α)
    (hΩ'Ω : Ω' ⊆ Ω) (hΩ'cpt : IsCompact (closure Ω')) (hΩ'T : closure Ω' ⊆ Ω ∪ T)
    {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c γ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
        {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        ContinuousOn β (Ω ∪ T) → ContDiffOn ℝ 1 β Ω →
        (∀ x ∈ Ω, ‖β x‖ ≤ M_coeff ∧ ‖fderiv ℝ β x‖ ≤ M_coeff) →
        HolderOnWith M_coeff.toNNReal α (fderiv ℝ β) Ω →
        ContinuousOn γ (Ω ∪ T) → ContDiffOn ℝ 1 γ Ω →
        (∀ x ∈ Ω, |γ x| ≤ M_coeff ∧ ‖fderiv ℝ γ x‖ ≤ M_coeff) →
        HolderOnWith M_coeff.toNNReal α (fderiv ℝ γ) Ω →
        (∀ z ∈ T, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (Ω ∪ T) → ContDiffOn ℝ 2 u Ω →
        (∀ K ⊆ Ω ∪ T, IsCompact K →
          ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (K ∩ Ω)) →
        ContinuousOn Du (Ω ∪ T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        ContinuousOn φ (Ω ∪ T) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
        (∀ z ∈ T, Du z (β z) + γ z * u z = φ z) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ x ∈ Ω', ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf)) ∧
          HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω' := by
  -- the upper ellipticity bound enters through `UniformlyEllipticOn` only
  have _ : lam ≤ Lam := hlamLam
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hC, hest⟩ := ObliqueProblem.NearBoundary.exists_estimate_of_isCompact
    (Lam := Lam) gt_lemma_6_29 hα hα1 hT hΩ'cpt hΩ'T hlam hM hκ
  refine ⟨C, hC, ?_⟩
  intro a b β c γ u φ Du M₀ Mφ Mf hell ha hb hc hβc hβ1 hβb hβh hγc hγ1 hγb hγh hobl hM₀ hMφ
    hMf huc hu2 huh hDuc hDu hu0 hφc hφ1 hφb hφh hbc hf0 hfh
  obtain ⟨h1, h2⟩ := hest ⟨hell, ha, hb, hc, hβc, hβ1, hβb, hβh, hγc, hγ1, hγb, hγh, hobl, hM₀,
    hMφ, hMf, huc, hu2, huh, hDuc, hDu, hu0, hφc, hφ1, hφb, hφh, hbc, hf0, hfh⟩
  have hsub : Ω' ⊆ closure Ω' ∩ Ω := fun x hx ↦ ⟨subset_closure hx, hΩ'Ω hx⟩
  exact ⟨fun x hx ↦ h1 x (hsub hx), h2.mono hsub⟩

end ReactionDiffusionLib.Proof
