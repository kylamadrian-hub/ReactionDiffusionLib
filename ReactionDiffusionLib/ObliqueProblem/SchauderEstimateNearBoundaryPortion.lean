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
import ReactionDiffusionLib.Proof.SchauderEstimateNearBoundaryPortion

/-!
# Schauder estimate for the oblique derivative problem near a `C^{2,α}` boundary portion

A local form of Gilbarg–Trudinger Thm 6.30 (p. 127), in the spirit of Lemma 6.29 (p. 126), used
for Agmon's trick on `Ω × ℝ` (so `Ω` may be unbounded). This is not a statement of GT: GT's
partially interior weighted norm `|u|*_{2,α;Ω∪T}` (4.29) is replaced by an unweighted norm on a set
`Ω' ⊆ Ω` whose closure is compact and contained in `Ω ∪ T`, the boundary portion `T` is curved,
and `Ω` need not be bounded.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.schauder_estimate_near_boundary_portion`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal InnerProductSpace

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Schauder estimate near a `C^{2,α}` boundary portion for the oblique derivative problem**
(local form of Gilbarg–Trudinger Thm 6.30, p. 127; cf. Lemma 6.29, p. 126). Let `T` be a
`C^{2,α}` boundary portion (GT p. 94) of an open set `Ω ⊆ ℝⁿ` (`0 < α < 1`, `Ω` not necessarily
bounded) and `Ω' ⊆ Ω` with compact closure contained in `Ω ∪ T`. There is `C > 0`, depending only
on `n, α, Ω, T, Ω', λ, Λ, M_coeff, κ`, such that for every uniformly elliptic `L` with
`aⁱʲ, bⁱ, c ∈ C^α(Ω̄)`, every `γ, β ∈ C^{1,α}(Ω̄)` (norms `≤ M_coeff`) with `|β · ν| ≥ κ` on `T`
(`ν` the outward unit normal), and every `u ∈ C^{2,α}(Ω ∪ T)` (`D²u` uniformly `α`-Hölder on
`K ∩ Ω` for each compact `K ⊆ Ω ∪ T`) with `|u| ≤ M₀` on `Ω`, `L u = f ∈ C^α(Ω̄)` in `Ω` and
`γ u + β · Du = φ ∈ C^{1,α}(Ω̄)` on `T`,
`‖Du‖_{0;Ω'} + ‖D²u‖_{0;Ω'} + [D²u]_{α;Ω'} ≤ C (M₀ + |φ|_{1,α;Ω} + |f|_{0,α;Ω})` (operator norms).

Differences from GT: not a GT statement (see the module docstring); `n ≥ 1`; `Ω` need not be
connected; the boundary gradient of `u` is an explicit continuous extension `Du` of `fderiv ℝ u`
to `Ω ∪ T`; `γ, β, φ` are global functions, `C^{1,α}` on `Ω` and continuous on `Ω ∪ T`. -/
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
          HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.schauder_estimate_near_boundary_portion
      hn hα hα1 hT hΩ'Ω hΩ'cpt hΩ'T hlam hlamLam hM hκ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.ObliqueProblem

end
-- FROZEN_ANCHOR_SUFFIX_END
