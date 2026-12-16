/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
import ReactionDiffusionLib.Proof.ObliqueRobinW2pOfFrontier

/-!
# Elliptic oblique/Robin problem with boundary coefficients given on `∂Ω` only

The corollary of `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p` in which `β`
and `γ` are only given (and Lipschitz) on `∂Ω`: the boundary operator is formed with any
Lipschitz extension to `Ω̄` (one exists by McShane's theorem), and the solution and the
constants do not depend on the extension.

## Main statements

* `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Section 9.3 (Theorem 9.3.5, estimate (9.3.10), Exercises 9.3.6–9.3.7).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.7 (regular oblique derivative condition), §9.5–9.6 (`W^{2,p}` theory).
-/

public section

namespace ReactionDiffusionLib.EllipticOblique

open MeasureTheory Filter Topology TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Elliptic oblique/Robin problem with boundary coefficients given on `∂Ω` only (corollary of
`elliptic_obliqueRobin_W2p`).** Same setting as `elliptic_obliqueRobin_W2p`, except that `β` and
`γ` are only assumed Lipschitz on `∂Ω` (their values in `Ω` are irrelevant), with `|β·ν| ≥ δ` on
`∂Ω`. Inside `Ω` the operator `B̃u := β̃^iD_iu + γ̃u` is formed with a *Lipschitz extension*
`(β̃, γ̃)` of `(β, γ)`: Lipschitz on `Ω̄` and equal to `(β, γ)` on `∂Ω` (one exists by McShane's
theorem). Then there are `λ₀ > 0` and `N` such that for every `λ ≥ λ₀`:
(i) for every `f ∈ L_p(Ω)` and `g ∈ W^1_p(Ω)` there is `u ∈ W^2_p(Ω)` with `Lu − λu = f` a.e. in
`Ω` and `B̃u − g ∈ W̊^1_p(Ω)` for *every* Lipschitz extension `(β̃, γ̃)`; and `u` is unique among
the `u' ∈ W^2_p(Ω)` with `Lu' − λu' = f` and `B̃u' − g ∈ W̊^1_p(Ω)` for *some* Lipschitz extension;
(ii) every `u ∈ W^2_p(Ω)` with `B̃u − g ∈ W̊^1_p(Ω)` for some `g ∈ W^1_p(Ω)` and some Lipschitz
extension satisfies the estimate of `elliptic_obliqueRobin_W2p` (ii).
In particular the boundary condition, the solution and the constants do not depend on the
extension. -/
theorem elliptic_obliqueRobin_W2p_of_frontier (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_symm : ∀ x ∈ Ω, ∀ i j, a x i j = a x j i)
    (ha_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_cont : ContinuousOn a (closure Ω))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict Ω))
    (hb_bdd : ∀ i, ∀ x ∈ Ω, |b i x| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict Ω))
    (hc_bdd : ∀ x ∈ Ω, |c x| ≤ K)
    (hβ_lip : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |β i x - β i y| ≤ L * dist x y)
    (hγ_lip : ∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |γ x - γ y| ≤ L * dist x y)
    (hobl : ∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f p (volume.restrict Ω) →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          ∃ u Du D2u, IsW2pSobolevOn p Ω u Du D2u ∧
            (∀ᵐ x ∂(volume.restrict Ω),
              ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x + ∑ i, (b i x : ℂ) * Du i x +
                (c x : ℂ) * u x - (lam : ℂ) * u x = f x) ∧
            (∀ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
              (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
                |β' i x - β' i y| ≤ L * dist x y) →
              (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) →
              (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) →
              IsW1pZeroOn p Ω
                (fun x => ∑ i, (β' i x : ℂ) * Du i x + (γ' x : ℂ) * u x - g x)) ∧
            ∀ u' Du' D2u', IsW2pSobolevOn p Ω u' Du' D2u' →
              (∀ᵐ x ∂(volume.restrict Ω),
                ∑ i, ∑ j, (a x i j : ℂ) * D2u' i j x + ∑ i, (b i x : ℂ) * Du' i x +
                  (c x : ℂ) * u' x - (lam : ℂ) * u' x = f x) →
              (∃ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
                (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
                  |β' i x - β' i y| ≤ L * dist x y) ∧
                (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
                (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) ∧
                IsW1pZeroOn p Ω
                  (fun x => ∑ i, (β' i x : ℂ) * Du' i x + (γ' x : ℂ) * u' x - g x)) →
              u' =ᵐ[volume.restrict Ω] u) ∧
      ∀ u Du D2u, IsW2pSobolevOn p Ω u Du D2u →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          (∃ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
            (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
              |β' i x - β' i y| ≤ L * dist x y) ∧
            (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
            (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) ∧
            IsW1pZeroOn p Ω
              (fun x => ∑ i, (β' i x : ℂ) * Du i x + (γ' x : ℂ) * u x - g x)) →
          eLpNorm (hessNorm D2u) p (volume.restrict Ω) +
              ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm Du) p (volume.restrict Ω) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun x => ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
                  ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x) p
                  (volume.restrict Ω) +
                eLpNorm (gradNorm Dg) p (volume.restrict Ω) +
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.elliptic_obliqueRobin_W2p_of_frontier
      d hd hp hp' hΩ hκ hK hδ a b c β γ ha_symm ha_ell ha_cont hb_meas hb_bdd hc_meas
      hc_bdd hβ_lip hγ_lip hobl
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.EllipticOblique

end
-- FROZEN_ANCHOR_SUFFIX_END
