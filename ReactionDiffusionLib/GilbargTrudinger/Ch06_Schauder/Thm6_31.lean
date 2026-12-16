/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.Proof.Thm6_31

/-!
# Gilbarg–Trudinger Theorem 6.31: unique solvability of the oblique derivative problem

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.7, Thm 6.31,
p. 128. `L u = aⁱʲ Dᵢⱼ u + bⁱ Dᵢ u + c u` is `TauCeti.PDE.nonDivergenceOp a b c u` and
`N u = γ u + β · Du`; `ν = -TauCeti.PDE.inwardUnitNormal Ω` is the outward unit normal. A function
`g ∈ C^{1,α}(∂Ω)` is encoded by the existence of an extension in `C^{1,α}(Ω̄)` (GT p. 94 and
Lemma 6.38: on a `C^{2,α}` domain the two notions coincide).

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_31`: existence and uniqueness for (6.78).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Theorem 6.31** (p. 128). Let `L` be a strictly elliptic operator ((6.2):
`aⁱʲ ξᵢ ξⱼ ≥ λ |ξ|²`) with `c ≤ 0` and coefficients in `C^α(Ω̄)` in a `C^{2,α}` domain `Ω`. Let
`N u ≡ γ u + β · Du` define a boundary operator on `∂Ω` such that `γ (β · ν) > 0` on `∂Ω`, `ν`
the outward unit normal, and assume `γ, β ∈ C^{1,α}(∂Ω)`. Then the oblique derivative problem
(6.78) `L u = f` in `Ω`, `N u = φ` on `∂Ω` has a unique `C^{2,α}(Ω̄)` solution for all
`f ∈ C^α(Ω̄)` and `φ ∈ C^{1,α}(∂Ω)`.

Encoding: `u ∈ C^{2,α}(Ω̄)` is `u ∈ C(Ω̄) ∩ C²(Ω)`, `D²u` uniformly `α`-Hölder (hence bounded) in
`Ω`, `u, Du, D²u` bounded, and `Du` the continuous extension of `fderiv ℝ u` to `Ω̄`.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `Ω` need not be connected (GT's "domain",
p. 9, is connected); `aⁱʲ = aʲⁱ` (6.1) is not assumed; explicit gradient extension `Du`; the
uniqueness class (`C(Ω̄) ∩ C²(Ω)` with a continuous gradient extension to `Ω̄`) is larger than
GT's `C^{2,α}(Ω̄)`. -/
theorem gt_thm_6_31
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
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
    (hobl : ∀ z ∈ frontier Ω, 0 < γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ)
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_thm_6_31
      hn hα hα1 hΩ hlam hell ha hb hc hc_nonpos hβ hγ hobl hf hφ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
