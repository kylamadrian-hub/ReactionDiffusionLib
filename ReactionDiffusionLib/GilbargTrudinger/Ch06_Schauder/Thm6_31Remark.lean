/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.Proof.Thm6_31Remark

/-!
# Gilbarg–Trudinger, remark after Theorem 6.31 (p. 130): the sign case

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.7, p. 130,
remark after Thm 6.31: if `γ > 0` or `c ≤ 0` fails, the Fredholm alternative holds; "an immediate
consequence of the alternative is solvability when `c ≤ 0`, `γ ≥ 0` and either `c ≢ 0` or
`γ ≢ 0`, since uniqueness holds under these conditions". Here `γ > 0`, `γ ≥ 0` refer to the
normalisation `β · ν > 0` of the proof of Thm 6.31 ("We assume without loss of generality that
`γ > 0` and `β · ν > 0` on `∂Ω`"); without normalisation they read `γ (β · ν) > 0`,
`γ (β · ν) ≥ 0`, with `β · ν ≠ 0` on `∂Ω`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_31_remark`: existence and uniqueness in the
  sign case.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger, remark after Theorem 6.31** (p. 130). Under the hypotheses of
Thm 6.31 (p. 128) with `γ (β · ν) > 0` replaced by: `β · ν ≠ 0` and `γ (β · ν) ≥ 0` on `∂Ω`
(GT's `γ ≥ 0` after the normalisation `β · ν > 0`), and with `c ≤ 0` and `c ≢ 0` in `Ω` or
`γ ≢ 0` on `∂Ω`, the oblique derivative problem `L u = f` in `Ω`, `N u = φ` on `∂Ω` has a unique
`C^{2,α}(Ω̄)` solution for all `f ∈ C^α(Ω̄)` and `φ ∈ C^{1,α}(∂Ω)`. `Ω` is a domain, hence
connected (GT p. 9); this is stated explicitly (`IsPreconnected Ω`).

Encoding as in `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_31`.

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); connectedness stated explicitly;
`aⁱʲ = aʲⁱ` (6.1) is not assumed; explicit gradient extension `Du`; the uniqueness class
(`C(Ω̄) ∩ C²(Ω)` with a continuous gradient extension to `Ω̄`) is larger than GT's
`C^{2,α}(Ω̄)`. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_thm_6_31_remark
      hn hα hα1 hΩ hΩconn hlam hell ha hb hc hc_nonpos hβ hγ hobl hγ_sign hnondeg hf hφ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
