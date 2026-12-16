/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.Proof.Thm6_30

/-!
# Gilbarg–Trudinger Theorem 6.30: global estimate for the oblique derivative problem

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.7, Thm 6.30,
p. 127. `L u = aⁱʲ Dᵢⱼ u + bⁱ Dᵢ u + c u` is `TauCeti.PDE.nonDivergenceOp a b c u`; the boundary
operator is `N u = γ u + Σ βᵢ Dᵢ u` on `∂Ω`, with obliqueness (6.76) `|β_ν| ≥ κ > 0` on `∂Ω`,
where `ν = -TauCeti.PDE.inwardUnitNormal Ω` is the outward unit normal. Hölder norms are GT's
(4.5)–(4.6) (p. 53): maxima over components and partial derivatives `Dᵢ`, `Dᵢⱼ`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_30`: the estimate (6.77).
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Gilbarg–Trudinger Theorem 6.30** (p. 127). Let `Ω` be a `C^{2,α}` domain in `ℝⁿ`
(`0 < α < 1`) and `u ∈ C^{2,α}(Ω̄)` a solution in `Ω` of `L u = f` satisfying
`N u = γ u + Σ βᵢ Dᵢ u = φ` on `∂Ω`, where `|β_ν| ≥ κ > 0` on `∂Ω` (6.76). Assume (6.2)
(`aⁱʲ ξᵢ ξⱼ ≥ λ |ξ|²` in `Ω`), `f ∈ C^α(Ω̄)`, `φ ∈ C^{1,α}(Ω̄)`, `aⁱʲ, bⁱ, c ∈ C^α(Ω̄)` and
`γ, βᵢ ∈ C^{1,α}(Ω̄)` with `|aⁱʲ, bⁱ, c|_{0,α;Ω}, |γ, βᵢ|_{1,α;Ω} ≤ Λ`. Then (6.77)
`|u|_{2,α;Ω} ≤ C (|u|_{0;Ω} + |φ|_{1,α;Ω} + |f|_{0,α;Ω})` with `C = C(n, α, λ, Λ, κ, Ω)`.

Encoding: `M₀, Mφ, Mf` bound each part of `|u|_{0;Ω}`, `|φ|_{1,α;Ω}`, `|f|_{0,α;Ω}`; the
conclusion bounds each part `|Dᵢ u|_{0;Ω}`, `|Dᵢⱼ u|_{0;Ω}`, `[Dᵢⱼ u]_{α;Ω}` of `|u|_{2,α;Ω}`
(equivalent to (6.77) up to a numerical factor in `C`). The coefficient bounds bound the sup and
the Hölder seminorm separately by `Λ` (weaker than GT's bound on their sum).

Recorded deviations: `n ≥ 1` (GT: `n ≥ 2`, p. 9); `Ω` need not be connected (GT's "domain",
p. 9, is connected); `aⁱʲ = aʲⁱ` (6.1) is not assumed; the boundary gradient of `u` is an explicit
continuous extension `Du` of `fderiv ℝ u` to `Ω̄` (part of `u ∈ C^{2,α}(Ω̄)`, unique when it
exists); `γ, β, φ` are global functions (GT Thm 6.30, Remark 2). -/
theorem gt_thm_6_30
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam κ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hκ : 0 < κ) :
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
                  ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) Ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.gt_thm_6_30 hn hα hα1 hΩ hlam hLam hκ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.GilbargTrudinger

end
-- FROZEN_ANCHOR_SUFFIX_END
