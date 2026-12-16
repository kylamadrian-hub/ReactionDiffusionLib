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
import ReactionDiffusionLib.Proof.ExistsUniqueOfLargeShift

/-!
# Unique solvability of the oblique derivative problem for a large shift

`(L - μ) u = f` in `Ω`, `γ u + β · Du = φ` on `∂Ω`, for `μ ≥ μ₀`, with no sign condition on `c`
or `γ`. This is not a theorem of Gilbarg–Trudinger; its proof follows GT Thm 6.30 and the proof
of Thm 6.31 (pp. 127–130). Obliqueness is GT's (6.76), `|β · ν| ≥ κ > 0`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set TauCeti.PDE
open scoped NNReal InnerProductSpace

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Unique `C^{2,α}` solvability of the oblique derivative problem for a large shift** (not
a statement of Gilbarg–Trudinger; proof pattern of GT Thm 6.31, pp. 128–130). On a bounded
`C^{2,α}` domain `Ω ⊆ ℝⁿ` (`0 < α < 1`) there is `μ₀`, depending only on
`n, α, Ω, λ, Λ, M_coeff, κ`, such that for every `μ ≥ μ₀` there is `C > 0` (depending also on `μ`)
with: for every uniformly elliptic `L` with `aⁱʲ, bⁱ, c ∈ C^α(Ω̄)` and every `γ, β ∈ C^{1,α}(Ω̄)`
(norms `≤ M_coeff`, no sign condition on `c` or `γ`) with `|β · ν| ≥ κ` on `∂Ω` (as in GT (6.76);
`ν` the outward unit normal), and all `f ∈ C^α(Ω̄)`, `φ ∈ C^{1,α}(Ω̄)`, the problem
`(L - μ) u = f` in `Ω`, `γ u + β · Du = φ` on `∂Ω` has a solution `u ∈ C^{2,α}(Ω̄)` with
`|u|_{0} + ‖Du‖_{0} + ‖D²u‖_{0} + [D²u]_{α} ≲ C (|f|_{0,α;Ω} + |φ|_{1,α;Ω})` (operator norms),
unique among solutions in `C(Ω̄) ∩ C²(Ω)` whose gradient extends continuously to `Ω̄`.

Recorded conventions: `n ≥ 1`; `Ω` need not be connected; the boundary gradient is an explicit
continuous extension `Du` of `fderiv ℝ u` to `Ω̄`; `γ, β, φ` are global functions, `C^{1,α}` on
`Ω` and continuous on `Ω̄`; the uniqueness class is larger than `C^{2,α}(Ω̄)`. -/
theorem exists_unique_of_large_shift
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M_coeff)
    (hκ : 0 < κ) :
    ∃ μ₀ : ℝ, ∀ μ : ℝ, μ₀ ≤ μ → ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c γ f φ : EuclideanSpace ℝ (Fin n) → ℝ} {Mf Mφ : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        ContinuousOn β (closure Ω) → ContDiffOn ℝ 1 β Ω →
        (∀ x ∈ Ω, ‖β x‖ ≤ M_coeff ∧ ‖fderiv ℝ β x‖ ≤ M_coeff) →
        HolderOnWith M_coeff.toNNReal α (fderiv ℝ β) Ω →
        ContinuousOn γ (closure Ω) → ContDiffOn ℝ 1 γ Ω →
        (∀ x ∈ Ω, |γ x| ≤ M_coeff ∧ ‖fderiv ℝ γ x‖ ≤ M_coeff) →
        HolderOnWith M_coeff.toNNReal α (fderiv ℝ γ) Ω →
        (∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
        0 ≤ Mf → 0 ≤ Mφ →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
        ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
            ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
            (∀ x ∈ Ω, |u x| ≤ C * (Mf + Mφ) ∧ ‖fderiv ℝ u x‖ ≤ C * (Mf + Mφ) ∧
              ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + Mφ)) ∧
            HolderOnWith (C * (Mf + Mφ)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω ∧
            (∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) u x = f x) ∧
            (∀ z ∈ frontier Ω, Du z (β z) + γ z * u z = φ z)) ∧
          ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ)
            (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
            ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
            ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
            (∀ x ∈ Ω, nonDivergenceOp a b (fun y ↦ c y - μ) v x = f x) →
            (∀ z ∈ frontier Ω, Dv z (β z) + γ z * v z = φ z) →
            EqOn v u (closure Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.exists_unique_of_large_shift hn hα hα1 hΩ hlam hlamLam hM hκ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.ObliqueProblem

end
-- FROZEN_ANCHOR_SUFFIX_END
