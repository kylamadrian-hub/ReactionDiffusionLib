/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsFiltrationOfPartitions
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsStoppingTime
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.StopAvg
public import Mathlib.Analysis.Complex.Order
import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeLemma316

/-!
# Provider of Krylov, Lemma 3.1.6 (pp. 75–76)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_lemma_3_1_6`;
it exports `ReactionDiffusionLib.Proof.krylov_lemma_3_1_6` with exactly the
type of that statement.

Proved in `ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeLemma316` from the internal real
Lemma 3.1.6 (for `f ≥ 0` in `ℂ`, `f|_τ` is the real average of `Re f`).
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov
open MeasureTheory
open scoped ENNReal NNReal ComplexOrder

/-- Krylov, Lemma 3.1.6 (pp. 75–76) (provider). -/
theorem krylov_lemma_3_1_6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Set (Ω → ℂ)}
    {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0} (hC : IsFiltrationOfPartitions μ L C N₀) :
    (∀ f : Ω → ℂ, (∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) → 0 ≤ f →
      ∀ τ : Ω → WithTop ℤ, IsStoppingTime C τ →
        ∫⁻ x in {x | τ x ≠ ⊤}, ‖stopAvg μ C f τ x‖ₑ ∂μ =
            ∫⁻ x in {x | τ x ≠ ⊤}, ‖f x‖ₑ ∂μ ∧
          ∫⁻ x, ‖stopAvg μ C f τ x‖ₑ ∂μ = ∫⁻ x, ‖f x‖ₑ ∂μ) ∧
    ∀ g : Ω → ℂ, Integrable g μ → 0 ≤ g → ∀ lam : ℝ, 0 < lam →
      ∃ τ : Ω → WithTop ℤ,
        (∀ x, (τ x = ⊤ ∧ ∀ n : ℤ, ¬ (lam : ℂ) < condAvg μ C g n x) ∨
          ∃ n : ℤ, τ x = n ∧ IsLeast {m : ℤ | (lam : ℂ) < condAvg μ C g m x} n) ∧
        IsStoppingTime C τ ∧
        (∀ x, τ x ≠ ⊤ → 0 ≤ stopAvg μ C g τ x ∧ stopAvg μ C g τ x ≤ ((N₀ * lam : ℝ) : ℂ)) ∧
        μ {x | τ x ≠ ⊤} ≤ (ENNReal.ofReal lam)⁻¹ * ∫⁻ x in {x | τ x ≠ ⊤}, ‖g x‖ₑ ∂μ :=
  hC.lemma_3_1_6

end ReactionDiffusionLib.Proof

end
