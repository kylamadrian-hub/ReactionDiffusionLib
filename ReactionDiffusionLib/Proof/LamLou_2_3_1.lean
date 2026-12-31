/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionGloballyAsymptoticallyStable
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.LamLou.Internal.Ch02E4.Main

/-!
# Provider of Lam–Lou, Theorem 2.3.1

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_2_3_1`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_2_3_1` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem 2.3.1. Proof:
`ReactionDiffusionLib.LamLou.Internal.Ch02E4.thm_2_3_1_internal` (competition dynamics and
period map; the interior regularity of the periodic logistic state by mollification and the
interior parabolic Schauder estimate).
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

theorem lamlou_thm_2_3_1 {N : ℕ} (hN : 1 ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ d₁ < d₂ ∧
      ContinuousOn m (closure Ω ×ˢ Set.univ) ∧
      (∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α m (closure Ω ×ˢ Set.univ)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.univ, 0 < m X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) ∧
      ∃ V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω 1 d₁ d₂ m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω 1 d₁ d₂ m 0 V :=
  Internal.Ch02E4.thm_2_3_1_internal hN hΩ

end ReactionDiffusionLib.Proof

end
