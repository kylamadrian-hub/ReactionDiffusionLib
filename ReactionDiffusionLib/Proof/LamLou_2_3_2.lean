/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionGloballyAsymptoticallyStable
import ReactionDiffusionLib.LamLou.Internal.Ch02E4.Main

/-!
# Provider of Lam–Lou, Theorem 2.3.2

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_2_3_2`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_2_3_2` with exactly the type of that statement.

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem 2.3.2. Proof:
`ReactionDiffusionLib.LamLou.Internal.Ch02E4.thm_2_3_2_internal` (competition dynamics and
period map; the interior regularity of the periodic logistic state by mollification and the
interior parabolic Schauder estimate).
-/

public section

namespace ReactionDiffusionLib.Proof

open MeasureTheory Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

theorem lamlou_thm_2_3_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {τ d : ℝ} (hτ : 0 < τ) (hd : 0 < d)
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t))
    (hmint : 0 < ∫ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t))
    (hsep : ¬ ∃ (φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x) :
    (1 < τ → ∃ V : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω τ d d m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω τ d d m 0 V) ∧
      (τ < 1 → ∃ U : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < U X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → U (x, t + 1) = U (x, t)) ∧
        IsCompetitionNeumannSolution Ω τ d d m U 0 ∧
        IsCompetitionGloballyAsymptoticallyStable Ω τ d d m U 0) :=
  Internal.Ch02E4.thm_2_3_2_internal hΩ hτ hd hm hmper hmint hsep

end ReactionDiffusionLib.Proof

end
