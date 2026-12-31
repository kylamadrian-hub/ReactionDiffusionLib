/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem224

/-!
# Provider of Lam–Lou, Remark 2.2.4

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_4`.
Exports `ReactionDiffusionLib.Proof.lamlou_rem_2_2_4` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_4`. -/
theorem lamlou_rem_2_2_4 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (_hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (_hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) :
    (sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ≤
        ∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ∧
      ((⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) ≤
        sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω)) ∧
      ((∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) =
          sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ↔
        ∃ x₀ ∈ closure Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, c (x₀, t) = sSup ((fun x => c (x, t)) '' Ω)) ∧
      (sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) =
          (⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) ↔
        ∀ x ∈ Ω, ∀ y ∈ Ω, (∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (y, t)) :=
  Internal.Ch02Qual.rem_2_2_4 hΩ hα hc

end ReactionDiffusionLib.Proof

end
