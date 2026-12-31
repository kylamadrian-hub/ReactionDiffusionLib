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
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem229

/-!
# Provider of Lam–Lou, Remark 2.2.9

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_9`.
Exports `ReactionDiffusionLib.Proof.lamlou_rem_2_2_9` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_9`. -/
theorem lamlou_rem_2_2_9 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (_hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hct : ∀ x ∈ Ω, ∀ t s : ℝ, c (x, t) = c (x, s))
    {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) :
    (∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) =
        sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ∧
      MonotoneOn lam1 (Set.Ioi 0) :=
  Internal.Ch02Qual.rem_2_2_9 hΩ hα hα1 hc hct hlam1

end ReactionDiffusionLib.Proof

end
