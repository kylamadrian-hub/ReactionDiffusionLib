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
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_19

/-!
# Provider of Lam–Lou, Remark 2.2.6

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_6`.
Exports `ReactionDiffusionLib.Proof.lamlou_rem_2_2_6` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_rem_2_2_6`. -/
theorem lamlou_rem_2_2_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (_hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d) {mu1 : ℝ}
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1) :
    mu1 ≤ -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) :=
  by
  obtain ⟨K, hK⟩ := hc
  have hhat := (Internal.Ch02Qual.holderOnWith_timeAvg hα.ne'.bot_lt hK).mono subset_closure
  exact ((lamlou_prop_1_3_19 hΩ hα hα1 ⟨K, hhat⟩).1 d hd mu1 hmu1).2

end ReactionDiffusionLib.Proof

end
