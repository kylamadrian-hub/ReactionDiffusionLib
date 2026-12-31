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
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Lem221Parts
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Upper
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Avg
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Max

/-!
# Provider of Lam–Lou, Lemma 2.2.1

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_2_2_1`.
Exports `ReactionDiffusionLib.Proof.lamlou_lem_2_2_1` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_lem_2_2_1`. -/
theorem lamlou_lem_2_2_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d) {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1) :
    (-(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ≤ lam1 ∧
      lam1 ≤ -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t))) ∧
    (lam1 = -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t)) ∧
    (lam1 = -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t)) :=
  ⟨⟨Internal.Ch02Qual.lem_2_2_1_lower hΩ hα hc hcper hd hlam1,
      Internal.Ch02Reg.lem_2_2_1_upper hΩ hα hα1 hc hcper hd hlam1⟩,
    ⟨fun h => Internal.Ch02Reg.lem_2_2_1_max_only_if hΩ hα hc hcper hlam1 h,
      fun h => (Internal.Ch02Qual.lem_2_2_1_if hΩ hα hc hlam1 h).1⟩,
    ⟨fun h => Internal.Ch02Reg.lem_2_2_1_avg_only_if hΩ hα hα1 hc hcper hd hlam1 h,
      fun h => (Internal.Ch02Qual.lem_2_2_1_if hΩ hα hc hlam1 h).2⟩⟩

end ReactionDiffusionLib.Proof

end
