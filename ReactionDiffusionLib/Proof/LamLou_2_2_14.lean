/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicNeumannAdmissible
public import ReactionDiffusionLib.LamLou.Ch02.FrequencyFunctional
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2214Main

/-!
# Provider of Lam–Lou, Lemma 2.2.14 (p. 46)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_2_2_14`.
Exports `ReactionDiffusionLib.Proof.lamlou_lem_2_2_14` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_lem_2_2_14`. -/
theorem lamlou_lem_2_2_14 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (_hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (_hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {τ : ℝ} (_hτ : 0 < τ) {lam : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsPeriodicNeumannAdmissible Ω u)
    (hv : IsPeriodicNeumannAdmissible Ω v)
    (hu_eq : ∀ X ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, frequencyOp τ c u X = lam * u X)
    (hv_eq : ∀ X ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, frequencyOp (-τ) c v X = lam * v X)
    {ζ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hζ : IsPeriodicNeumannAdmissible Ω ζ) :
    frequencyFunctional Ω τ c u v u - frequencyFunctional Ω τ c u v ζ =
      ∫ X in Ω ×ˢ Set.Icc (0 : ℝ) 1,
        u X * v X * ‖gradient (fun y => Real.log (ζ (y, X.2) / u (y, X.2))) X.1‖ ^ 2 :=
  Internal.Ch02Reg.lem_2_2_14 hΩ hα hc hu hv hu_eq hv_eq hζ

end ReactionDiffusionLib.Proof

end
