/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm.Thm2213

/-!
# Provider of Lam–Lou, Theorem 2.2.13 (p. 45)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_2_2_13`.
Exports `ReactionDiffusionLib.Proof.lamlou_thm_2_2_13` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_thm_2_2_13`. -/
theorem lamlou_thm_2_2_13 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (_hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) :
    MonotoneOn lam (Set.Ioi 0) ∧
      ((∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
          ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t) →
        ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → 0 < τ₂ → lam τ₁ = lam τ₂) ∧
      ((¬ ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
          ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t) →
        ∀ τ : ℝ, 0 < τ → ∃ D : ℝ, 0 < D ∧ HasDerivAt lam D τ) :=
  Internal.Ch02Thm.thm_2_2_13 hΩ hα hc hcper hlam

end ReactionDiffusionLib.Proof

end
