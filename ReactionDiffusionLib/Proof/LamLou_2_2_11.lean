/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Cor.Cor2211

/-!
# Provider of Lam–Lou, Corollary 2.2.11 (p. 44)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_2_2_11`.
Exports `ReactionDiffusionLib.Proof.lamlou_cor_2_2_11` with exactly the type of that statement.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

/-- Provider of `ReactionDiffusionLib.LamLou.lamlou_cor_2_2_11`. -/
theorem lamlou_cor_2_2_11 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hx : ∃ t : ℝ, ∃ x ∈ Ω, ∃ y ∈ Ω, c (x, t) ≠ c (y, t))
    (hhat : ∀ x ∈ Ω, ∀ y ∈ Ω, (∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (y, t))
    {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d)) :
    (∃ d₁ : ℝ, 0 < d₁ ∧ ∃ D : ℝ, D < 0 ∧ HasDerivAt lam D d₁) ∧
      ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ < d₂ ∧ lam d₁ = lam d₂ :=
  Internal.Ch02Cor.cor_2_2_11 hΩ hc hcper hx hhat hlam

end ReactionDiffusionLib.Proof

end
