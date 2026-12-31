/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
public import ReactionDiffusionLib.LamLou.AppB.BonsallConeSpectralRadius
public import ReactionDiffusionLib.LamLou.AppC.IsCompactMapOn
import ReactionDiffusionLib.LamLou.Internal.AppC.LemC12

/-!
# Provider of Lam–Lou, Lemma C.1.2

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_C_1_2`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_C_1_2` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.AppC.lem_C_1_2` (hypothesis (S2) is not used).
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology

/-- Lam–Lou, Lemma C.1.2 (provider). -/
theorem lamlou_lem_C_1_2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {S : X → X} (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    {f : X → X} (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f) (hfcont : ContinuousOn f C)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    (∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x) ∧
    (∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K) ∧
    ((∀ x ∈ C ∩ interior K, f x - S x ∈ K \ {0}) ∧ ∀ x ∈ C, f x - S x ∈ K) ∧
    (∀ x ∈ C \ {0}, f x ∈ interior K) ∧
    (C ≠ {0} → 0 < bonsallConeSpectralRadius C f ∧
      ∃ xt ∈ C ∩ interior K, f xt = (bonsallConeSpectralRadius C f).toReal • xt) :=
  by have _hS2 := hS2; exact AppC.lem_C_1_2 hK hC hCK hSC hScont hS1 hS3 hfC hfc hfcont hS4

end ReactionDiffusionLib.Proof

end
