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
import ReactionDiffusionLib.LamLou.Internal.AppC.Alternative

/-!
# Provider of Lam–Lou, Corollary C.1.5

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_C_1_5`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_C_1_5` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.AppC.cor_C_1_5`.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology

/-- Lam–Lou, Corollary C.1.5 (provider). -/
theorem lamlou_cor_C_1_5
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {S : X → X} (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    (hS45 : (∃ f : X → X, MapsTo f C C ∧ IsCompactMapOn C f ∧ ContinuousOn f C ∧
        ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) ∨
      (IsCompactMapOn C S ∧ ∃ L : X →L[ℝ] X, HasFDerivWithinAt S L C 0)) :
    Xor (¬ ∃ x ∈ C ∩ interior K, S x = x) (∃ x₀ ∈ C \ {0}, S x₀ - x₀ ∈ K) ∧
    ((¬ ∃ x ∈ C ∩ interior K, S x = x) →
      ∀ x ∈ C \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 0)) ∧
    ((∃ x₀ ∈ C \ {0}, S x₀ - x₀ ∈ K) →
      ∃ xs ∈ C ∩ interior K, S xs = xs ∧ (∀ y ∈ C ∩ interior K, S y = y → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 xs)) :=
  AppC.cor_C_1_5 hK hC hCK hSC hScont hS1 hS2 hS3 hS45

end ReactionDiffusionLib.Proof

end
