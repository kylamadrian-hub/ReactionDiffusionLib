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
import ReactionDiffusionLib.LamLou.Internal.AppC.Semiflow

/-!
# Provider of Lam–Lou, Corollary C.2.3

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_cor_C_2_3`. Exports
`ReactionDiffusionLib.Proof.lamlou_cor_C_2_3` with exactly the type of that statement.

The proof is `ReactionDiffusionLib.LamLou.AppC.cor_C_2_3`.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.LamLou Filter Set Topology

/-- Lam–Lou, Corollary C.2.3 (provider). -/
theorem lamlou_cor_C_2_3
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {Φ : ℝ → X → X} (hΦC : ∀ t : ℝ, 0 ≤ t → MapsTo (Φ t) C C)
    (hΦcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ici 0 ×ˢ C))
    (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦadd : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x ∈ C, Φ t (Φ s x) = Φ (t + s) x)
    (hS1 : ∀ t : ℝ, 0 < t → Φ t 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → Φ t x₂ - Φ t x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure ((fun t : ℝ => Φ t x) '' Ioi 0)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ t : ℝ, 0 < t →
      Φ t (lam • x) - lam • Φ t x ∈ K \ {0})
    (hS45 : (∀ t : ℝ, 0 < t → ∃ g : X → X, MapsTo g C C ∧ IsCompactMapOn C g ∧
        ContinuousOn g C ∧
        ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • Φ t (lam • x)) (𝓝[>] 0) (𝓝 (g x))) ∨
      (∀ t : ℝ, 0 < t →
        IsCompactMapOn C (Φ t) ∧ ∃ L : X →L[ℝ] X, HasFDerivWithinAt (Φ t) L C 0)) :
    Xor (¬ ∃ x ∈ C ∩ interior K, ∀ t : ℝ, 0 ≤ t → Φ t x = x)
      (∃ x₀ ∈ C \ {0}, ∀ t : ℝ, 0 < t → Φ t x₀ - x₀ ∈ K) ∧
    ((¬ ∃ x ∈ C ∩ interior K, ∀ t : ℝ, 0 ≤ t → Φ t x = x) →
      ∀ x ∈ C \ {0}, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 0)) ∧
    ((∃ x₀ ∈ C \ {0}, ∀ t : ℝ, 0 < t → Φ t x₀ - x₀ ∈ K) →
      ∃ xs ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t xs = xs) ∧
        (∀ y ∈ C ∩ interior K, (∀ t : ℝ, 0 ≤ t → Φ t y = y) → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 xs)) :=
  AppC.cor_C_2_3 hK hC hCK hΦC hΦcont hΦ0 hΦadd hS1 hS2 hS3 hS45

end ReactionDiffusionLib.Proof

end
