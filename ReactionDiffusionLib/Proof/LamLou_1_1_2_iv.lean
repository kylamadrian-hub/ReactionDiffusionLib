/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Glue

/-!
# Provider of Lam–Lou, Remark 1.1.2(4)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_2_iv`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_1_2_iv` with exactly the type of that statement.

Proof: classical supersolutions are generalized supersolutions, and at each point the smaller
of `u₁, u₂` touches `min{u₁, u₂}` from above (`Internal.Ch01Gen.IsTouchedAbove.min`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.2(4), p. 5.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen

/-- **Lam–Lou, Remark 1.1.2(4)** (provider): the minimum of two classical supersolutions is a
generalized supersolution. -/
theorem lamlou_rem_1_1_2_iv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₁ : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) a b c f u₁)
    (hu₂ : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) a b c f u₂) :
    IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c f (fun X => min (u₁ X) (u₂ X)) :=
  IsTouchedAbove.min (IsParabolicClassicalSupersolution.genSupersolution hu₁)
    (IsParabolicClassicalSupersolution.genSupersolution hu₂)

end ReactionDiffusionLib.Proof

end
