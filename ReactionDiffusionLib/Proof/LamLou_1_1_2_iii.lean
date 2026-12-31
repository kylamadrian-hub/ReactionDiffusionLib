/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Glue

/-!
# Provider of Lam–Lou, Remark 1.1.2(3)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_2_iii`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_1_2_iii` with exactly the type of that statement.

Proof: classical subsolutions are generalized subsolutions (the function touches itself), and
at each point the larger of `u₁, u₂` touches `max{u₁, u₂}` from below
(`Internal.Ch01Gen.IsTouchedBelow.max`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.2(3), p. 5.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen

/-- **Lam–Lou, Remark 1.1.2(3)** (provider): the maximum of two classical subsolutions is a
generalized subsolution. -/
theorem lamlou_rem_1_1_2_iii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₁ : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u₁)
    (hu₂ : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u₂) :
    IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c f (fun X => max (u₁ X) (u₂ X)) :=
  IsTouchedBelow.max (IsParabolicClassicalSubsolution.genSubsolution hu₁)
    (IsParabolicClassicalSubsolution.genSubsolution hu₂)

end ReactionDiffusionLib.Proof

end
