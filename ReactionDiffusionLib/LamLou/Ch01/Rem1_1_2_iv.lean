/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
import ReactionDiffusionLib.Proof.LamLou_1_1_2_iv

/-!
# The minimum of two classical supersolutions (Lam–Lou, Remark 1.1.2(4))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
1.1.2(4) (p. 5). In the book: for two classical supersolutions `u_i` (`i = 1, 2`) of
`u_t + L u = f(x, t, u, Du)` in `Ω_T`, the minimum `u = min{u_1, u_2}` is a generalized
supersolution of the same equation in `Ω_T`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_2_iv`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.2(4), p. 5.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.1.2(4)** (p. 5). Classical supersolutions `u_1`, `u_2` in `Ω_T`;
conclusion: `min{u_1, u_2}` satisfies `u_t + L u ≥ f` in `Ω_T` in the generalized sense (touching
property of Definition 1.1.1(4)). -/
theorem lamlou_rem_1_1_2_iv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₁ : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) a b c f u₁)
    (hu₂ : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) a b c f u₂) :
    IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c f (fun X => min (u₁ X) (u₂ X)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_1_2_iv hu₁ hu₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
