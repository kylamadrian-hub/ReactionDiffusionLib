/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_1_1_2_iii

/-!
# The maximum of two classical subsolutions (Lam–Lou, Remark 1.1.2(3))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
1.1.2(3) (p. 5): if `u_1`, `u_2` are classical subsolutions of `u_t + L u = f(x, t, u, Du)` in
`Ω_T`, then `u = max{u_1, u_2}` is a generalized subsolution of the same equation in `Ω_T`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_2_iii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.2(3), p. 5.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.1.2(3)** (p. 5). Classical subsolutions `u_1`, `u_2` in `Ω_T` (Definition
1.1.1(1)); conclusion: `max{u_1, u_2}` satisfies `u_t + L u ≤ f` in `Ω_T` in the generalized sense
(the touching property of Definition 1.1.1(3); its continuity premise `u ∈ C(Ω̄_T)` is not
asserted, as the `u_i` are not assumed continuous on `Ω̄_T`). No standing assumption is needed. -/
theorem lamlou_rem_1_1_2_iii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₁ : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u₁)
    (hu₂ : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u₂) :
    IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c f (fun X => max (u₁ X) (u₂ X)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_1_2_iii hu₁ hu₂
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
