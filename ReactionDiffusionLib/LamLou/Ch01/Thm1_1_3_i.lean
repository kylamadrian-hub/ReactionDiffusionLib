/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_1_1_3_i

/-!
# Weak maximum principle, part 1 (Lam–Lou, Theorem 1.1.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.1.3
(Weak Maximum Principle) (p. 6). In the book: let `u ∈ C(Ω̄_T)` satisfy `u_t + L u ≤ 0` in the
generalized sense in `Ω_T`. 1. If `u ≤ 0` in `PΩ_T`, then `u ≤ 0` in `Ω_T`. 2. If `c ≤ 0` in
`Ω_T`, then `max_{Ω̄_T} u ≤ max_{PΩ_T} u⁺`, with `u⁺ := max{u, 0}`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_3_i`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.3, p. 6.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.1.3, part 1** (p. 6). Standing assumptions of §1.1 (`IsParabolicSetting`);
`u ∈ C(Ω̄_T)`; `u_t + L u ≤ 0` in `Ω_T` in the generalized sense (`f = 0`); `u ≤ 0` on `PΩ_T = Ω̄_T
\ Ω_T`. Conclusion: `u ≤ 0` in `Ω_T`. -/
theorem lamlou_thm_1_1_3_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hPu : ∀ X ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)), u X ≤ 0) :
    ∀ X ∈ (Ω ×ˢ Ioc 0 T), u X ≤ 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_1_3_i hset hu_cont hu hPu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
