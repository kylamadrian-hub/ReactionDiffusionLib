/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_1_1_3_ii

/-!
# Weak maximum principle, part 2 (Lam–Lou, Theorem 1.1.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.1.3
(Weak Maximum Principle) (p. 6). In the book, for `u ∈ C(Ω̄_T)` with `u_t + L u ≤ 0` in `Ω_T`
in the generalized sense: 1. `u ≤ 0` in `PΩ_T` implies `u ≤ 0` in `Ω_T`; 2. `c ≤ 0` in `Ω_T`
implies `max_{Ω̄_T} u ≤ max_{PΩ_T} u⁺`, with `u⁺ := max{u, 0}`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_3_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.3, p. 6.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.1.3, part 2** (p. 6). Standing assumptions; `u ∈ C(Ω̄_T)`; `u_t + L u ≤ 0`
in `Ω_T` in the generalized sense; `c ≤ 0` in `Ω_T`. Conclusion `max_{Ω̄_T} u ≤ max_{PΩ_T} u⁺`,
encoded without `sSup`: every value `u(X)`, `X ∈ Ω̄_T`, is at most `u⁺(Y)` for some
`Y ∈ PΩ_T` (equivalent, as `PΩ_T` is compact and nonempty and `u` is continuous). -/
theorem lamlou_thm_1_1_3_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hc : ∀ X ∈ (Ω ×ˢ Ioc 0 T), c X ≤ 0) :
    ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∃ Y ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)),
      u X ≤ max (u Y) 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_1_3_ii hset hu_cont hu hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
