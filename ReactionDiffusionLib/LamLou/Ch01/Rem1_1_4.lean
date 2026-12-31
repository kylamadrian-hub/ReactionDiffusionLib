/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
import ReactionDiffusionLib.Proof.LamLou_1_1_4

/-!
# Maximum principle for `|u|` (Lam–Lou, Remark 1.1.4)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.1.4
(p. 6). In the book: if `u ∈ C(Ω̄_T)` satisfies both `u_t + L u ≤ 0` and `u_t + L u ≥ 0` in
`Ω_T` in the generalized sense and `c ≤ 0`, then `max_{Ω̄_T} |u| ≤ max_{PΩ_T} |u|` in `Ω_T`
(the book refers to Problem 1.4.1).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_4`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.4, p. 6; Problem 1.4.1, p. 28.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.1.4** (p. 6; Problem 1.4.1, p. 28). Standing assumptions; `u ∈ C(Ω̄_T)`;
`u_t + L u ≤ 0` and `u_t + L u ≥ 0` in `Ω_T` in the generalized sense; `c ≤ 0` in `Ω_T`. Conclusion
`max_{Ω̄_T} |u| ≤ max_{PΩ_T} |u|`, encoded as in `lamlou_thm_1_1_3_ii`. -/
theorem lamlou_rem_1_1_4 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsub : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hsuper : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hc : ∀ X ∈ (Ω ×ˢ Ioc 0 T), c X ≤ 0) :
    ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∃ Y ∈ ((closure Ω ×ˢ Icc 0 T) \ (Ω ×ˢ Ioc 0 T)),
      |u X| ≤ |u Y| :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_1_4 hset hu_cont hsub hsuper hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
