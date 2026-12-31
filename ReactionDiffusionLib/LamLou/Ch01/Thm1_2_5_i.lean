/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
import ReactionDiffusionLib.Proof.LamLou_1_2_5_i

/-!
# Interior Harnack inequality (Lam–Lou, Theorem 1.2.5, (1.17))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.2.5
(Interior Harnack's inequality) (pp. 11–12). In the book: let
`u ∈ W^{2,1}_{N+1,loc}(Ω × (0, T)) ∩ C(Ω̄_T)` be a strong solution of `u_t + L u = 0` in
`Ω × (0, T)`, nonnegative on `Ω_T`. For every compact `K ⊂ Ω` and `δ > 0` there is a
`C_1 = C_1(K)` with (1.17) `sup_K u(·, s) ≤ C_1 inf_K u(·, t)` for all `s, t ∈ [0, T]` with
`s ≥ δ`, `t − s ≥ δ`. If in addition `u ∈ C^{1,0}(Ω̄_T)` and `B u = 0` on `SΩ_T` classically,
`C_1` can be taken independent of `K`: (1.18) `sup_Ω u(·, s) ≤ C_1 inf_Ω u(·, t)` for the same
`s, t`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_5_i`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.5, (1.17), (1.18), pp. 11–12.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.2.5, (1.17)** (p. 11). Standing assumptions (`IsParabolicSetting`). `C_1`
is chosen after `K`, `δ` (and the fixed `Ω`, `T`, `L`) and before `u` ("`C_1 = C_1(K)`":
independent of `u`). Hypotheses on `u`: `u ∈ C(Ω̄_T)`; strong solution with `u ∈
W^{2,1}_{N+1}(Q')` for every open `Q'` with compact closure in `Ω × (0, T)` (`W^{2,1}_{N+1,loc}`);
`u ≥ 0` on `Ω_T`. Conclusion (1.17) as `u(x, s) ≤ C_1 u(y, t)` for all `x, y ∈ K` (equivalent to
`sup_K ≤ C_1 inf_K`). -/
theorem lamlou_thm_1_2_5_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) (K : Set (EuclideanSpace ℝ (Fin N))) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T → δ ≤ s → δ ≤ t - s →
        ∀ x ∈ K, ∀ y ∈ K, u (x, s) ≤ C₁ * u (y, t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_2_5_i hset K hK hKΩ δ hδ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
