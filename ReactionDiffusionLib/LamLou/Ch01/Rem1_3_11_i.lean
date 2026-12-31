/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenStrictSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_1_3_11_i

/-!
# A strict positive supersolution gives the maximum principle (Lam–Lou, Remark 1.3.11 (i))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.3.11
(p. 19), following Corollary 1.3.10: when `w` is a strict positive supersolution, `u ≤ 0`
follows, i.e. the maximum principle holds.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_11_i`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
  1.3.10 and Remark 1.3.11, p. 19; Remark 1.1.2(1), p. 5.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.3.11, first sentence** (p. 19). In the setting of Corollary 1.3.10, the
book notes that when `w` is a strict positive supersolution, `u ≤ 0` follows, i.e. the maximum
principle holds.

Encoding.
* The setting of Corollary 1.3.10 ("the assumptions of Theorem 1.3.6"): `IsObliqueEllipticSetting`
  (the Lipschitz condition on `p`, `p_0` assumed in `lamlou_thm_1_3_6` is not assumed, as for
  `lamlou_cor_1_3_10`).
* `w ∈ C(Ω̄)`, `w > 0` in `Ω̄`, and "strict supersolution": `L w > 0` in `Ω` and `B w ≥ 0` on `∂Ω`
  in the generalized sense (Remark 1.1.2(1); `IsObliqueGenStrictSupersolution` with `D = Ω`,
  `μ = 0`).
* `u ∈ C(Ω̄)` satisfies (1.34) `L u ≤ 0` in `Ω`, `B u ≤ 0` in `∂Ω` in the generalized sense
  (`IsObliqueGenSubsolution` with `D = Ω`, `μ = 0`).
* Conclusion `u ≤ 0` on `Ω̄`. -/
theorem lamlou_rem_1_3_11_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x)
    (hw : IsObliqueGenStrictSupersolution Ω Ω a b c p p0 0 w)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu : IsObliqueGenSubsolution Ω Ω a b c p p0 0 u) :
    ∀ x ∈ closure Ω, u x ≤ 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_3_11_i hset hw_cont hw_pos hw hu_cont hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
