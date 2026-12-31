/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_1_3_10

/-!
# Maximum principle from a positive supersolution (Lam–Lou, Corollary 1.3.10, p. 19)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
1.3.10: assume the hypotheses of Theorem 1.3.6, with `Ω` a bounded domain with smooth boundary
`∂Ω`, and let `w ∈ C(Ω̄)` with `w > 0` in `Ω̄` satisfy (1.33): `L w ≥ 0` in `Ω`, `B w ≥ 0` on
`∂Ω`, in the generalized sense. Then every `u ∈ C(Ω̄)` satisfying (1.34), `L u ≤ 0` in `Ω`,
`B u ≤ 0` on `∂Ω` in the generalized sense, falls under one of three cases:
• `u < 0` in `Ω̄`;
• `u ≡ 0` in `Ω̄`;
• `u ≡ k w` in `Ω`, and (1.33) holds with equalities in the classical sense.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_cor_1_3_10`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Corollary
  1.3.10, p. 19.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Corollary 1.3.10** (p. 19). In the book: assume the hypotheses of Theorem 1.3.6,
with `Ω` a bounded domain with smooth boundary `∂Ω`, and let `w ∈ C(Ω̄)` with `w > 0` in `Ω̄`
satisfy (1.33): `L w ≥ 0` in `Ω`, `B w ≥ 0` on `∂Ω`, in the generalized sense. Then every
`u ∈ C(Ω̄)` satisfying (1.34), `L u ≤ 0` in `Ω`, `B u ≤ 0` on `∂Ω` in the generalized sense,
falls under one of three cases: `u < 0` in `Ω̄`; `u ≡ 0` in `Ω̄`; or `u ≡ k w` in `Ω` and
(1.33) holds with equalities in the classical sense.

Encoding.
* "The assumptions of Theorem 1.3.6" are the standing setting `IsObliqueEllipticSetting`
  (the Lipschitz condition on `p`, `p_0` assumed in `lamlou_thm_1_3_6` is not assumed here).
* (1.33), (1.34) in the generalized sense of Definition 1.2.2 (`IsObliqueGenSupersolution`,
  `IsObliqueGenSubsolution` with `D = Ω`, `μ = 0`).
* Third alternative, stated in the generalized sense: some `k > 0` with `u = k w` in `Ω`, and
  `w` also satisfies `L w ≤ 0` in `Ω`, `B w ≤ 0` on `∂Ω` in the generalized sense
  (`IsObliqueGenSubsolution` with `D = Ω`, `μ = 0`), so that equalities hold in (1.33) in the
  generalized sense. The proof (p. 19) concludes "This implies that `u ∈ span{w}`". -/
theorem lamlou_cor_1_3_10 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x) (hw : IsObliqueGenSupersolution Ω Ω a b c p p0 0 w)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu : IsObliqueGenSubsolution Ω Ω a b c p p0 0 u) :
    (∀ x ∈ closure Ω, u x < 0) ∨ (∀ x ∈ closure Ω, u x = 0) ∨
      ∃ k : ℝ, 0 < k ∧ (∀ x ∈ Ω, u x = k * w x) ∧
        IsObliqueGenSubsolution Ω Ω a b c p p0 0 w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_cor_1_3_10 hset hw_cont hw_pos hw hu_cont hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
