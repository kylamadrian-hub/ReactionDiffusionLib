/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubsolution
import ReactionDiffusionLib.Proof.LamLou_1_3_9

/-!
# Maximum principle on a subdomain from a positive supersolution (Lam–Lou, Lemma 1.3.9)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.3.9
(p. 18). In the book: assume the hypotheses of Theorem 1.3.6, let `Ω` be a bounded domain with
smooth boundary `∂Ω` and `Ω' ⊂ Ω` a proper subdomain, and let `w ∈ C(Ω̄')` with `w > 0` in
`Ω̄'` satisfy (1.31) `L w ≥ 0` in `Ω'`, `B w ≥ 0` in `(∂Ω') ∩ (∂Ω)` in the generalized sense.
Then every `u ∈ C(Ω̄)` satisfying (1.32) `L u ≤ 0` in `Ω'`, `B u ≤ 0` in `(∂Ω') ∩ (∂Ω)`,
`u ≤ 0` on `(∂Ω') ∩ Ω` in the generalized sense has either `u ≡ 0` in `Ω'` or `u < 0` in
`Ω' ∪ [(∂Ω') ∩ (∂Ω)]`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_1_3_9`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.3.9,
  p. 18.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 1.3.9** (p. 18). In the book: assume the hypotheses of Theorem 1.3.6, let
`Ω` be a bounded domain with smooth boundary `∂Ω` and `Ω' ⊂ Ω` a proper subdomain, and let
`w ∈ C(Ω̄')` with `w > 0` in `Ω̄'` satisfy (1.31) `L w ≥ 0` in `Ω'`, `B w ≥ 0` in
`(∂Ω') ∩ (∂Ω)` in the generalized sense. Then every `u ∈ C(Ω̄)` satisfying (1.32) `L u ≤ 0` in
`Ω'`, `B u ≤ 0` in `(∂Ω') ∩ (∂Ω)`, `u ≤ 0` on `(∂Ω') ∩ Ω` in the generalized sense has either
`u ≡ 0` in `Ω'` or `u < 0` in `Ω' ∪ [(∂Ω') ∩ (∂Ω)]`.

Encoding.
* "The assumptions of Theorem 1.3.6" are the standing setting `IsObliqueEllipticSetting`
  (the Lipschitz condition on `p`, `p_0` assumed in `lamlou_thm_1_3_6` is not assumed here).
* A proper subdomain: `Ω'` open, connected (hence nonempty), `Ω' ⊆ Ω`, `Ω' ≠ Ω`.
* (1.31) and the first two lines of (1.32) in the generalized sense of Definition 1.2.2 on `Ω'`
  (`IsObliqueGenSupersolution`, `IsObliqueGenSubsolution` with `D = Ω'`, `μ = 0`); the last
  line of (1.32), `u ≤ 0` on `(∂Ω') ∩ Ω`, is pointwise.
* With `Γ_1 = (∂Ω') ∩ (∂Ω)` and `Γ_2 = (∂Ω') ∩ Ω` (p. 18), the strict inequality is stated on
  `Ω' ∪ (Γ_1 \ closure Γ_2)`: the points of `Γ_1` at which the proof applies the Hopf boundary
  lemma ("`x_0` lies on the interior of `Γ_1`, which is the smooth part of `∂Ω'`", p. 18). -/
theorem lamlou_lem_1_3_9 {N : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hΩ'_open : IsOpen Ω') (hΩ'_conn : IsConnected Ω') (hΩ'_sub : Ω' ⊆ Ω) (hΩ'_ne : Ω' ≠ Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : ContinuousOn w (closure Ω'))
    (hw_pos : ∀ x ∈ closure Ω', 0 < w x)
    (hw : IsObliqueGenSupersolution Ω Ω' a b c p p0 0 w)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu : IsObliqueGenSubsolution Ω Ω' a b c p p0 0 u)
    (hu_bdry : ∀ x ∈ frontier Ω' ∩ Ω, u x ≤ 0) :
    (∀ x ∈ Ω', u x = 0) ∨
      ∀ x ∈ Ω' ∪ ((frontier Ω' ∩ frontier Ω) \ closure (frontier Ω' ∩ Ω)), u x < 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_1_3_9
      hset hΩ'_open hΩ'_conn hΩ'_sub hΩ'_ne hw_cont hw_pos hw hu_cont hu hu_bdry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
