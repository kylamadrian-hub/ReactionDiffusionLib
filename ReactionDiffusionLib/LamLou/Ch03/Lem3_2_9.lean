/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_9

/-!
# Lower bound for the principal eigenvalue of cooperative systems (Lam–Lou, Lemma 3.2.9, p. 65)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 3.2.9
(p. 65). In the book: under "the assumptions of Theorem 3.2.5", let `λ_1` be the principal
eigenvalue of the linear elliptic system (3.11). If moreover some `w = (w_k)_{k=1}^K ∈ [C(Ω̄)]^K`
with `w_k > 0` in `Ω̄` for all `k` and some constant `λ̲` are such that `w` is a generalized
supersolution, i.e. (3.15) `L_k w_k ≥ c_{kℓ} w_ℓ + λ̲ w_k` in `Ω` and `B_k w_k ≥ 0` on `∂Ω`
(`k ≥ 1`) hold in the generalized sense, then `λ_1 ≥ λ̲`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_3_2_9`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1, p. 59;
  Theorem 3.2.5, p. 64; Lemma 3.2.9, p. 65; Definition 1.2.2, p. 10.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 3.2.9** (p. 65). In the book: under "the assumptions of Theorem 3.2.5", let
`λ_1` be the principal eigenvalue of the linear elliptic system (3.11). If moreover some
`w = (w_k)_{k=1}^K ∈ [C(Ω̄)]^K` with `w_k > 0` in `Ω̄` for all `k` and some constant `λ̲` are
such that `w` is a generalized supersolution, i.e. (3.15) `L_k w_k ≥ c_{kℓ} w_ℓ + λ̲ w_k` in
`Ω` and `B_k w_k ≥ 0` on `∂Ω` (`k ≥ 1`) hold in the generalized sense, then `λ_1 ≥ λ̲`.

Encoding.
* "The assumptions of Theorem 3.2.5": the hypotheses of the statement `lamlou_thm_3_2_5`, verbatim
  (`K ≥ 1`, setting per `k` with `c = 0`, `c_{kℓ} ∈ C(Ω̄)`, `p_k`, `p_k^0` Lipschitz on `∂Ω`,
  `inf_Ω c_{kℓ} > 0` for `k ≠ ℓ` as `∃ ε > 0`).
* "`λ_1` the principal eigenvalue of (3.11)": `IsObliqueSystemPrincipalEigenvalue … λ_1`
  (items 1–4 of Theorem 3.2.5).
* `λ̲` is `lam`; `w_k ∈ C(Ω̄)`, `w_k > 0` on `Ω̄`.
* (3.15) in the generalized sense: Definition 1.2.2 (p. 10) for each component, i.e.
  `IsObliqueGenSuperequilibrium` for `(L_k, B_k)` (`c = 0`) with right-hand side
  `f(x, s, ξ) = ∑_ℓ c_{kℓ}(x) w_ℓ(x) + λ̲ w_k(x)` (the coupling evaluated at the touching point,
  as for parabolic systems in Definition 3.1.1). The book defines no separate notion for elliptic
  systems; this componentwise reading is the one of Definition 3.1.1. -/
theorem lamlou_lem_3_2_9 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x k l) {lam1 : ℝ}
    (hlam1 : IsObliqueSystemPrincipalEigenvalue Ω a b C p p0 lam1)
    {w : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hw_cont : ∀ k, ContinuousOn (w k) (closure Ω))
    (hw_pos : ∀ k, ∀ x ∈ closure Ω, 0 < w k x)
    (hw : ∀ k, IsObliqueGenSuperequilibrium Ω (a k) (b k) (fun _ => 0) (p k) (p0 k)
      (fun x _ _ => ∑ l, C x k l * w l x + lam * w k x) (w k)) :
    lam ≤ lam1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_3_2_9
      hK hset hC hp hp0 hcoop hlam1 hw_cont hw_pos hw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
