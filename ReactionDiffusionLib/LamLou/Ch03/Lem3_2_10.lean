/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_10

/-!
# Upper bound for the principal eigenvalue of cooperative systems (Lam–Lou, Lemma 3.2.10, p. 66)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 3.2.10
(p. 66). In the book: assume the hypotheses of Theorem 3.2.5, let `λ_1` be the principal
eigenvalue of the linear elliptic system (3.11), and let `w = (w_k)_{k=1}^K ∈ [C(Ω̄)]^K` be
nonnegative, with each `w_k` nonnegative and nontrivial, and a constant `λ̲` be such that `w` is
a generalized subsolution, i.e. (3.16) `L_k w_k ≤ c_{kℓ} w_ℓ + λ̄ w_k` in `Ω`, `k ≥ 1`,
`B_k w_k ≤ 0` on `∂Ω`, `k ≥ 1`, in the generalized sense. Then `λ_1 ≤ λ̄`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_3_2_10`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1, p. 59;
  Theorem 3.2.5, p. 64; Lemma 3.2.10, p. 66; Definition 1.2.2, p. 10.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 3.2.10** (p. 66). In the book: assume the hypotheses of Theorem 3.2.5, let
`λ_1` be the principal eigenvalue of the linear elliptic system (3.11), and let
`w = (w_k)_{k=1}^K ∈ [C(Ω̄)]^K` be nonnegative, with each `w_k` nonnegative and nontrivial, and a
constant `λ̲` be such that `w` is a generalized subsolution, i.e. (3.16)
`L_k w_k ≤ c_{kℓ} w_ℓ + λ̄ w_k` in `Ω`, `k ≥ 1`, `B_k w_k ≤ 0` on `∂Ω`, `k ≥ 1`, in the
generalized sense. Then `λ_1 ≤ λ̄`.

Encoding.
* "The assumptions of Theorem 3.2.5": the hypotheses of the theorem `lamlou_thm_3_2_5`, verbatim
  (`K ≥ 1`, setting per `k` with `c = 0`, `c_{kℓ} ∈ C(Ω̄)`, `p_k`, `p_k^0` Lipschitz on `∂Ω`,
  `inf_Ω c_{kℓ} > 0` for `k ≠ ℓ` as `∃ ε > 0`).
* "`λ_1` the principal eigenvalue of (3.11)": `IsObliqueSystemPrincipalEigenvalue … λ_1`
  (items 1–4 of Theorem 3.2.5).
* The constant (printed `λ̲` in the text, `λ̄` in (3.16) and the conclusion) is `lam`;
  `w_k ∈ C(Ω̄)`, `w_k ≥ 0` on `Ω̄` for every `k`; "nontrivial" read as `w ≢ 0` on `Ω̄` (some
  component nonzero somewhere), which is weaker than every `w_k ≢ 0` (stronger lemma; true by
  the same proof).
* (3.16) in the generalized sense: Definition 1.2.2 (p. 10) for each component, i.e.
  `IsObliqueGenSubequilibrium` for `(L_k, B_k)` (`c = 0`) with right-hand side
  `f(x, s, ξ) = ∑_ℓ c_{kℓ}(x) w_ℓ(x) + λ̄ w_k(x)` (the coupling evaluated at the touching point,
  as for parabolic systems in Definition 3.1.1). The book defines no separate notion for elliptic
  systems; this componentwise reading is the one of Definition 3.1.1. -/
theorem lamlou_lem_3_2_10 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    (hw_nonneg : ∀ k, ∀ x ∈ closure Ω, 0 ≤ w k x) (hw_ne : ∃ k, ∃ x ∈ closure Ω, w k x ≠ 0)
    (hw : ∀ k, IsObliqueGenSubequilibrium Ω (a k) (b k) (fun _ => 0) (p k) (p0 k)
      (fun x _ _ => ∑ l, C x k l * w l x + lam * w k x) (w k)) :
    lam1 ≤ lam :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_3_2_10
      hK hset hC hp hp0 hcoop hlam1 hw_cont hw_nonneg hw_ne hw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
