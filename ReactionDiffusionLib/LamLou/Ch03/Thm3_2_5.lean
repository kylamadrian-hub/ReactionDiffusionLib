/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemPrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_5

/-!
# Principal eigenvalue of cooperative elliptic systems, strong form (Lam–Lou, Theorem 3.2.5, p. 64)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.2.5
(p. 64). In the book: when `a^{ij}, b^i, c, p^i, p^0` do not depend on time and
`inf_Ω c_{kℓ} > 0` for `k ≠ l`, the elliptic eigenvalue problem (3.11) has a principal
eigenvalue `λ_1`, meaning:
1. `λ_1 ∈ ℝ` is a simple eigenvalue of (3.11);
2. `λ_1 < inf_{λ≠λ_1} Re λ`, the infimum over eigenvalues `λ` of (3.11);
3. an eigenfunction for `λ_1` may be taken strictly positive in `Ω̄_T`;
4. any eigenvalue `λ` of (3.11) with a nonnegative eigenfunction equals `λ_1`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_5`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1, p. 59;
  §3.2.1, pp. 62–64.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.2.5** (p. 64). In the book: when `a^{ij}, b^i, c, p^i, p^0` do not depend
on time and `inf_Ω c_{kℓ} > 0` for `k ≠ l`, the elliptic eigenvalue problem (3.11) has a
principal eigenvalue `λ_1`, meaning:
1. `λ_1 ∈ ℝ` is a simple eigenvalue of (3.11);
2. `λ_1 < inf_{λ≠λ_1} Re λ`, the infimum over eigenvalues `λ` of (3.11);
3. an eigenfunction for `λ_1` may be taken strictly positive in `Ω̄_T`;
4. any eigenvalue `λ` of (3.11) with a nonnegative eigenfunction equals `λ_1`.

Encoding.
* The standing setting of §3.1 (p. 59) for each `k`, with time-independent coefficients:
  `IsObliqueEllipticSetting` for `L_k = −a_k^{ij} D_{ij} − b_k^j D_j` (no zero-order term,
  `c = 0`) and `B_k`. The printed "`a^{ij}, b^i, c, p^i, p^0`" is read as `a_k^{ij}, b_k^i,
  c_{kℓ}, p_k^i, p_k^0`. `c_{kℓ}` continuous on `Ω̄` (§3.1). `K ≥ 1` (`k = 1, …, K`).
* `p_k` and `p_k^0` Lipschitz on `∂Ω`, as in `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_6`
  (the book states no regularity beyond continuity).
* `inf_Ω c_{kℓ} > 0` for `k ≠ ℓ`: some `ε > 0` with `ε ≤ c_{kℓ}` on `Ω` (no `sInf`).
* Items 1–4 are `IsObliqueSystemPrincipalEigenvalue` (item 3 on `Ω̄`; "nonnegative" in item 4
  read componentwise). -/
theorem lamlou_thm_3_2_5 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x k l) :
    ∃ lam1 : ℝ, IsObliqueSystemPrincipalEigenvalue Ω a b C p p0 lam1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_2_5 hK hset hC hp hp0 hcoop
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
