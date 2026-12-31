/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsObliqueSystemEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_4

/-!
# Principal eigenvalue of cooperative elliptic systems (Lam–Lou, Theorem 3.2.4, p. 63)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.2.4
(p. 63): if `a^{ij}, b^i, c, p^i, p^0` do not depend on time and `inf_Ω c_{kℓ} ≥ 0` for `k ≠ l`,
the elliptic eigenvalue problem (3.11), `L_k φ_k = c_{kℓ} φ_ℓ + λ φ_k` in `Ω`, `B_k φ_k = 0` on
`∂Ω`, has a principal eigenvalue `λ_1`: `λ_1` has the least real part among all eigenvalues of
(3.11), and an eigenfunction `(φ_k)` for it can be chosen componentwise nonnegative.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_2_4`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1, p. 59;
  §3.2.1, pp. 62–64.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.2.4** (p. 63). In the book: if `a^{ij}, b^i, c, p^i, p^0` do not depend
on time and `inf_Ω c_{kℓ} ≥ 0` for `k ≠ l`, the elliptic eigenvalue problem (3.11),
`L_k φ_k = c_{kℓ} φ_ℓ + λ φ_k` in `Ω`, `B_k φ_k = 0` on `∂Ω`, has a principal eigenvalue `λ_1`:
`λ_1` has the least real part among all eigenvalues of (3.11), and an eigenfunction `(φ_k)` for
it can be chosen componentwise nonnegative.

Encoding.
* The standing setting of §3.1 (p. 59) for each `k`, with time-independent coefficients:
  `IsObliqueEllipticSetting` for `L_k = −a_k^{ij} D_{ij} − b_k^j D_j` (no zero-order term,
  `c = 0`) and `B_k`. The printed "`a^{ij}, b^i, c, p^i, p^0`" is read as `a_k^{ij}, b_k^i,
  c_{kℓ}, p_k^i, p_k^0`. `c_{kℓ}` continuous on `Ω̄` (§3.1). `K ≥ 1` (`k = 1, …, K`).
* `p_k` and `p_k^0` Lipschitz on `∂Ω`, as in `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_6`
  (the book states no regularity beyond continuity).
* `inf_Ω c_{kℓ} ≥ 0` for `k ≠ ℓ`: `c_{kℓ} ≥ 0` on `Ω` (no `sInf`).
* "`λ_1` has the least real part among all eigenvalues": `λ_1` is a real eigenvalue (with the
  eigenfunction of the second clause) and `λ_1 ≤ Re μ` for every eigenvalue `μ ∈ ℂ`
  (`IsObliqueSystemEigenvalue`); the eigenfunction is real, `≢ 0`, componentwise `≥ 0` on
  `Ω̄`. -/
theorem lamlou_thm_3_2_4 {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 ≤ C x k l) :
    ∃ lam1 : ℝ,
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        (∃ k, ∃ x ∈ Ω, φ k x ≠ 0) ∧ (∀ k, ∀ x ∈ closure Ω, 0 ≤ φ k x) ∧
        ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
          (fun x => ∑ l, C x k l * φ l x + lam1 * φ k x)) ∧
      ∀ μ : ℂ, IsObliqueSystemEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_2_4 hK hset hC hp hp0 hcoop
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
