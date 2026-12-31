/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_1_3_6

/-!
# Existence of the principal eigenvalue (Lam–Lou, Theorem 1.3.6, p. 15)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
1.3.6: if `a^{ij}, b^i, c, p^i, p^0` do not depend on time, the elliptic eigenvalue problem
(1.23), `L φ = μ φ` in `Ω`, `B φ = 0` on `∂Ω`, has a principal eigenvalue `μ_1`, meaning:
1. `μ_1` is a real, simple eigenvalue of (1.23);
2. `μ_1 < inf Re μ`, the infimum over the eigenvalues `μ ≠ μ_1` of (1.23);
3. an eigenfunction `φ_1` for `μ_1` can be chosen with `φ_1 > 0` in `Ω̄`;
4. an eigenvalue `μ` of "(2.1)" with a nonnegative eigenfunction equals `μ_1`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_3_6`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.3.6, p. 15; proof pp. 16–18.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.3.6** (p. 15). In the book: if `a^{ij}, b^i, c, p^i, p^0` do not depend
on time, the elliptic eigenvalue problem (1.23) has a principal eigenvalue `μ_1`, meaning:
1. `μ_1` is a real, simple eigenvalue of (1.23);
2. `μ_1 < inf Re μ`, the infimum over the eigenvalues `μ ≠ μ_1` of (1.23);
3. an eigenfunction `φ_1` for `μ_1` can be chosen with `φ_1 > 0` in `Ω̄`;
4. an eigenvalue `μ` of "(2.1)" with a nonnegative eigenfunction equals `μ_1`.

Encoding.
* The standing setting of Chapter 1 (§1.1) is `IsObliqueEllipticSetting`; items 1–4 are
  `IsObliquePrincipalEigenvalue` (eigenfunctions in the strong sense, `∩_{p>1} W^{2,p}(Ω)`,
  p. 14; complex eigenvalues through real and imaginary parts).
* `p` and `p_0` are assumed Lipschitz on `∂Ω`; Chapter 1 states no regularity of `p`, `p_0`.
  The `W^{2,p}` theory used in the proof (p. 16, "[30, Theorem 6.30]") is available here for
  Lipschitz `p`, `p_0` (`EllipticOblique.elliptic_obliqueRobin_W2p`). -/
theorem lamlou_thm_1_3_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) :
    ∃ μ1 : ℝ, IsObliquePrincipalEigenvalue Ω a b c p p0 μ1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_3_6 hset hp hp0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
