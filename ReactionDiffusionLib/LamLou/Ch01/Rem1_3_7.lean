/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.Proof.LamLou_1_3_7

/-!
# A positive eigenfunction determines the principal eigenvalue (Lam–Lou, Remark 1.3.7, p. 15)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
1.3.7: by Theorem 1.3.6, if for some `μ_0 ∈ ℝ` the problem `L w = μ_0 w` in `Ω`, `B w = 0` on
`∂Ω` has a positive solution, then `μ_0` must be the principal eigenvalue of (1.23).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_3_7`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
  1.3.7, p. 15.
-/

public section

namespace ReactionDiffusionLib.LamLou

open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.3.7** (p. 15). In the book: by Theorem 1.3.6, if for some `μ_0 ∈ ℝ`
the problem `L w = μ_0 w` in `Ω`, `B w = 0` on `∂Ω` has a positive solution, then `μ_0` must be
the principal eigenvalue of (1.23).

Encoding.
* Hypotheses of Theorem 1.3.6 as in `lamlou_thm_1_3_6` (standing setting, and `p`, `p_0`
  Lipschitz on `∂Ω`).
* "Solution" in the strong sense (`IsObliqueStrongSolution`); "positive" is `w > 0` in `Ω`.
* "`μ_0` is the principal eigenvalue" is `IsObliquePrincipalEigenvalue … μ_0` (items 1–4 of
  Theorem 1.3.6). -/
theorem lamlou_rem_1_3_7 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω))
    {μ0 : ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : IsObliqueStrongSolution Ω a b c p p0 w (fun x => μ0 * w x))
    (hw_pos : ∀ x ∈ Ω, 0 < w x) :
    IsObliquePrincipalEigenvalue Ω a b c p p0 μ0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_3_7 hset hp hp0 hw hw_pos
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
