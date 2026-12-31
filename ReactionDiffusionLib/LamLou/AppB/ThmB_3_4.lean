/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
import ReactionDiffusionLib.Proof.LamLou_B_3_4

/-!
# The inhomogeneous equation `λx − Tx = h` (Lam–Lou, Theorem B.3.4, p. 259)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Theorem B.3.4. In the book: assume the hypotheses of Theorem B.3.2 and let `h ∈ K \ {0}`.
1. For `λ > r(T)`, (B.4) has exactly one solution `x`, and this `x` lies in `Int K`.
2. For `λ ≤ r(T)`, (B.4) has no solution in `K`.
3. For `λ ≥ r(T)`, (B.4) has no solution in `X \ K`.
Here (B.4) is `λx − Tx = h` in `X` (p. 258).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_B_3_4`
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem B.3.4** (p. 259). In the book: assume the hypotheses of Theorem B.3.2 and
let `h ∈ K \ {0}`.
1. For `λ > r(T)`, (B.4) has exactly one solution `x`, and this `x` lies in `Int K`.
2. For `λ ≤ r(T)`, (B.4) has no solution in `K`.
3. For `λ ≥ r(T)`, (B.4) has no solution in `X \ K`.
(B.4): `λx − Tx = h` in `X`.

Encoding.
* The hypotheses of Theorem B.3.2: `X` a real Banach space, `K` a solid cone, `T : X →L[ℝ] X`
  compact with `T(K \ {0}) ⊂ Int K`. (No `X ≠ {0}` is needed: each assertion has
  `h ∈ K \ {0}`.)
* `λ` is real (it is compared with `r(T) = gelfandRadius T`, the limit (B.1),
  `tendsto_gelfandRadius`). "No solution in `X \ K`": no `x ∉ K` solves (B.4). -/
theorem lamlou_thm_B_3_4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K : Set X} (hK : IsSolidCone K) {T : X →L[ℝ] X}
    (hT : IsCompactOperator T) (hTK : T '' (K \ {0}) ⊆ interior K) :
    (∀ lam : ℝ, gelfandRadius T < lam → ∀ h ∈ K \ {0},
      (∃! x : X, lam • x - T x = h) ∧ ∀ x : X, lam • x - T x = h → x ∈ interior K) ∧
    (∀ lam : ℝ, lam ≤ gelfandRadius T → ∀ h ∈ K \ {0}, ∀ x ∈ K, lam • x - T x ≠ h) ∧
    (∀ lam : ℝ, gelfandRadius T ≤ lam → ∀ h ∈ K \ {0}, ∀ x : X, x ∉ K → lam • x - T x ≠ h) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_B_3_4 hK hT hTK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
