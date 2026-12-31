/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch03.IsPerronFrobeniusEigenvalue
import ReactionDiffusionLib.Proof.LamLou_3_2_7

/-!
# The Perron–Frobenius eigenvalue as a spectral radius (Lam–Lou, Remark 3.2.7, p. 65)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 3.2.7
(p. 65). In the book: if in addition `c_{ii} ≥ 0` for all `i`, then `Λ₁(C)` equals the spectral
radius of `C`, `Λ₁(C) = lim_{m→∞} ‖C^m‖^{1/m}`, for any matrix norm `‖ · ‖`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_3_2_7`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  3.2.6 and Remark 3.2.7, p. 65.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Filter Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 3.2.7** (p. 65). In the book: if in addition `c_{ii} ≥ 0` for all `i`, then
`Λ₁(C)` equals the spectral radius of `C`, `Λ₁(C) = lim_{m→∞} ‖C^m‖^{1/m}`, for any matrix norm
`‖ · ‖`.

Encoding.
* "In addition" to the hypotheses of Theorem 3.2.6 (`N ≥ 1`, `cᵢⱼ ≥ 0` for `i ≠ j`, as in the
  theorem `lamlou_thm_3_2_6`): `cᵢᵢ ≥ 0` for all `i`.
* `Λ₁(C)` is any `Λ` with `IsPerronFrobeniusEigenvalue C Λ` (it exists by Theorem 3.2.6 and is
  unique).
* "Any matrix norm": any norm `q` on the real vector space of `N × N` matrices (a seminorm, with
  `q A = 0 → A = 0`); submultiplicativity is not assumed (the limit is the same for all norms,
  which are equivalent in finite dimension).
* `‖C^m‖^{1/m}` is `q (C ^ m) ^ (1 / m)` (`Real.rpow`, base `≥ 0`); the term `m = 0`
  (`1 / 0 = 0`) does not affect the limit. -/
theorem lamlou_rem_3_2_7 {N : ℕ} (hN : 1 ≤ N) (C : Matrix (Fin N) (Fin N) ℝ)
    (hC : ∀ i j, i ≠ j → 0 ≤ C i j) (hCd : ∀ i, 0 ≤ C i i) {Λ : ℝ}
    (hΛ : IsPerronFrobeniusEigenvalue C Λ) (q : Seminorm ℝ (Matrix (Fin N) (Fin N) ℝ))
    (hq : ∀ A, q A = 0 → A = 0) :
    Tendsto (fun m : ℕ => q (C ^ m) ^ (1 / (m : ℝ))) atTop (𝓝 Λ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_3_2_7 hN C hC hCd hΛ q hq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
