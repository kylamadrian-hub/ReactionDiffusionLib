/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReactionDiffusionLib.Proof.Competition_ExistsMinimalLVWaveSpeed

/-!
# The minimal speed of traveling waves of the Lotka–Volterra competition system

For `u_t = u_xx + u(1 − u − av)`, `v_t = dv_xx + rv(1 − v − bu)` with `0 < a < 1`, `b > 0`, the
speeds of nonnegative traveling waves connecting `(u⋆, v⋆)` (at `−∞`) to `(0, 1)` (at `+∞`) form
a closed half-line `[c⋆, ∞)` with `2√(1 − a) ≤ c⋆ ≤ 2`. Here `(u⋆, v⋆) = (1, 0)` if `b ≥ 1` and
`(u⋆, v⋆)` is the coexistence state if `b < 1`.

A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling wave solutions of parabolic systems*,
Transl. Math. Monogr. 140, AMS 1994, Chapter 3, §4.2, Theorem 4.2 (pp. 178–182): "for all `c ≥ L*`
there exists a monotonically decreasing solution of system (1.3) satisfying the conditions (1.4).
When `c < L*`, such solutions do not exist" (monotone systems, monostable case; here in the
variables `(U, 1 − V)`). That theorem concerns monotonically decreasing solutions; the statement
about all nonnegative waves uses in addition that nonnegative waves are strictly monotone
(É. Bouin, K.-Y. Lam, C.-H. Wu, arXiv:2610.26702, Theorem 1.7, for `b ≠ 1`).

The bounds, for `b > 1`: L. Girardin, K.-Y. Lam, arXiv:1803.00454v5, p. 2: "the spreading speed
`c_LLW` is the minimal speed of the monotonic traveling wave solutions", "`c_LLW ≥ 2√(1 − a)`",
"`c_LLW ≤ 2`". For `0 < a, b < 1`: Q. Liu, S. Liu, K.-Y. Lam, arXiv:1908.05025v2, Theorem 1.1,
a statement on the spreading speed: "there exists `c_LLW ∈ [2√(1 − a), 2]`". Both refer to
M. A. Lewis, B. Li, H. F. Weinberger, *Spreading speed and linear determinacy for two-species
competition models*, J. Math. Biol. 45 (2002).

## Main statements

* `ReactionDiffusionLib.Competition.exists_minimal_lvWave_speed`
-/

public section

namespace ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Minimal wave speed of the Lotka–Volterra competition system.** For `d, r > 0`, `0 < a < 1`,
`b > 0` there is `c⋆ ∈ [2√(1 − a), 2]` such that (i) for every `c ≥ c⋆` (in particular `c = c⋆`)
there is a traveling wave of speed `c` connecting `(u⋆, v⋆)` to `(0, 1)` with `U, V ≥ 0`,
`U' < 0 < V'`; (ii) every nonnegative traveling wave has speed `≥ c⋆`. Such a `c⋆` is unique: it is
the least speed of nonnegative waves (`c_LLW`). -/
theorem exists_minimal_lvWave_speed {d r a b : ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) :
    ∃ cStar : ℝ, 2 * Real.sqrt (1 - a) ≤ cStar ∧ cStar ≤ 2 ∧
      (∀ c : ℝ, cStar ≤ c → ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) ∧
      ∀ (c : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c U V → (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        cStar ≤ c :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Competition

end
-- FROZEN_ANCHOR_SUFFIX_END
