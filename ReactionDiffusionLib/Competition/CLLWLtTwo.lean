/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
import ReactionDiffusionLib.Proof.Competition_CLLWLtTwo

/-!
# The minimal speed of Lotka–Volterra traveling waves is less than `2`

For `u_t = u_xx + u(1 − u − av)`, `v_t = dv_xx + rv(1 − v − bu)` with `d, r > 0`, `0 < a < 1`,
`b > 0`, the least speed `c⋆` of monotone traveling waves connecting `(u⋆, v⋆)` (at `−∞`) to
`(0, 1)` (at `+∞`) satisfies `c⋆ < 2`.

K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Theorem 3.4: "Then `c⋆ < 2`", where
`c⋆ = inf{c > 0 : (1.1)–(1.2) has a monotone solution with 0 ≤ U ≤ u⋆, v⋆ ≤ V ≤ 1}` (1.4).

## Main statements

* `ReactionDiffusionLib.Competition.cLLW_lt_two`
-/

public section

namespace ReactionDiffusionLib.Competition

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Theorem 3.4 of the note, `c⋆ < 2`.** "Then `c⋆ < 2`", for all `d, r > 0`,
`0 < a < 1`, `b > 0`. Here `c⋆` is "`inf{c > 0 : (1.1)–(1.2) has a monotone solution with
0 ≤ U ≤ u⋆, v⋆ ≤ V ≤ 1}`" (1.4); `c⋆ < 2` is expressed without naming `c⋆`: some speed `0 < c < 2`
carries a traveling wave connecting `(u⋆, v⋆)` to `(0, 1)` with `U, V ≥ 0` and `U' < 0 < V'`,
the wave class of the existence conjunct of `exists_minimal_lvWave_speed`. -/
theorem cLLW_lt_two {d r a b : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) :
    ∃ c, 0 < c ∧ c < 2 ∧ ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.cLLW_lt_two hd hr ha₀ ha₁ hb₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Competition

end
-- FROZEN_ANCHOR_SUFFIX_END
