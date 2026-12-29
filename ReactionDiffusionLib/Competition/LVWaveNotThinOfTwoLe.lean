/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReactionDiffusionLib.Proof.Competition_LVWaveNotThinOfTwoLe

/-!
# Lotka–Volterra traveling waves of speed at least `2` are not thin

For `u_t = u_xx + u(1 − u − av)`, `v_t = dv_xx + rv(1 − v − bu)` with `d, r > 0`, `0 < a < 1`,
`b > 0`: for a monotone traveling wave of speed `c ≥ 2` with `0 ≤ U ≤ u⋆`, `v⋆ ≤ V ≤ 1`,
`U(ξ)e^{ν(c)ξ}` does not tend to `0` as `ξ → ∞`, where `ν(c) = (c − √(c² − 4))/2`.

K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Lemma 3.3.

## Main statements

* `ReactionDiffusionLib.Competition.lvWave_not_thin_of_two_le`
-/

public section

namespace ReactionDiffusionLib.Competition

open Filter Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lemma 3.3 of the note (optional supporting statement).** "Let `c ≥ 2`, and let `(U, V)` be
a monotone solution of (1.1)–(1.2) with `0 ≤ U ≤ u⋆` and `v⋆ ≤ V ≤ 1`. Then `U(ξ)e^{ν(c)ξ}` does
not tend to `0` as `ξ → ∞`", where `ν(c) = (c − √(c² − 4))/2` (3.2). "Monotone": `U`
nonincreasing, `V` nondecreasing. -/
theorem lvWave_not_thin_of_two_le {d r a b c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hc : 2 ≤ c)
    (hw : IsLVTravelingWave d r a b c U V) (hU : Antitone U) (hV : Monotone V)
    (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) (hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1) :
    ¬ Tendsto (fun ξ ↦ U ξ * Real.exp ((c - Real.sqrt (c ^ 2 - 4)) / 2 * ξ)) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lvWave_not_thin_of_two_le
      hd hr ha₀ ha₁ hb₀ hc hw hU hV hUb hVb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Competition

end
-- FROZEN_ANCHOR_SUFFIX_END
