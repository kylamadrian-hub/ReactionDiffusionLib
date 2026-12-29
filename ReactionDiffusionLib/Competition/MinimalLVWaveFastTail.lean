/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReactionDiffusionLib.Proof.Competition_MinimalLVWaveFastTail

/-!
# Fast tail of a pushed minimal Lotka–Volterra traveling wave

For `u_t = u_xx + u(1 − u − av)`, `v_t = dv_xx + rv(1 − v − bu)` with `d, r > 0`, `0 < a < 1`,
`b > 0`: if the least speed `c⋆` of monotone traveling waves exceeds the linear speed
`c_L = 2√(1 − a)`, then every monotone wave of speed `c⋆` decays at the fast rate,
`U'(ξ)/U(ξ) → −λ₊(c⋆)` as `ξ → +∞`, with `λ₊(c) = (c + √(c² − 4(1 − a)))/2`.

K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Proposition 3.2. This is Conjecture 1 of
L. Roques, Y. Hosono, O. Bonnefon, T. Boivin, J. Math. Biol. 71 (2015), here for all `b > 0`.

## Main statements

* `ReactionDiffusionLib.Competition.minimal_lvWave_fast_tail`
-/

public section

namespace ReactionDiffusionLib.Competition

open Filter Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Proposition 3.2 of the note, the conjecture of Roques, Hosono, Bonnefon and Boivin
(J. Math. Biol. 71 (2015), Conjecture 1), for all `b > 0`: fast tail of a pushed minimal wave.**
If `c⋆ > c_L = 2√(1 − a)`, then every monotone solution of (1.1)–(1.2) with `c = c⋆`,
`0 ≤ U ≤ u⋆` and `v⋆ ≤ V ≤ 1` satisfies `U'(ξ)/U(ξ) → −λ₊(c⋆)` as `ξ → +∞`, where
`λ₊(c) = (c + √(c² − 4(1 − a)))/2` (3.2). `c⋆` is not named: `c` is a lower bound of the speeds
in (1.4) and carries the wave `(U, V)` of that class, so `c = c⋆`. -/
theorem minimal_lvWave_fast_tail {d r a b c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d)
    (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hpushed : 2 * Real.sqrt (1 - a) < c)
    (hmin : ∀ (c' : ℝ) (U' V' : ℝ → ℝ), 0 < c' → IsLVTravelingWave d r a b c' U' V' →
      Antitone U' → Monotone V' → (∀ ξ, 0 ≤ U' ξ ∧ U' ξ ≤ lvUStar a b) →
      (∀ ξ, lvVStar a b ≤ V' ξ ∧ V' ξ ≤ 1) → c ≤ c')
    (hw : IsLVTravelingWave d r a b c U V) (hU : Antitone U) (hV : Monotone V)
    (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ lvUStar a b) (hVb : ∀ ξ, lvVStar a b ≤ V ξ ∧ V ξ ≤ 1) :
    Tendsto (fun ξ ↦ deriv U ξ / U ξ) atTop
      (𝓝 (-((c + Real.sqrt (c ^ 2 - 4 * (1 - a))) / 2))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.minimal_lvWave_fast_tail
      hd hr ha₀ ha₁ hb₀ hpushed hmin hw hU hV hUb hVb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Competition

end
-- FROZEN_ANCHOR_SUFFIX_END
