/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReactionDiffusionLib.Competition.Internal.CLLW.FastTail

/-!
# Provider of the note's Proposition 3.2 (fast tail of a pushed minimal wave)

Registered in `frozen-manifest.json` as the provider of the frozen theorem
`ReactionDiffusionLib.Competition.minimal_lvWave_fast_tail`; it exports
`ReactionDiffusionLib.Proof.minimal_lvWave_fast_tail` with exactly the type of that statement.

Proof: `Internal.minimal_lvWave_fast_tail_aux` (tail dichotomy, Lemma 3.7, and Proposition 3.9:
a slow tail would give a monotone wave of a smaller speed).

## References

* K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Proposition 3.2.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter Topology

/-- **Note, Proposition 3.2 (provider).** If `c > 2√(1 − a)` is a lower bound of the speeds of
monotone waves and carries a monotone wave `(U, V)`, then `U'/U → −λ₊(c)` at `+∞`. -/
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
  Competition.Internal.minimal_lvWave_fast_tail_aux hd hr ha₀ ha₁ hb₀ hpushed hmin hw hU hV
    hUb hVb

end ReactionDiffusionLib.Proof

end
