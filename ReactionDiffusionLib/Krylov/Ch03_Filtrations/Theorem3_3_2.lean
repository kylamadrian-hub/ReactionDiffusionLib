/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CylMaximal
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.BallMaximal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.Proof.Krylov_3_3_2

/-!
# Krylov, Theorem 3.3.2 (p. 88)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 88: "**2. Theorem.** Let `p ∈ (1,∞)` and `g ∈ 𝓛_p(ℝ^{d+1})` and `f ∈ 𝓛_p`. Then
`𝕄g ∈ 𝓛_p(ℝ^{d+1})`, `𝕄f ∈ 𝓛_p`, and
`‖𝕄g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g‖_{𝓛_p(ℝ^{d+1})}`, `‖𝕄f‖_{𝓛_p} ≤ N‖f‖_{𝓛_p}`, (2)
where the constants `N` are independent of `g` and `f`."

Encoding. `𝕄g`, `𝕄f` are `cylMaximal`, `ballMaximal` (`[0, ∞]`-valued); "`𝕄g ∈ 𝓛_p`" is
`MemLp` of the `[0, ∞]`-valued function (a.e.-measurable with finite `L_p` norm); `𝓛_p = 𝓛_p(ℝ^d)`;
functions are complex-valued. One constant serves both inequalities (equivalent: take the
larger of the two), chosen after `d, p` and before `f, g`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 3.3.2 (p. 88).** For `p ∈ (1,∞)` there is `N` such that for all
`g ∈ 𝓛_p(ℝ^{d+1})` and `f ∈ 𝓛_p(ℝ^d)`: `𝕄g ∈ 𝓛_p(ℝ^{d+1})`, `𝕄f ∈ 𝓛_p(ℝ^d)` and (2) holds. -/
theorem krylov_thm_3_3_2 (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤) :
    ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        MemLp (cylMaximal g) p volume ∧
          eLpNorm (cylMaximal g) p volume ≤ N * eLpNorm g p volume) ∧
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        MemLp (ballMaximal f) p volume ∧
          eLpNorm (ballMaximal f) p volume ≤ N * eLpNorm f p volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_3_3_2 d hp hp'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
