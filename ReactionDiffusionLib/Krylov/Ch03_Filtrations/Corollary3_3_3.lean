/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicPartition
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicPartition
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CylSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.BallSharp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.Proof.Krylov_3_3_3

/-!
# Krylov, Corollary 3.3.3 (p. 90)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 90: "Here is a result complementary to Theorem 1. **3. Corollary.** For `p ∈ (1,∞)` there
is a constant `N = N(d,p)` such that, for any `g ∈ 𝓛_p(ℝ^{d+1})` and `f ∈ 𝓛_p`, we have
`‖g^♯‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^#‖_{𝓛_p(ℝ^{d+1})}`, `‖f^♯‖_{𝓛_p} ≤ N‖f^#‖_{𝓛_p}`."

Encoding. `g^#` is the dyadic sharp function for the parabolic dyadic cubes of
Example 3.1.3 (p. 87); `f^#` is the dyadic sharp function for the dyadic cubes of `ℝ^d` of
Example 3.1.2 (the elliptic counterpart; implicit in the text). `g^♯`, `f^♯` are `cylSharp`,
`ballSharp`. Functions are complex-valued. `N = N(d,p)`: chosen after `d, p`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Corollary 3.3.3 (p. 90).** For `p ∈ (1,∞)` there is `N = N(d,p)` with
`‖g^♯‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^#‖_{𝓛_p(ℝ^{d+1})}` and `‖f^♯‖_{𝓛_p} ≤ N‖f^#‖_{𝓛_p}` for all
`g ∈ 𝓛_p(ℝ^{d+1})`, `f ∈ 𝓛_p(ℝ^d)`. -/
theorem krylov_cor_3_3_3 (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ⊤) :
    ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        eLpNorm (cylSharp g) p volume ≤
          N * eLpNorm (dyadicSharp volume (parabolicDyadicPartition d) g) p volume) ∧
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        eLpNorm (ballSharp f) p volume ≤
          N * eLpNorm (dyadicSharp volume (dyadicPartition d) f) p volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_cor_3_3_3 d hp hp'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
