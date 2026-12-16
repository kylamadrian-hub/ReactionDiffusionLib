/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicPartition
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CylSharp
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.BallSharp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import ReactionDiffusionLib.Proof.Krylov_3_3_1

/-!
# Krylov, Theorem 3.3.1 (Fefferman–Stein) (p. 87)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 87: "Let `g^#` be the dyadic sharp function of `g` associated with the filtration
`(ℂ_n, n ∈ ℤ)` of parabolic dyadic cubes from Example 1.3. [...]
**1. Theorem** (Fefferman–Stein). Let `g ∈ 𝓛_{1,loc}(ℝ^{d+1})`; then `g^# ≤ N g^♯`, where the
constant `N` is independent of `g`. In particular, owing to Theorem 2.10, if `p ∈ (1,∞)`,
`g ∈ 𝓛_p(ℝ^{d+1})`, and `f ∈ 𝓛_p`, then
`‖g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^♯‖_{𝓛_p(ℝ^{d+1})}`, `‖f‖_{𝓛_p} ≤ N‖f^♯‖_{𝓛_p}`,
where `N` is independent of `f` and `g`."

Encoding.
* `g^#` is `dyadicSharp` for Lebesgue measure and the parabolic dyadic partitions
  (Example 3.1.3); `g^♯`, `f^♯` are `cylSharp`, `ballSharp` (p. 87, (1)); `𝓛_p = 𝓛_p(ℝ^d)`.
  Functions are complex-valued.
* `g ∈ 𝓛_{1,loc}(ℝ^{d+1})` is read as local integrability (integrability on compact sets),
  which is implied by the chapter's `𝓛_{1,loc}` (integrability on sets of finite measure,
  p. 73); the inequality `g^# ≤ N g^♯` holds at every point.
* The constant of the pointwise inequality is chosen before `g`; in the second part one `N`
  (depending on `p`) serves both inequalities and is chosen before `f` and `g`.
* The second inequality `‖f‖_{𝓛_p} ≤ N‖f^♯‖_{𝓛_p}` is stated for `d ≥ 1` (for `d = 0`, `ℝ^0`
  is a point of measure 1, every `f` is constant, `f^♯ = 0`, and the inequality fails for
  `f ≠ 0`; the chapter's standing assumption `μ(Ω) = ∞`, p. 73, which Theorem 2.10 is applied
  under, requires `d ≥ 1` for `Ω = ℝ^d`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 3.3.1 (p. 87).** There is `N` with `g^# ≤ N g^♯` for every
`g ∈ 𝓛_{1,loc}(ℝ^{d+1})`; and for `p ∈ (1,∞)` there is `N` with
`‖g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^♯‖_{𝓛_p(ℝ^{d+1})}` for every `g ∈ 𝓛_p(ℝ^{d+1})` and, if `d ≥ 1`,
`‖f‖_{𝓛_p} ≤ N‖f^♯‖_{𝓛_p}` for every `f ∈ 𝓛_p(ℝ^d)`. -/
theorem krylov_thm_3_3_1 (d : ℕ) :
    (∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℂ, LocallyIntegrable g volume → ∀ z,
      dyadicSharp volume (parabolicDyadicPartition d) g z ≤ N * cylSharp g z) ∧
    ∀ p : ℝ≥0∞, 1 < p → p < ⊤ → ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        eLpNorm g p volume ≤ N * eLpNorm (cylSharp g) p volume) ∧
      (0 < d → ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        eLpNorm f p volume ≤ N * eLpNorm (ballSharp f) p volume) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_3_3_1 d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
