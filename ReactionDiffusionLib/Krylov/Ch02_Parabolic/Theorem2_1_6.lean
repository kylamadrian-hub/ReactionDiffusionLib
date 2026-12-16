/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.TimeDeriv
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.SpaceDeriv2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Proof.Krylov_2_1_6

/-!
# Krylov, Theorem 2.1.6 (p. 50)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 50:
"**6. Theorem.** The set `(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` is dense in `L_p(ℝ^{d+1})` for any
`p ∈ [1,∞)`."

`λ > 0` is the standing assumption of §2.1 (p. 45: "where `λ > 0` is a fixed number").
`C_0^∞(ℝ^{d+1})` is the set of infinitely differentiable (complex) functions with compact support
(p. 46, Warning; Preface p. xv). `(∂_t + Δ − λ)φ = ∂_t φ + Σ_i D_i D_i φ − λφ` with classical
derivatives (`dTc`, `dXXc`).

Encoding. Density in `L_p(ℝ^{d+1})` is stated in its metric form: every `f ∈ L_p(ℝ^{d+1})` is
approximated in the `L_p` norm by `(∂_t + Δ − λ)φ`, `φ ∈ C_0^∞(ℝ^{d+1})`, to any accuracy
`ε > 0` (equivalent to density of the set of their classes in `L_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal ContDiff

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 2.1.6 (p. 50).** Let `λ > 0` and `p ∈ [1,∞)`. For every
`f ∈ L_p(ℝ^{d+1})` and `ε > 0` there is `φ ∈ C_0^∞(ℝ^{d+1})` with
`‖(∂_t + Δ − λ)φ − f‖_{L_p(ℝ^{d+1})} < ε`. -/
theorem krylov_thm_2_1_6 (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p < ⊤) (f : ℝ × (Fin d → ℝ) → ℂ) (hf : MemLp f p volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      eLpNorm (fun z => dTc φ z + ∑ i, dXXc φ i i z - (lam : ℂ) * φ z - f z) p volume <
        ENNReal.ofReal ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_2_1_6 d hlam hp hp' f hf hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
