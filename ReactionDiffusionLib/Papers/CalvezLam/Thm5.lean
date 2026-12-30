/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.IsSolutionPair
public import ReactionDiffusionLib.Papers.CalvezLam.Lagrangian
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesG
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesH1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL1
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL2
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL3
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL4
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL5
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Proof.CalvezLam_Thm5

/-!
# Theorem 9 of arXiv:1809.05317v1: the pessimization principle (`I` is non-decreasing)

Calvez–Lam (arXiv:1809.05317v1), Theorem 9 (p. 13; numbered Theorem 5 in a later version of the
paper, hence the name `thm5`): "Under the assumptions (L1) - (L4), let `(u, I)` be the unique
solution pair `(u, I)` to (1.1). Assume, in addition, that
(L5): `(∀ I, x, v) L(I, x, v) ≥ L(I, x, 0)`. Then `I` is non-decreasing with respect to time."

Readings: standing `H ∈ 𝒞²`, (H1); `g` satisfies (G) (standing, p. 4; the setting in which the
pair is "unique", Theorems 1–2; the proof uses `u = V` from Theorem 2); "solution pair": `u` is a
locally Lipschitz viscosity solution of (1.1) and `I` is `BV`, the class in which the pair is
unique (Corollaries 3–4, pp. 5–6: "unique, in the class of locally Lipschitz viscosity solutions
`u`, and BV functions `I`"); "let `(u, I)` be the unique solution pair" = for any solution pair
(existence is not part of the claim); `I` is an a.e.-class in the paper (the proof picks the
right-continuous representative, p. 13), so "non-decreasing" = `I` agrees a.e. on `(0, T)` with a
function that is non-decreasing on `(0, T)` (the pointwise reading is false: changing `I` at one
time keeps a solution pair).

## Main statements

* `CalvezLam.thm5`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open MeasureTheory

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Calvez–Lam, Theorem 9 (pessimization principle).** Under (H1), (L1)–(L5) and (G), for every
solution pair `(u, I)` of (1.1), `I` coincides a.e. on `(0, T)` with a non-decreasing function. -/
theorem thm5 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hL5 : SatisfiesL5 (lagrangian H))
    (hg : SatisfiesG g)
    (h : IsSolutionPair H g T u I) :
    ∃ J : ℝ → ℝ, MonotoneOn J (Set.Ioo 0 T) ∧ I =ᵐ[volume.restrict (Set.Ioo 0 T)] J :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.CalvezLam.thm5
      H g T u I hH hH1 hL1 hL2 hL3 hL4 hL5 hg h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CalvezLam
-- FROZEN_ANCHOR_SUFFIX_END
