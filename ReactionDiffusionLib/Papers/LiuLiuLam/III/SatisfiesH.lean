/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SimExpAtTop
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Hypotheses `(H_∞)` and `(H_λ)` on the initial data

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), p. 3: "(H_∞) For `i = 1,2,3`, `u_{i,0} ∈ C(ℝ; [0,1])` is non-trivial
and has compact support. (H_λ) For `i = 1,2`, `u_{i,0} ∈ C(ℝ; [0,1])` is non-trivial and has compact
support, and the initial data `u_{3,0} ∈ C(ℝ; [0,1])` satisfies `u_{3,0}(x) > 0` for all `x ∈ ℝ`,
and `0 < liminf_{x→∞} e^{λx}u_{3,0}(x) ≤ limsup_{x→∞} e^{λx}u_{3,0}(x) < ∞` for some `λ ∈ (0,∞)`."
Definition 1.4 uses `(H_λ)` for `λ ∈ (0,∞]`, `(H_∞)` being the case `λ = ∞`.

The exponential condition is `LiuLiuLam.II.simExpAtTop` (same formula, Liu–Liu–Lam II, p. 5).

## Main definitions

* `LiuLiuLam.III.SatisfiesH`
-/

@[expose] public section

namespace LiuLiuLam.III

open scoped ENNReal

/-- **`(H_λ)` for `λ = lam ∈ (0,∞]`** (p. 3): for `lam = ∞` it is `(H_∞)` (all three data
continuous, `[0,1]`-valued, `≢ 0`, compactly supported); for finite `lam` the first two data are as
in `(H_∞)` and `u_{3,0}` is continuous, `[0,1]`-valued, strictly positive and `∼ e^{−lam·x}` at
`+∞`. -/
def SatisfiesH (lam : ℝ≥0∞) (u₀ : Fin 3 → ℝ → ℝ) : Prop :=
  (∀ i, Continuous (u₀ i) ∧ ∀ x, u₀ i x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ i : Fin 3, i ≠ 2 → u₀ i ≠ 0 ∧ HasCompactSupport (u₀ i)) ∧
    if lam = ∞ then u₀ 2 ≠ 0 ∧ HasCompactSupport (u₀ 2)
    else (∀ x, 0 < u₀ 2 x) ∧ LiuLiuLam.II.simExpAtTop (u₀ 2) lam.toReal

end LiuLiuLam.III

end
