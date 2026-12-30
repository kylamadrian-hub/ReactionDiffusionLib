/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Assumption (L3): uniform superlinear lower bound on `L`

Calvez–Lam (arXiv:1809.05317v1), p. 4: "We need two supplementary conditions, to be satisfied
locally in `I ∈ (−J, J)` for any constant `J > 0`:
(L3): There exist a constant `C_Θ`, and a super-linear function `Θ : ℝ₊ → ℝ₊` so that
`(∀ I, x, v) ∈ (−J, J) × ℝᵈ × ℝᵈ   L(I, x, v) ≥ Θ(|v|) − C_Θ`, `lim_{r→+∞} Θ(r)/r = +∞`."

Encoding: for every `J > 0` there are `C_Θ > 0` and `Θ` (depending on `J`; `C_Θ > 0` is no
restriction, since `C_Θ` may be enlarged); `Θ : ℝ → ℝ` with `Θ ≥ 0` on `[0, ∞)` (only these values
are used).

## Main definitions

* `CalvezLam.SatisfiesL3`

## References

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1, 2018.
-/

@[expose] public section

namespace CalvezLam

open Filter

/-- Assumption (L3) of Calvez–Lam (p. 4): for every `J > 0` there are a constant `C_Θ > 0`
and a superlinear `Θ : ℝ₊ → ℝ₊` with `L(I, x, v) ≥ Θ(|v|) − C_Θ` for `I ∈ (−J, J)`, `x, v ∈ ℝᵈ`. -/
def SatisfiesL3 {d : ℕ} (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ J > (0 : ℝ), ∃ CΘ > (0 : ℝ), ∃ Θ : ℝ → ℝ, (∀ r, 0 ≤ r → 0 ≤ Θ r) ∧
    Tendsto (fun r => Θ r / r) atTop atTop ∧
    ∀ I ∈ Set.Ioo (-J) J, ∀ x v : EuclideanSpace ℝ (Fin d), Θ ‖v‖ - CΘ ≤ L I x v

end CalvezLam
