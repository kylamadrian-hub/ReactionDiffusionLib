/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The operator (9.1) applied to a strong solution (Gilbarg–Trudinger, p. 219)

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., Ch. 9,
p. 219: "For operators in the general form (9.1) `Lu = aⁱʲ(x)Dᵢⱼu + bⁱ(x)Dᵢu + c(x)u` with
coefficients `aⁱʲ, bⁱ, c`, where `i, j = 1, …, n`, defined on a domain `Ω ⊂ ℝⁿ` and a function
`f` on `Ω`, a strong solution of the equation (9.2) `Lu = f` is a twice weakly differentiable
function on `Ω` satisfying the equation (9.2) almost everywhere in `Ω`."

`Lu` is evaluated with the weak derivatives `Du i = Dᵢu`, `D2u i j = Dᵢⱼu` (summation
convention written out). Weak derivatives are unique up to null sets (p. 150), so `Lu` is
determined almost everywhere.

## Main definitions

* `ReactionDiffusionLib.GilbargTrudinger.strongOp`: `Lu(x) = aⁱʲDᵢⱼu + bⁱDᵢu + cu`.
-/

@[expose] public section

namespace ReactionDiffusionLib.GilbargTrudinger

/-- The operator (9.1) of Gilbarg–Trudinger (p. 219), `Lu = aⁱʲ Dᵢⱼ u + bⁱ Dᵢ u + c u`, evaluated
at `x` with the (weak) derivatives `Dᵢ u = Du i`, `Dᵢⱼ u = D2u i j`. -/
def strongOp {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c u : EuclideanSpace ℝ (Fin n) → ℝ) (Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, a x i j * D2u i j x + ∑ i, b x i * Du i x + c x * u x

end ReactionDiffusionLib.GilbargTrudinger

end
