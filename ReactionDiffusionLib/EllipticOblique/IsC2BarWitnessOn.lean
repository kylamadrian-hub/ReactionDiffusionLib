/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.IsBddContExtendsToClosureOn
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The class `C^2(Ω̄)` with derivative witnesses

`v ∈ C^2(Ω̄)` for `Ω ⊆ ℝ^d`, with its classical first and second partial derivatives given as
witnesses (Krylov, Preface, p. xvi, and §1.3, p. 8).

## Main definitions

* `ReactionDiffusionLib.EllipticOblique.IsC2BarWitnessOn`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Preface,
  p. xvi, and §1.3, p. 8.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique

variable {d : ℕ}

/-- **Krylov, Preface p. xvi and p. 8: the class `C^2(Ω̄)`**, with the classical partial
derivatives as witnesses: at every point `x` of `Ω`, `vx i x = D_i v(x)` and
`vxx i j x = D_j D_i v(x) = v_{x^i x^j}(x)` (derivatives along the coordinate lines
`s ↦ x + s e_i`); `v`, `vx i`, `vxx i j` are bounded and continuous in `Ω` and extend to functions
continuous in `Ω̄`. The elliptic analogue of `ReactionDiffusionLib.Krylov.IsC12BarWitness`. -/
def IsC2BarWitnessOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (vx : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (vxx : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ i, ∀ x ∈ Ω,
    HasDerivAt (fun s : ℝ => v (x + s • EuclideanSpace.single i (1 : ℝ))) (vx i x) 0) ∧
  (∀ i j, ∀ x ∈ Ω,
    HasDerivAt (fun s : ℝ => vx i (x + s • EuclideanSpace.single j (1 : ℝ))) (vxx i j x) 0) ∧
  IsBddContExtendsToClosureOn Ω v ∧ (∀ i, IsBddContExtendsToClosureOn Ω (vx i)) ∧
  ∀ i j, IsBddContExtendsToClosureOn Ω (vxx i j)

end ReactionDiffusionLib.EllipticOblique

end
