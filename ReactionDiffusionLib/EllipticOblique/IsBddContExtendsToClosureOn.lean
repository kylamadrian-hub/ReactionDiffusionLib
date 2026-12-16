/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Bounded continuous functions extending continuously to `Ω̄`

The condition imposed on a function and each of its derivatives in Krylov's classes `C^k(Ω̄)`:
bounded and continuous in `Ω`, with an extension continuous in `Ω̄` (Krylov, Preface, p. xvi,
and §1.3, p. 8). The carrier is any topological space; functions are complex-valued.

## Main definitions

* `ReactionDiffusionLib.EllipticOblique.IsBddContExtendsToClosureOn`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Preface,
  p. xvi, and §1.3, p. 8.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique

/-- `g` is bounded and continuous in `Ω` and extends to a function continuous in `Ω̄`
(Krylov, p. 8: "`u` and `D^α u` extend to functions continuous in `Ω̄`"; the boundedness is the
finite `C^k(Ω)` norm, Preface p. xvi). The elliptic, carrier-generic analogue of
`ReactionDiffusionLib.Krylov.IsBddContExtendsToClosure`. -/
def IsBddContExtendsToClosureOn {X : Type*} [TopologicalSpace X] (Ω : Set X) (g : X → ℂ) :
    Prop :=
  (∃ C : ℝ, ∀ x ∈ Ω, ‖g x‖ ≤ C) ∧ ContinuousOn g Ω ∧
    ∃ G : X → ℂ, ContinuousOn G (closure Ω) ∧ Set.EqOn G g Ω

end ReactionDiffusionLib.EllipticOblique

end
