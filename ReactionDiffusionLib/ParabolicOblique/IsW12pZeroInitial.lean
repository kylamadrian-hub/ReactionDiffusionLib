/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl

/-!
# Zero initial value in `W^{1,2}_p` on a cylinder (Krylov, Definition 2.5.1)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Definition 2.5.1 (p. 68), adapted from `(0, T) × ℝ^d` to a cylinder `(0, T) × Ω` over a spatial
set `Ω`. It encodes the initial condition `u(0) = 0` of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp_zeroInitial` and
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1, p. 68.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique

open ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- **Zero initial value in `W^{1,2}_p` (Krylov, GSM 96, Definition 2.5.1, p. 68, adapted to a
cylinder).** Krylov: "For `T ∈ (0, ∞)` and a function `u ∈ W^{1,2}_p(Ω)` we write
`u ∈ W̊^{1,2}_p(Ω)` if for the function `v` defined as `v(t, x) = u(t, x)` for `t ∈ (0, T)`,
`v(t, x) = 0` for `t ≤ 0`, we have `v ∈ W^{1,2}_p(ℝ^{d+1,c}_T)`" (there `Ω = (0, T) × ℝ^d`,
`ℝ^{d+1,c}_T = (−∞, T) × ℝ^d`). Here the base is a spatial set `Ω`: `(u, ut, ux, uxx)` is a
`W^{1,2}_p((0, T) × Ω)` tuple whose extension by zero to `t ≤ 0` is a `W^{1,2}_p((−∞, T) × Ω)`
tuple. Krylov defines it for `T ∈ (0, ∞)`; for `T ≤ 0` both cylinders meet `{t > 0}` in the
empty set and the predicate holds trivially (the theorems assume `0 < T`). -/
def IsW12pZeroInitial (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx ∧
    IsW12pSobolev p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T}) ((halfSpace d (0 : ℝ)).indicator u)
      ((halfSpace d (0 : ℝ)).indicator ut)
      (fun i => (halfSpace d (0 : ℝ)).indicator (ux i))
      (fun i j => (halfSpace d (0 : ℝ)).indicator (uxx i j))

end ReactionDiffusionLib.ParabolicOblique

end
