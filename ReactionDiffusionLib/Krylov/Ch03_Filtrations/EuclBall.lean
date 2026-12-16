/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Balls `B_r(x)` in `ℝ^d` (Krylov, §3.3, p. 87)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 87: "`Q_r(t,x) = (t, t + r²) × B_r(x)`" and "`𝔹` is the collection of balls in `ℝ^d`";
Preface, p. xiv: `|x|` is the Euclidean norm of `x ∈ ℝ^d`.

`B_r(x) = {y ∈ ℝ^d : |y − x| < r}` is the open ball, consistent with the open interval
`(t, t + r²)` in `Q_r(t,x)` (balls and spheres differ by a null set, so open or closed balls
give the same averages).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- `B_r(x) = {y ∈ ℝ^d : |y − x| < r}`, `|·|` the Euclidean norm (Krylov, p. 87). -/
def euclBall {d : ℕ} (x : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {y | Real.sqrt (∑ i, (y i - x i) ^ 2) < r}

end ReactionDiffusionLib.Krylov

end
