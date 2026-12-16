/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.EuclBall

/-!
# Parabolic cylinders `Q_r(t,x)` (Krylov, §3.3, p. 87; Chapter 4, p. 93)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 87: "`ℚ` is the collection of cylinders `Q_r(t,x) = (t, t + r²) × B_r(x)`,
`(t,x) ∈ ℝ^{d+1}`, `r ∈ (0,∞)`". The same cylinders are used in Chapter 4 (p. 93), with
`Q_r = Q_r(0,0)`. Points of `ℝ^{d+1}` are `(t, x)`, encoded as `ℝ × (Fin d → ℝ)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- **Krylov, p. 87.** The cylinder `Q_r(t,x) = (t, t + r²) × B_r(x)`. -/
def parabolicCylinder {d : ℕ} (r : ℝ) (z : ℝ × (Fin d → ℝ)) : Set (ℝ × (Fin d → ℝ)) :=
  Set.Ioo z.1 (z.1 + r ^ 2) ×ˢ euclBall z.2 r

end ReactionDiffusionLib.Krylov

end
