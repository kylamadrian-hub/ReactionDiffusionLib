/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.EuclBall
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The maximal function `𝕄f` on `ℝ^d` (Krylov, §3.3, p. 87)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 87: "One obtains the corresponding 'elliptic' counterparts of these functions by taking `g`
independent of `t` and one easily sees that `𝕄g(x) = sup_{B∈𝔹:x∈B} ⨍_B |g(y)| dy`, [...] where
`𝔹` is the collection of balls in `ℝ^d`".

Encoding. The supremum runs over `r > 0` and centres `c` with `x ∈ B_r(c)`; averages in
`[0, ∞]` (lower averages). Functions are complex-valued.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

/-- **Krylov, §3.3 (p. 87).** `𝕄f(x) = sup_{B∈𝔹:x∈B} ⨍_B |f(y)| dy`. -/
noncomputable def ballMaximal {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : Fin d → ℝ) (_ : x ∈ euclBall c r), ⨍⁻ y in euclBall c r, ‖f y‖ₑ

end ReactionDiffusionLib.Krylov

end
