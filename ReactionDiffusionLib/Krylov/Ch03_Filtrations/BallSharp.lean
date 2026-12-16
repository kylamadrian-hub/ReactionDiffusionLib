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
# The sharp function `f^♯` on `ℝ^d` (Krylov, §3.3, p. 87)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 87: "`g^♯(x) = sup_{B∈𝔹:x∈B} ⨍_B |g(y) − g_B| dy`, where `𝔹` is the collection of balls in
`ℝ^d`, `g_B = ⨍_B g(y) dy = |B|⁻¹ ∫_B g(y) dy`".

Encoding. The supremum runs over `r > 0` and centres `c` with `x ∈ B_r(c)`; `f_B` is the
Bochner set average; averages of `|f − f_B|` in `[0, ∞]` (lower averages). Functions are
complex-valued.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

/-- **Krylov, §3.3 (p. 87).** `f^♯(x) = sup_{B∈𝔹:x∈B} ⨍_B |f(y) − f_B| dy`. -/
noncomputable def ballSharp {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : Fin d → ℝ) (_ : x ∈ euclBall c r),
    ⨍⁻ y in euclBall c r, ‖f y - ⨍ v in euclBall c r, f v‖ₑ

end ReactionDiffusionLib.Krylov

end
