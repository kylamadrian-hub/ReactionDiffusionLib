/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicCylinder
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The parabolic sharp function `g^♯` (Krylov, §3.3, (1), p. 87)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 87: "`g^♯(t,x) = sup_{Q∈ℚ:(t,x)∈Q} ⨍_Q |g(s,y) − g_Q| dyds`, (1) where `ℚ` is the
collection of cylinders `Q_r(t,x)` [...], `g_Q = ⨍_Q g(s,y) dyds = |Q|⁻¹ ∫_Q g(s,y) dyds`".

Encoding. The supremum runs over `r > 0` and base points `c` with `(t,x) ∈ Q_r(c)`; `g_Q` is
the Bochner set average; the averages of `|g − g_Q|` are taken in `[0, ∞]` (lower averages).
Functions are complex-valued.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

/-- **Krylov, §3.3, (1) (p. 87).** `g^♯(t,x) = sup_{Q∈ℚ:(t,x)∈Q} ⨍_Q |g(s,y) − g_Q| dyds`. -/
noncomputable def cylSharp {d : ℕ} (g : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : ℝ × (Fin d → ℝ)) (_ : z ∈ parabolicCylinder r c),
    ⨍⁻ w in parabolicCylinder r c, ‖g w - ⨍ v in parabolicCylinder r c, g v‖ₑ

end ReactionDiffusionLib.Krylov

end
