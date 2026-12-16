/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CondAvg

/-!
# The sharp function `f^#` (Krylov, §3.2, (3), p. 80)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 80: "Let `f ∈ 𝓛_{1,loc}(Ω)`. Define the sharp function of `f` by
`f^#(x) = sup_{n<∞} ⨍_{C_n(x)} |f(y) − f|_n(y)| μ(dy)`. (3)"

Encoding. The averages of the nonnegative functions `|f − f|_n|` are taken in `[0, ∞]` (lower
averages `⨍⁻`), so `f^#` takes values in `[0, ∞]`. Functions are complex-valued.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

/-- **Krylov, §3.2, (3) (p. 80).** `f^#(x) = sup_{n<∞} ⨍_{C_n(x)} |f(y) − f|_n(y)| μ(dy)`. -/
noncomputable def dyadicSharp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℤ → Set (Set Ω)) (f : Ω → ℂ) (x : Ω) : ℝ≥0∞ :=
  ⨆ n : ℤ, ⨍⁻ y in partCell C n x, ‖f y - condAvg μ C f n y‖ₑ ∂μ

end ReactionDiffusionLib.Krylov

end
