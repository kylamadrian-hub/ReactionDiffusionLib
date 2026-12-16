/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.PartCell
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The maximal function `𝓜f` (Krylov, §3.2:1, p. 78)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
§3.2:1 (p. 78): "Define the maximal function of `f` by `𝓜f(x) = sup_{n<∞} |f||_n(x)`, so that
`𝓜f = 𝓜|f|`."

Encoding. `|f||_n(x)` is the average of `|f|` over `C_n(x)`, taken in `[0, ∞]` (the lower
average `⨍⁻`; it equals the printed average when `f` is summable on `C_n(x)`), so `𝓜f` takes
values in `[0, ∞]`. Functions are complex-valued (Preface, p. xv).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

/-- **Krylov, §3.2:1 (p. 78).** `𝓜f(x) = sup_{n<∞} |f||_n(x)`. -/
noncomputable def dyadicMaximal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℤ → Set (Set Ω)) (f : Ω → ℂ) (x : Ω) : ℝ≥0∞ :=
  ⨆ n : ℤ, ⨍⁻ y in partCell C n x, ‖f y‖ₑ ∂μ

end ReactionDiffusionLib.Krylov

end
