/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.PartCell
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Conditional averages `f|_n` (Krylov, Definition 3.1.4 (ii), p. 75)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Definition 3.1.4 (p. 75): "(ii) For a function `f ∈ 𝓛_{1,loc}(Ω)` and `n ∈ ℤ`, we denote
`f|_n(x) = ⨍_{C_n(x)} f(y) μ(dy)`."

Functions are complex-valued (Preface, p. xv). The average is the Bochner set average
`μ(C_n(x))⁻¹ ∫_{C_n(x)} f dμ` (Krylov, p. 73, (0.1)); for `f ∈ 𝓛_{1,loc}(Ω)` and cells of finite
measure it is the printed average.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory

/-- **Krylov, Definition 3.1.4 (ii) (p. 75).** `f|_n(x) = ⨍_{C_n(x)} f(y) μ(dy)`. -/
noncomputable def condAvg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℤ → Set (Set Ω)) (f : Ω → ℂ) (n : ℤ) (x : Ω) : ℂ :=
  ⨍ y in partCell C n x, f y ∂μ

end ReactionDiffusionLib.Krylov

end
