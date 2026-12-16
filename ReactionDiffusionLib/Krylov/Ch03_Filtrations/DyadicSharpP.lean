/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CondAvg
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The sharp function `f^#_p` (Krylov, Remark 3.2.12, p. 82)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 82: "**12. Remark.** By Hölder's inequality, for any `p ∈ [1,∞]`
`f^#(x) ≤ sup_{n<∞} (⨍_{C_n(x)} |f(y) − f|_n(y)|^p dy)^{1/p} =: f^#_p(x)`."

Encoding. Functions are complex-valued; `f|_n` is `condAvg` (Definition 3.1.4 (ii)), the
average is with respect to `μ` (Chapter 3 notation `|A| = μ(A)`, p. 73). The normalised
`p`-th power average is written as
`(⨍_A |g|^p dμ)^{1/p} = ‖g‖_{𝓛_p(A)} / μ(A)^{1/p}` (values in `[0, ∞]`), which for `p = ∞` is
the standard extension `ess sup_A |g|` (`μ(A)^0 = 1`), as on p. xv. For cells `A = C_n(x)` of a
filtration of partitions, `0 < μ(A) < ∞` (Definition 3.1.1 (i), (iii)), so no junk value of the
division occurs; for `p = 1` the definition is `dyadicSharp` (the sharp function (3), p. 80).
Values for `p < 1` are not used.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

/-- **Krylov, Remark 3.2.12 (p. 82).**
`f^#_p(x) = sup_{n<∞} (⨍_{C_n(x)} |f(y) − f|_n(y)|^p μ(dy))^{1/p}`, `p ∈ [1, ∞]`. -/
noncomputable def dyadicSharpP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℤ → Set (Set Ω)) (p : ℝ≥0∞) (f : Ω → ℂ) (x : Ω) : ℝ≥0∞ :=
  ⨆ n : ℤ, eLpNorm (fun y => f y - condAvg μ C f n y) p (μ.restrict (partCell C n x)) /
    μ (partCell C n x) ^ (1 / p.toReal)

end ReactionDiffusionLib.Krylov

end
