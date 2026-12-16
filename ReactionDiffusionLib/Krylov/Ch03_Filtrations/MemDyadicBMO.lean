/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp

/-!
# The dyadic class `BMO` (Krylov, Definition 3.2.13, p. 83)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 83: "**13. Definition.** If `f ∈ 𝓛_{1,loc}(Ω)`, then we write `f ∈ BMO` (the dyadic
John–Nirenberg class) if and only if `f^#` is a bounded function. In that case we say that `f`
has bounded mean oscillation and set `[f]_{BMO} = sup_Ω f^#`."

This file records the first half (membership); the seminorm `[f]_{BMO}` is
`dyadicBMOSeminorm`. Chapter 3 notation (p. 73): `f ∈ 𝓛_{1,loc}(Ω)` if `f ∈ 𝓛₁(A)` for every
measurable `A` with `μ(A) < ∞`. `f^#` is the sharp function (3), p. 80 (`dyadicSharp`, values
in `[0, ∞]`), relative to the partitions `ℂ_n`; "bounded" means bounded by a finite constant at
every point of `Ω`. Functions are complex-valued (Preface, p. xv).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal NNReal

/-- **Krylov, Definition 3.2.13 (p. 83).** `f ∈ BMO` (dyadic, relative to `(ℂ_n)` and `μ`):
`f ∈ 𝓛_{1,loc}(Ω)` and `f^#` is a bounded function. -/
def MemDyadicBMO {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (C : ℤ → Set (Set Ω))
    (f : Ω → ℂ) : Prop :=
  (∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) ∧
    ∃ M : ℝ≥0, ∀ x, dyadicSharp μ C f x ≤ M

end ReactionDiffusionLib.Krylov

end
