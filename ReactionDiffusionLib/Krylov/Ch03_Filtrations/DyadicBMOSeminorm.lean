/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharp

/-!
# The seminorm `[f]_{BMO}` (Krylov, Definition 3.2.13, p. 83)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
p. 83: "**13. Definition.** If `f ∈ 𝓛_{1,loc}(Ω)`, then we write `f ∈ BMO` (the dyadic
John–Nirenberg class) if and only if `f^#` is a bounded function. In that case we say that `f`
has bounded mean oscillation and set `[f]_{BMO} = sup_Ω f^#`."

This file records the second half; membership is `MemDyadicBMO`. The supremum is taken in
`[0, ∞]` (complete lattice: no `sSup` junk value); it is finite exactly when `f^#` is bounded,
so for `f ∈ BMO` it is the printed `[f]_{BMO}` (and `∞` when `f^#` is unbounded, where the book
does not define it). For `Ω = ∅` the supremum is `0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

/-- **Krylov, Definition 3.2.13 (p. 83).** `[f]_{BMO} = sup_Ω f^#`. -/
noncomputable def dyadicBMOSeminorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℤ → Set (Set Ω)) (f : Ω → ℂ) : ℝ≥0∞ :=
  ⨆ x, dyadicSharp μ C f x

end ReactionDiffusionLib.Krylov

end
