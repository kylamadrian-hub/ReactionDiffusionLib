/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.CondAvg

/-!
# Averages at a stopping time `f|_τ` (Krylov, Definition 3.1.4 (ii), p. 75)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Definition 3.1.4 (p. 75): "If we are also given a stopping time `τ`, we let
`f|_τ(x) = f|_{τ(x)}(x)` for those `x` for which `τ(x) < ∞` and `f|_τ(x) = f(x)` otherwise."
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory

/-- **Krylov, Definition 3.1.4 (ii) (p. 75).** `f|_τ(x) = f|_{τ(x)}(x)` if `τ(x) < ∞` and
`f|_τ(x) = f(x)` otherwise. -/
noncomputable def stopAvg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℤ → Set (Set Ω)) (f : Ω → ℂ) (τ : Ω → WithTop ℤ) (x : Ω) : ℂ :=
  if h : τ x = ⊤ then f x else condAvg μ C f ((τ x).untop h) x

end ReactionDiffusionLib.Krylov

end
