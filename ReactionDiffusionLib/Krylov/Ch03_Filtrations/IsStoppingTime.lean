/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Order.WithBot
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Stopping times (Krylov, Definition 3.1.4 (i), p. 75)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Definition 3.1.4 (p. 75): "Let `ℂ_n`, `n ∈ ℤ`, be a filtration of partitions of `Ω`.
(i) Let `τ = τ(x)` be a function on `Ω` with values in `{∞, 0, ±1, ±2, ...}`. We call `τ` a
*stopping time* (relative to the filtration) if, for each `n = 0, ±1, ±2, ...`, the set
`{x : τ(x) = n}` is either empty or else is the union of some elements of `ℂ_n`."

Encoding. `{∞, 0, ±1, ±2, ...}` is `WithTop ℤ` (`⊤ = ∞`); "empty or the union of some
elements of `ℂ_n`" is "the union of a subfamily `S ⊆ ℂ_n`" (`S = ∅` gives the empty set). The
filtration property of `C` is not needed to state the definition; it is a hypothesis of every
theorem using it.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- **Krylov, Definition 3.1.4 (i) (p. 75).** `τ` is a stopping time relative to `(ℂ_n)`. -/
def IsStoppingTime {Ω : Type*} (C : ℤ → Set (Set Ω)) (τ : Ω → WithTop ℤ) : Prop :=
  ∀ n : ℤ, ∃ S ⊆ C n, {x | τ x = n} = ⋃₀ S

end ReactionDiffusionLib.Krylov

end
