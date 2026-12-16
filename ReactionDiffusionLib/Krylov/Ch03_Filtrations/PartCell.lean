/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Data.Set.Lattice.Order

/-!
# The cell `ℂ_n(x)` of a partition (Krylov, Definition 3.1.1, p. 73)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 3, Definition 3.1.1 (p. 73): "Let `(ℂ_n, n ∈ ℤ)` be a sequence of partitions of `Ω`
[...]. For each `x ∈ Ω` and `n ∈ ℤ` there exists (a unique) `C ∈ ℂ_n` such that `x ∈ C`. We
denote this `C` by `C_n(x)`."

Encoding. `C n` is the partition `ℂ_n` (a set of subsets of `Ω`), and `partCell C n x` is the
union of the elements of `ℂ_n` containing `x`; for a partition this is the unique `C ∈ ℂ_n`
with `x ∈ C`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

/-- **Krylov, p. 73.** `C_n(x)`: the element of the partition `ℂ_n` containing `x`. -/
def partCell {Ω : Type*} (C : ℤ → Set (Set Ω)) (n : ℤ) (x : Ω) : Set Ω :=
  ⋃₀ {A | A ∈ C n ∧ x ∈ A}

end ReactionDiffusionLib.Krylov

end
