/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Metzler and irreducible matrices; the Jacobian matrix

Matrices are functions `ι → ι → ℝ`.

* `IsMetzler A`: all off-diagonal entries are nonnegative (the linearisation of a cooperative
  system);
* `IsIrreducible A`: no nonempty proper index set `S` has `A i j = 0` for all `i ∈ S`, `j ∉ S`
  (irreducibility in the graph sense; a `1 × 1` matrix is irreducible);
* `jacobian H z`: the matrix `(∂H_i/∂z_j (z))` of the derivative of `H : ℝ^ι → ℝ^ι`.

See Horn–Johnson, *Matrix Analysis*, 2nd ed., §6.2, and Smith, *Monotone Dynamical Systems*.
-/

@[expose] public section

namespace ReactionDiffusionLib

open Set Filter Topology MeasureTheory

/-- A Metzler matrix: all off-diagonal entries are nonnegative. -/
def IsMetzler {ι : Type*} (A : ι → ι → ℝ) : Prop := ∀ i j, i ≠ j → 0 ≤ A i j

/-- An irreducible matrix, in the graph sense: there is no nonempty proper set `S` of indices
with `A i j = 0` for all `i ∈ S`, `j ∉ S` (equivalently, `A` is not permutation-similar to a
block triangular matrix with nontrivial diagonal blocks). With this convention a `1 × 1` matrix
is always irreducible. -/
def IsIrreducible {ι : Type*} (A : ι → ι → ℝ) : Prop :=
  ∀ S : Set ι, S.Nonempty → Sᶜ.Nonempty → ∃ i ∈ S, ∃ j ∈ Sᶜ, A i j ≠ 0

/-- The matrix of the derivative `DH(z)` of `H : ℝ^ι → ℝ^ι`: entry `(i, j)` is
`∂H_i/∂z_j (z)`. -/
noncomputable def jacobian {ι : Type*} [DecidableEq ι] (H : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) :
    ι → ι → ℝ :=
  fun i j => fderiv ℝ H z (Pi.single j 1) i

end ReactionDiffusionLib

end
