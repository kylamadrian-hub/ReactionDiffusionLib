/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The norm of `W^{0,k}_p(Ω)` (Krylov, Definition 2.2.1, (1), p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Definition 2.2.1 (p. 51), (1) with `r = 0`: `‖u‖_{W^{0,k}_p(Ω)} = Σ_{|α| ≤ k} ‖D^α u‖_{L_p(Ω)}`;
for `u ∈ W^{0,k}_p(Ω)` the derivatives are the Sobolev derivatives (p. 51). It is applied in
Theorem 2.2.12 to `u_t`, `u_xx` and `u_t + Lu − λu`; for the matrix-valued `u_xx` the
pointwise norm `|D^α u_xx|` is the Euclidean norm of the entries (Preface, p. xiv: "any fixed
norm").

Encoding. `V α c` is `D^α v^c`, the components `c` of `v` ranging over a finite type `ι`
(`ι = Unit` for scalar `v`); `|D^α v| = (Σ_c |D^α v^c|²)^{1/2}`; the multi-indices of order
`≤ k` are those of order `n` (`Finset.Nat.antidiagonalTuple d n`) for `n = 0, ..., k`; `μ` is
the measure (`volume.restrict Ω` for `L_p(Ω)`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory

variable {d : ℕ}

/-- `‖v‖_{W^{0,k}_p} = Σ_{|α| ≤ k} ‖ |D^α v| ‖_{L_p(μ)}` with `V α c = D^α v^c` (Krylov,
Definition 2.2.1, (1), `r = 0`). -/
noncomputable def w0kNorm {X ι : Type*} [MeasurableSpace X] [Fintype ι] (p : ENNReal) (k : ℕ)
    (μ : Measure X) (V : (Fin d → ℕ) → ι → X → ℂ) : ENNReal :=
  ∑ n ∈ Finset.range (k + 1), ∑ α ∈ Finset.Nat.antidiagonalTuple d n,
    eLpNorm (fun z => Real.sqrt (∑ c, ‖V α c z‖ ^ 2)) p μ

end ReactionDiffusionLib.Krylov

end
