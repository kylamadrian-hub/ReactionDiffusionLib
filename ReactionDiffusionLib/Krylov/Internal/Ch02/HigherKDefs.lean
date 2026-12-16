/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsBddContExtendsToClosure
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC1k2Witness
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC0kBarWitness
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC1k2BarWitness
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW0kpSobolev
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.MemW0kp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW1k2pSobolev
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.DnNorm
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.W0kNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The classes `C^{r,k+2r}` and the spaces `W^{r,k+2r}_p(Ω)` for every `k` (Krylov, §2.1–2.2)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

p. 46: "we denote by `C^{r,k+2r}(Ω)` the set of bounded continuous functions `u(t,x)`,
`(t,x) ∈ Ω`, such that their derivatives `D^α ∂_t^ρ u` are bounded and continuous in `Ω` for
`|α| + 2ρ ≤ k + 2r, ρ ≤ r` (3). [...] If `r = 1`, then the definition requires
`D^α u ∀|α| ≤ k + 2, ∂_t D^β u ∀|β| ≤ k` to be bounded and continuous. [...] As before
`C^{r,k+2r}(Ω̄)` is the subset of `C^{r,k+2r}(Ω)` consisting of functions `u` such that `u` and,
generally, `D^α ∂_t^ρ u` extend to functions continuous in `Ω̄` whenever (3) is satisfied."

Definition 2.2.1 (p. 51): "For functions `u ∈ C^{r,k+2r}(Ω̄)` define
`‖u‖_{W^{r,k+2r}_p(Ω)} = Σ_{|α|+2ρ≤k+2r, ρ≤r} ‖D^α ∂_t^ρ u‖_{L_p(Ω)}` (1). For a function
`u ∈ L_p(Ω)` we write `u ∈ W^{r,k+2r}_p(Ω)` if there exists a sequence `u^j ∈ C^{r,k+2r}(Ω̄)`
such that `‖u^j − u‖_{L_p(Ω)} → 0`, `‖u^j‖_{W^{r,k+2r}_p(Ω)} < ∞`,
`‖D^α ∂_t^ρ u^j − D^α ∂_t^ρ u^m‖_{L_p(Ω)} → 0` as `j, m → ∞` for all multi-indices `α` and
integers `ρ` satisfying `|α| + 2ρ ≤ k + 2r, ρ ≤ r` (2)."

The definitions (`IsC1k2Witness`, `IsC0kBarWitness`, `IsC1k2BarWitness`, `IsW0kpSobolev`,
`MemW0kp`, `IsW1k2pSobolev`, `dnNorm`, `w0kNorm`) are those of
`ReactionDiffusionLib.Krylov.Ch02_Parabolic`, imported here; earlier internal copies had the same
bodies and were removed.

Encoding (as in the drafts): `x`-derivatives are families indexed by multi-indices
`α : Fin d → ℕ`, `D α = D^α u`, `D (α + e_j) = D_j D α` classically, `Dt α = ∂_t D^α u`
(`r = 1`); `|α| = Σ_i α i`.
-/

