/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC0kBarWitness
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Parabolic Sobolev spaces `W^{0,k}_p(Ω)` (Krylov, Definition 2.2.1, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Definition 2.2.1 (p. 51): "For functions `u ∈ C^{r,k+2r}(Ω̄)` define
`‖u‖_{W^{r,k+2r}_p(Ω)} = Σ_{|α|+2ρ≤k+2r, ρ≤r} ‖D^α ∂_t^ρ u‖_{L_p(Ω)}`. For a function
`u ∈ L_p(Ω)` we write `u ∈ W^{r,k+2r}_p(Ω)` if there exists a sequence `u^j ∈ C^{r,k+2r}(Ω̄)`
such that `‖u^j − u‖_{L_p(Ω)} → 0`, `‖u^j‖_{W^{r,k+2r}_p(Ω)} < ∞`,
`‖D^α ∂_t^ρ u^j − D^α ∂_t^ρ u^m‖_{L_p(Ω)} → 0` as `j, m → ∞` for all multi-indices `α` and
integers `ρ` satisfying `|α| + 2ρ ≤ k + 2r, ρ ≤ r`. [...] As before for `u ∈ W^{r,k+2r}_p(Ω)`
the Sobolev derivatives `D^α ∂_t^ρ u` are introduced".

Here `r = 0`: the derivatives are `D^α u`, `|α| ≤ k`; approximants are in `C^{0,k}(Ω̄)`
(`IsC0kBarWitness`, p. 46). Functions are complex-valued (Preface, p. xv).

Encoding. A predicate on a family `D`, `D α` being the Sobolev derivative `D^α u` (`u = D 0`).
"Cauchy in `L_p(Ω)`" is replaced by "converges in `L_p(Ω)` to the given limit, which is in
`L_p(Ω)`" (equivalent, `L_p` being complete), as in `IsW12pSobolev`. `L_p(Ω)` is
`L_p` of `volume.restrict Ω`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- **Krylov, Definition 2.2.1 (p. 51), `r = 0`.** `u = D 0 ∈ W^{0,k}_p(Ω)` with Sobolev
derivatives `D^α u = D α` (`|α| ≤ k`): these are in `L_p(Ω)`, and there is a defining sequence
`v n ∈ C^{0,k}(Ω̄)` (with derivative families `v n`) with `‖v n‖_{W^{0,k}_p(Ω)} < ∞` such that
`D^α (v n) → D α` in `L_p(Ω)` for every `|α| ≤ k`. -/
def IsW0kpSobolev (p : ENNReal) (k : ℕ) (Ω : Set (ℝ × (Fin d → ℝ)))
    (D : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∀ α : Fin d → ℕ, ∑ i, α i ≤ k → MemLp (D α) p (volume.restrict Ω)) ∧
  ∃ v : ℕ → (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
    (∀ n, IsC0kBarWitness k Ω (v n)) ∧
    (∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i ≤ k → MemLp (v n α) p (volume.restrict Ω)) ∧
    ∀ α : Fin d → ℕ, ∑ i, α i ≤ k →
      Tendsto (fun n => eLpNorm (v n α - D α) p (volume.restrict Ω)) atTop (𝓝 0)

end ReactionDiffusionLib.Krylov

end
