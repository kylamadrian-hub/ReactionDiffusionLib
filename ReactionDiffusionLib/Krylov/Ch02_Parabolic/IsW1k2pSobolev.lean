/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC1k2BarWitness
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Parabolic Sobolev spaces `W^{1,k+2}_p(Ω)` (Krylov, Definition 2.2.1, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Definition 2.2.1 (p. 51): "For functions `u ∈ C^{r,k+2r}(Ω̄)` define
`‖u‖_{W^{r,k+2r}_p(Ω)} = Σ_{|α|+2ρ≤k+2r, ρ≤r} ‖D^α ∂_t^ρ u‖_{L_p(Ω)}`. For a function
`u ∈ L_p(Ω)` we write `u ∈ W^{r,k+2r}_p(Ω)` if there exists a sequence `u^j ∈ C^{r,k+2r}(Ω̄)`
such that `‖u^j − u‖_{L_p(Ω)} → 0`, `‖u^j‖_{W^{r,k+2r}_p(Ω)} < ∞`,
`‖D^α ∂_t^ρ u^j − D^α ∂_t^ρ u^m‖_{L_p(Ω)} → 0` as `j, m → ∞` for all multi-indices `α` and
integers `ρ` satisfying `|α| + 2ρ ≤ k + 2r, ρ ≤ r`. [...] As before for `u ∈ W^{r,k+2r}_p(Ω)`
the Sobolev derivatives `D^α ∂_t^ρ u` are introduced".

Here `r = 1`: the derivatives are `D^α u` (`|α| ≤ k + 2`) and `∂_t D^α u` (`|α| ≤ k`);
approximants are in `C^{1,k+2}(Ω̄)` (`IsC1k2BarWitness`, p. 46). Functions are complex-valued
(Preface, p. xv). For `k = 0` this is `IsW12pSobolev` with the second derivatives
indexed by multi-indices (`uxx i j = D (e_i + e_j)`).

Encoding. A predicate on families `D`, `Dt`: `D α` is the Sobolev derivative `D^α u`
(`u = D 0`) and `Dt α` the Sobolev derivative `D^α ∂_t u`. "Cauchy in `L_p(Ω)`" is replaced by
"converges in `L_p(Ω)` to the given limit, which is in `L_p(Ω)`" (equivalent, `L_p` being
complete), as in `IsW12pSobolev`. `L_p(Ω)` is `L_p` of `volume.restrict Ω`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- **Krylov, Definition 2.2.1 (p. 51), `r = 1`.** `u = D 0 ∈ W^{1,k+2}_p(Ω)` with Sobolev
derivatives `D^α u = D α` (`|α| ≤ k + 2`) and `D^α ∂_t u = Dt α` (`|α| ≤ k`): these are in
`L_p(Ω)`, and there is a defining sequence `v n ∈ C^{1,k+2}(Ω̄)` (with derivative families
`v n`, `vt n`) with `‖v n‖_{W^{1,k+2}_p(Ω)} < ∞` such that `D^α (v n) → D α` and
`∂_t D^α (v n) → Dt α` in `L_p(Ω)` for all `α` in these ranges. -/
def IsW1k2pSobolev (p : ENNReal) (k : ℕ) (Ω : Set (ℝ × (Fin d → ℝ)))
    (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∀ α : Fin d → ℕ, ∑ i, α i ≤ k + 2 → MemLp (D α) p (volume.restrict Ω)) ∧
  (∀ α : Fin d → ℕ, ∑ i, α i ≤ k → MemLp (Dt α) p (volume.restrict Ω)) ∧
  ∃ v vt : ℕ → (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
    (∀ n, IsC1k2BarWitness k Ω (v n) (vt n)) ∧
    (∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i ≤ k + 2 → MemLp (v n α) p (volume.restrict Ω)) ∧
    (∀ (n : ℕ) (α : Fin d → ℕ), ∑ i, α i ≤ k → MemLp (vt n α) p (volume.restrict Ω)) ∧
    (∀ α : Fin d → ℕ, ∑ i, α i ≤ k + 2 →
      Tendsto (fun n => eLpNorm (v n α - D α) p (volume.restrict Ω)) atTop (𝓝 0)) ∧
    ∀ α : Fin d → ℕ, ∑ i, α i ≤ k →
      Tendsto (fun n => eLpNorm (vt n α - Dt α) p (volume.restrict Ω)) atTop (𝓝 0)

end ReactionDiffusionLib.Krylov

end
