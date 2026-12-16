/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC12BarWitness
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Parabolic Sobolev spaces `W^{1,2}_p(Ω)` (Krylov, Definition 2.2.1, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Definition 2.2.1 (p. 51): "For functions `u ∈ C^{r,k+2r}(Ω̄)` define
`‖u‖_{W^{r,k+2r}_p(Ω)} = Σ_{|α|+2ρ≤k+2r, ρ≤r} ‖D^α ∂_t^ρ u‖_{L_p(Ω)}`. For a function
`u ∈ L_p(Ω)` we write `u ∈ W^{r,k+2r}_p(Ω)` if there exists a sequence `u^j ∈ C^{r,k+2r}(Ω̄)`
such that `‖u^j − u‖_{L_p(Ω)} → 0`, `‖u^j‖_{W^{r,k+2r}_p(Ω)} < ∞`,
`‖D^α ∂_t^ρ u^j − D^α ∂_t^ρ u^m‖_{L_p(Ω)} → 0` as `j, m → ∞` for all multi-indices `α` and
integers `ρ` satisfying `|α| + 2ρ ≤ k + 2r, ρ ≤ r`. [...] As before for `u ∈ W^{r,k+2r}_p(Ω)`
the Sobolev derivatives `D^α ∂_t^ρ u` are introduced".

Only `r = 1`, `k = 0` is recorded: the derivatives are `u`, `D_i u`, `D_i D_j u` and `∂_t u`;
the approximants are in `C^{1,2}(Ω̄)` (`IsC12BarWitness`, p. 46). Functions are complex-valued
(Krylov's `L_p`, Preface p. xv).

Encoding. A predicate on a tuple `(u, ut, ux, uxx)`: `u` together with the Sobolev derivatives
`ut = ∂_t u`, `ux i = D_i u`, `uxx i j = D_j D_i u = u_{x^i x^j}` (Krylov's
"`D^α ∂_t^ρ u = L_p-lim D^α ∂_t^ρ u^j`", cf. Definition 1.3.2). "Cauchy in `L_p(Ω)`" is
replaced by "converges in `L_p(Ω)` to the given limit, which is in `L_p(Ω)`" (equivalent,
`L_p` being complete). `L_p(Ω)` is `L_p` of `volume.restrict Ω`, so the values of `u` off `Ω`
play no role.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- **Krylov, Definition 2.2.1 (p. 51), `r = 1`, `k = 0`.** `u ∈ W^{1,2}_p(Ω)` with Sobolev
derivatives `∂_t u = ut`, `D_i u = ux i`, `D_j D_i u = uxx i j`: `u` and these are in
`L_p(Ω)`, and there is a defining sequence `v n ∈ C^{1,2}(Ω̄)` with
`‖v n‖_{W^{1,2}_p(Ω)} < ∞` such that `v n → u`, `∂_t v n → ut`, `D_i v n → ux i`,
`D_j D_i v n → uxx i j` in `L_p(Ω)`. -/
def IsW12pSobolev (p : ENNReal) (Ω : Set (ℝ × (Fin d → ℝ))) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp ut p (volume.restrict Ω) ∧
  (∀ i, MemLp (ux i) p (volume.restrict Ω)) ∧ (∀ i j, MemLp (uxx i j) p (volume.restrict Ω)) ∧
  ∃ (v vt : ℕ → ℝ × (Fin d → ℝ) → ℂ) (vx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (vxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
    (∀ n, IsC12BarWitness Ω (v n) (vt n) (vx n) (vxx n)) ∧
    (∀ n, MemLp (v n) p (volume.restrict Ω) ∧ MemLp (vt n) p (volume.restrict Ω) ∧
      (∀ i, MemLp (vx n i) p (volume.restrict Ω)) ∧
      ∀ i j, MemLp (vxx n i j) p (volume.restrict Ω)) ∧
    Tendsto (fun n => eLpNorm (v n - u) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (vt n - ut) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun n => eLpNorm (vx n i - ux i) p (volume.restrict Ω)) atTop (𝓝 0)) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (vxx n i j - uxx i j) p (volume.restrict Ω)) atTop (𝓝 0)

end ReactionDiffusionLib.Krylov

end
