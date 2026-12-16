/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch01_Elliptic.IsC2Witness
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sobolev spaces `W^2_p(ℝ^d)` (Krylov, Definitions 1.3.1–1.3.2, pp. 8–9)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96.

Definition 1.3.1 (p. 8): "Let `p ∈ [1,∞)`, `k ∈ {0,1,2,...}` and let `Ω` be a domain in `ℝ^d`.
For functions `u ∈ C^k(Ω̄)` define `‖u‖_{W^k_p(Ω)} = Σ_{|α|≤k} ‖D^α u‖_{L_p(Ω)}`. For a function
`u ∈ L_p(Ω)` we write `u ∈ W^k_p(Ω)` if there exists a sequence `u^n ∈ C^k(Ω̄)` such that
`‖u^n − u‖_{L_p(Ω)} → 0`, `‖u^n‖_{W^k_p(Ω)} < ∞`, `‖D^α u^n − D^α u^m‖_{L_p(Ω)} → 0` for all
`|α| ≤ k` as `n, m → ∞`. [...] Denote `W^k_p = W^k_p(ℝ^d)`."
Definition 1.3.2 (p. 8): "`D^α u = L_p-lim D^α u^n`" (the generalized derivatives).

Only the case needed by Theorems 4.3.8(ii) and 4.3.12(ii) is recorded: `k = 2`, `Ω = ℝ^d`
(so `Ω̄ = Ω` and `C^2(Ω̄) = C^2(ℝ^d)`, `IsC2Witness`). Functions are complex-valued, as in
Krylov's `L_p(Ω)` (Preface, p. xv: "Lebesgue measurable complex-valued functions").

Encoding. A predicate on a tuple `(u, ux, uxx)`: `u` with candidate generalized derivatives
`ux i = D_i u`, `uxx i j = D_j D_i u = u_{x^i x^j}`. A defining sequence is given with its
classical partial derivatives as explicit witnesses. "Cauchy in `L_p`" is replaced by
"converges in `L_p` to the given limit, which lies in `L_p`" (equivalent by completeness of
`L_p`); the limits are Krylov's generalized derivatives.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- **Krylov, Definitions 1.3.1–1.3.2 (pp. 8–9), `k = 2`, `Ω = ℝ^d`.** `u ∈ W^2_p(ℝ^d)` with
generalized derivatives `D_i u = ux i` and `D_j D_i u = uxx i j`: `u ∈ L_p` and there is a
defining sequence `v n ∈ C^2(ℝ^d)` with `‖v n‖_{W^2_p} < ∞` such that `v n → u`,
`D_i v n → ux i` and `D_j D_i v n → uxx i j` in `L_p(ℝ^d)`. -/
def IsW2pSobolev (p : ENNReal) (u : (Fin d → ℝ) → ℂ) (ux : Fin d → (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) : Prop :=
  MemLp u p volume ∧ (∀ i, MemLp (ux i) p volume) ∧ (∀ i j, MemLp (uxx i j) p volume) ∧
  ∃ (v : ℕ → (Fin d → ℝ) → ℂ) (vx : ℕ → Fin d → (Fin d → ℝ) → ℂ)
    (vxx : ℕ → Fin d → Fin d → (Fin d → ℝ) → ℂ),
    (∀ n, IsC2Witness (v n) (vx n) (vxx n)) ∧
    (∀ n, MemLp (v n) p volume ∧ (∀ i, MemLp (vx n i) p volume) ∧
      ∀ i j, MemLp (vxx n i j) p volume) ∧
    Tendsto (fun n => eLpNorm (v n - u) p volume) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun n => eLpNorm (vx n i - ux i) p volume) atTop (𝓝 0)) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (vxx n i j - uxx i j) p volume) atTop (𝓝 0)

end ReactionDiffusionLib.Krylov

end
