/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.IsC2BarWitnessOn
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Sobolev class `W^2_p(Ω)`

`u ∈ W^2_p(Ω)` for `Ω ⊆ ℝ^d`, with Sobolev derivatives up to order two, defined through a
defining sequence in `C^2(Ω̄)` (Krylov, Definitions 1.3.1–1.3.2, `k = 2`).

## Main definitions

* `ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definitions 1.3.1–1.3.2, pp. 8–9.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- **Krylov, Definitions 1.3.1–1.3.2 (pp. 8–9), `k = 2`.** `u ∈ W^2_p(Ω)` with Sobolev
derivatives `Du i = D_i u` and `D2u i j = D_j D_i u = u_{x^i x^j}`: `u` and these are in
`L_p(Ω)`, and there is a defining sequence `v n ∈ C^2(Ω̄)` (`IsC2BarWitnessOn`) with
`‖v n‖_{W^2_p(Ω)} < ∞` such that `v n → u`, `D_i v n → Du i`, `D_j D_i v n → D2u i j` in
`L_p(Ω)`. "Cauchy in `L_p(Ω)`" is replaced by "converges in `L_p(Ω)` to the given limit, which is
in `L_p(Ω)`" (equivalent, `L_p` being complete), as in `ReactionDiffusionLib.Krylov.IsW2pSobolev`
and `ReactionDiffusionLib.Krylov.IsW12pSobolev`. -/
def IsW2pSobolevOn (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (Du : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (D2u : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ (∀ i, MemLp (Du i) p (volume.restrict Ω)) ∧
    (∀ i j, MemLp (D2u i j) p (volume.restrict Ω)) ∧
    ∃ (v : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (vx : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
      (vxx : ℕ → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ n, IsC2BarWitnessOn Ω (v n) (vx n) (vxx n)) ∧
      (∀ n, MemLp (v n) p (volume.restrict Ω) ∧ (∀ i, MemLp (vx n i) p (volume.restrict Ω)) ∧
        ∀ i j, MemLp (vxx n i j) p (volume.restrict Ω)) ∧
      Tendsto (fun n => eLpNorm (v n - u) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (vx n i - Du i) p (volume.restrict Ω)) atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n => eLpNorm (vxx n i j - D2u i j) p (volume.restrict Ω)) atTop (𝓝 0)

end ReactionDiffusionLib.EllipticOblique

end
