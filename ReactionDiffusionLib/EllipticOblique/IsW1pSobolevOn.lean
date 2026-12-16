/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The Sobolev class `W^1_p(Ω)` of boundary data

`g ∈ W^1_p(Ω)` for `Ω ⊆ ℝ^d`, with Sobolev derivatives given as `L_p(Ω)` limits of the
derivatives of smooth functions on `ℝ^d` (Krylov, Definitions 1.3.1–1.3.2, `k = 1`). On domains
with the segment condition this is Krylov's `W^1_p(Ω)` (Adams–Fournier, Theorem 3.22; item number
not verified).

## Main definitions

* `ReactionDiffusionLib.EllipticOblique.IsW1pSobolevOn`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definitions 1.3.1–1.3.2, pp. 8–9; Section 9.3.
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 3.22 (item number not
  verified).
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- `g ∈ W^1_p(Ω)` with Sobolev derivatives `Dg i = D_i g`: `g` and these are in `L_p(Ω)`, and a
sequence of smooth functions on `ℝ^d` converges to `g`, with first derivatives converging to
`Dg i`, in `L_p(Ω)` (Krylov, Definitions 1.3.1–1.3.2, `k = 1`). The class of boundary data in
`elliptic_obliqueRobin_W2p`. The approximants are taken in `C^∞(ℝ^d)` instead of Krylov's
`C^1(Ω̄)` (as in `ParabolicOblique.IsLiftClassG`); the class equals Krylov's `W^1_p(Ω)` on
domains with the segment condition (Adams–Fournier, Theorem 3.22; item number not verified), in
particular on bounded `C^{1,1}` domains (a lemma). -/
def IsW1pSobolevOn (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (Dg : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemLp g p (volume.restrict Ω) ∧ (∀ i, MemLp (Dg i) p (volume.restrict Ω)) ∧
    ∃ ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      Tendsto (fun n => eLpNorm (ψ n - g) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x =>
          fderiv ℝ (ψ n) x (EuclideanSpace.single i 1) - Dg i x) p (volume.restrict Ω))
        atTop (𝓝 0)

end ReactionDiffusionLib.EllipticOblique

end
