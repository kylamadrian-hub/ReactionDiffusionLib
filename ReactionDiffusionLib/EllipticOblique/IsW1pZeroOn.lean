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
# The space `W̊^1_p(Ω)`

`h ∈ W̊^1_p(Ω)` for `Ω ⊆ ℝ^d`, encoded as the closure of `C_c^∞(Ω)` in `W^1_p(Ω)` (Krylov,
Definition 8.1.1, defines `W̊^1_p(Ω)` through defining sequences vanishing on `∂Ω`). It encodes
the boundary condition of the elliptic oblique/Robin problem (Krylov, Section 9.3).

## Main definitions

* `ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 8.1.1, p. 158; Section 9.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- `h ∈ W̊^1_p(Ω)`: `h ∈ L_p(Ω)`, with Sobolev derivatives `Dh i = D_i h ∈ L_p(Ω)`, and a
sequence of smooth functions with compact support in `Ω` converging to `h` and whose derivatives
converge to `Dh i`, in `L_p(Ω)`; that is, the closure of `C_c^∞(Ω)` in `W^1_p(Ω)`. Krylov,
Definition 8.1.1, defines `W̊^1_p(Ω)` as "the subset of `W^1_p(Ω)` consisting of all functions for
each of which there is a defining sequence vanishing on `∂Ω`"; on bounded open `Ω` the two
coincide (a lemma). Encodes the boundary condition `Bu = g` on `∂Ω` of
`elliptic_obliqueRobin_W2p` as `Bu − g ∈ W̊^1_p(Ω)`. -/
def IsW1pZeroOn (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemLp h p (volume.restrict Ω) ∧
    ∃ (Dh : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ i, MemLp (Dh i) p (volume.restrict Ω)) ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x =>
          fderiv ℝ (φ n) x (EuclideanSpace.single i 1) - Dh i x) p (volume.restrict Ω))
        atTop (𝓝 0)

end ReactionDiffusionLib.EllipticOblique

end
