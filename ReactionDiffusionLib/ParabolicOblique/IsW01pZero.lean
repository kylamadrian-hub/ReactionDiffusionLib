/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The space `W̊^{0,1}_p(Q)`

Krylov-type `W̊^{0,1}_p(Q)`: the closure of `C_c^∞(Q)` in the norm
`‖h‖_{L_p(Q)} + ‖Dh‖_{L_p(Q)}` (spatial gradient only), for `Q ⊆ ℝ^{d+1} = ℝ × (Fin d → ℝ)`.
For `Q = (T, ∞) × Ω` it equals `{h ∈ L_p(T, ∞; W¹_p(Ω)) : h(t, ·) ∈ W̊¹_p(Ω) for a.e. t}`; that
equivalence is a lemma to prove, not part of the definition. It encodes the boundary condition
`Bu = g` on `(T, ∞) × ∂Ω` of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` as
`Bu − g ∈ W̊^{0,1}_p(Q)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- `h ∈ W̊^{0,1}_p(Q)`: `h ∈ L_p(Q)`, with spatial Sobolev derivatives `hx i = D_i h ∈ L_p(Q)`,
and a sequence of smooth functions with compact support in `Q` converging to `h` and whose
spatial derivatives converge to `hx i`, in `L_p(Q)`. -/
def IsW01pZero (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (h : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  MemLp h p (volume.restrict Q) ∧
    ∃ (hx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ),
      (∀ i, MemLp (hx i) p (volume.restrict Q)) ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Q) ∧
      Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) p
        (volume.restrict Q)) atTop (𝓝 0)

end ReactionDiffusionLib.ParabolicOblique

end
