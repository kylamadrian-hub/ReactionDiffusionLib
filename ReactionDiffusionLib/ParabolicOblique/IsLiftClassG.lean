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
# The lift class `G` of boundary data

`G(Q) = {g : g, g_t, Dg ∈ L_p(Q)}` for `Q ⊆ ℝ^{d+1} = ℝ × (Fin d → ℝ)`, with Sobolev
derivatives given as `L_p(Q)` limits of derivatives of smooth functions on `ℝ^{d+1}` (as in
Krylov, GSM 96, Def. 2.2.1). For a Lipschitz cylinder this is the weak-derivative space
`W^{1,1}_p(Q)` (extension and density), a lemma, not part of the definition. Class of boundary
data in `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- The lift class `G` of boundary data: `g ∈ L_p(Q)` with Sobolev derivatives `gt = g_t` and
`gx i = D_i g` in `L_p(Q)`, i.e. a sequence of smooth functions on `ℝ^{d+1}` converges to `g`,
with time and spatial derivatives converging to `gt`, `gx i`, in `L_p(Q)`. -/
def IsLiftClassG (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (g gt : ℝ × (Fin d → ℝ) → ℂ)
    (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  MemLp g p (volume.restrict Q) ∧ MemLp gt p (volume.restrict Q) ∧
    (∀ i, MemLp (gx i) p (volume.restrict Q)) ∧
    ∃ ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      Tendsto (fun n => eLpNorm (ψ n - g) p (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (ψ n) z (1, 0) - gt z) p
        (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (ψ n) z (0, Pi.single i 1) - gx i z) p
        (volume.restrict Q)) atTop (𝓝 0)

end ReactionDiffusionLib.ParabolicOblique

end
