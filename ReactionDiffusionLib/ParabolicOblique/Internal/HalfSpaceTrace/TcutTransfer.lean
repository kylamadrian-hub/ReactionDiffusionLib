/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.EvenTraceT

/-!
# From the whole time line to `t > T` for `W̊^{0,1}_p` by time cut-offs

Statements about `W̊^{0,1}_p({x_k > 0})` (whole time line) transfer to
`Q_T = {t > T, x_k > 0}`, `T ∈ ℝ`: if for the time cut-offs `ζ_j = timeCut T (1/(j+1))` the
functions `ζ_j F` (extended by zero to `t ≤ T`) lie in `W̊^{0,1}_p({x_k > 0})` with derivatives
`ζ_j F_x`, and `F, F_x ∈ L_p(Q_T)`, then `F ∈ W̊^{0,1}_p(Q_T)` with derivatives `F_x`
(`isW01pZeroWith_neumannCyl_of_tcut`, `1 ≤ p < ∞`). Combined with
`HalfSpaceOblique.isW12pSobolev_tcut` (and `BoundaryStraightening.isW12pSobolev_tcut_halfCyl`), this
transfers
the half-cylinder results to finite `T` without an even reflection in time.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
  ReactionDiffusionLib.ParabolicOblique.Assembly
open scoped ENNReal

variable {d : ℕ}

/-- **Transfer to `Q_T` by time cut-offs.** -/
theorem isW01pZeroWith_neumannCyl_of_tcut {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    (T : ℝ) {F : ℝ × (Fin d → ℝ) → ℂ} {Fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : MemLp F p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hFx : ∀ i, MemLp (Fx i) p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hcut : ∀ j : ℕ, IsW01pZeroWith p (BoundaryStraightening.halfCyl k)
      (tcut T (timeCut T (1 / ((j : ℝ) + 1))) F)
      (fun i => tcut T (timeCut T (1 / ((j : ℝ) + 1))) (Fx i))) :
    IsW01pZeroWith p (neumannCyl k (T : WithBot ℝ)) F Fx := by
  have hA : ∀ j : ℕ, IsW01pZeroWith p (neumannCyl k (T : WithBot ℝ))
      (fun z => (timeCut T (1 / ((j : ℝ) + 1)) z.1 : ℂ) * F z)
      (fun i z => (timeCut T (1 / ((j : ℝ) + 1)) z.1 : ℂ) * Fx i z) := by
    intro j
    have hW' : IsW01pZeroWith p ({z : ℝ × (Fin d → ℝ) | 0 < z.2 k} ∩ univ)
        (tcut T (timeCut T (1 / ((j : ℝ) + 1))) F)
        (fun i => tcut T (timeCut T (1 / ((j : ℝ) + 1))) (Fx i)) := by
      rw [inter_univ]; exact hcut j
    have hQ := hW'.restrict_neumannCyl hp1 hp (T : WithBot ℝ)
    rw [inter_univ] at hQ
    refine hQ.congr_ae ?_ fun i => ?_
    · filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
      exact tcut_of_mem (mem_halfSpace_coe.1 hz.1)
    · filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
      exact tcut_of_mem (mem_halfSpace_coe.1 hz.1)
  exact IsW01pZeroWith.of_tendsto hp1 hA hF hFx (tendsto_timeCut_mul hp1 hp k T hF)
    fun i => tendsto_timeCut_mul hp1 hp k T (hFx i)

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
