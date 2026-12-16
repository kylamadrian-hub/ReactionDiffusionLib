/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.HolderValue
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC12BarWitness

/-!
# Parabolic Hölder estimate for `C^{1,2}(ℝ̄^{d+1})` functions

The estimate of `HolderValue.lean` for Krylov's class `C^{1,2}` on the whole space
(`IsC12BarWitness Set.univ`, N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in
Sobolev Spaces*, GSM 96, p. 46): for `p > d + 2`, `α = 1 − (d+2)/p`, and `∂_t v, D_i v ∈ L_p`,
`|v z − v w| ≤ 2 N_α (R ‖∂_t v‖_p + 2 |B_1| Σ_i ‖D_i v‖_p) r^α` for `z, w` in a box of radius
`r ≤ R`. This is the first half of Krylov, Exercise 10.1.14 (the Hölder continuity of `u`; the
Hölder continuity of `u_x` needs, in addition, the time-oscillation estimate of Lemma 4.2.2 (3)).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set
open ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- **Parabolic Hölder estimate for `C^{1,2}(ℝ̄^{d+1})`.** -/
theorem IsC12BarWitness.norm_sub_le_of_memLp {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness univ v vt vx vxx) {p : ℝ} (hp : (d : ℝ) + 2 < p)
    (hvt : MemLp vt (ENNReal.ofReal p) volume) (hvx : ∀ i, MemLp (vx i) (ENNReal.ofReal p) volume)
    {R : ℝ} {c z w : ℝ × (Fin d → ℝ)} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hz : z ∈ pbox c r) (hw : w ∈ pbox c r) :
    ‖v z - v w‖ ≤ 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
      (R * (eLpNorm vt (ENNReal.ofReal p) volume).toReal + 2 * unitBallVol d *
        ∑ i, (eLpNorm (vx i) (ENNReal.ofReal p) volume).toReal) *
      r ^ (1 - (d + 2 : ℝ) / p) := by
  obtain ⟨ht, hx, -, hbv, hbvt, hbvx, -⟩ := hv
  have hcv : Continuous v := continuousOn_univ.1 hbv.2.1
  have hcvt : Continuous vt := continuousOn_univ.1 hbvt.2.1
  have hcvx : ∀ i, Continuous (vx i) := fun i => continuousOn_univ.1 (hbvx i).2.1
  have h := norm_sub_le_of_deriv_memLp (Ω := univ) isOpen_univ (fun z hz => ht z hz)
    (fun i z hz => hx i z hz) hbv.2.1 hbvt.2.1 (fun i => (hbvx i).2.1) hcv.measurable
    hcvt.measurable (fun i => (hcvx i).measurable) hp (by rwa [Measure.restrict_univ])
    (fun i => by rw [Measure.restrict_univ]; exact hvx i) hr hrR (subset_univ _) hz hw
  simpa only [Measure.restrict_univ] using h

end ReactionDiffusionLib.ParabolicSobolev

end
