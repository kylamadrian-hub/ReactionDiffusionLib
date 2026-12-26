/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.TimeReversal

/-!
# Restriction from `(T, ∞) × Ω` to `(T, T′) × Ω`

* `W^{1,2}_p` restricts to subsets by the existing `Krylov.IsW12pSobolev.mono`
  (`Krylov/Internal/Ch04b/Half.lean`); it is not restated here.
* `IsLiftClassG.restrict_subset`: the lift class `G` restricts to subsets (the defining sequence
  is kept).
* `IsW01pZero.restrict_lt`: `h ∈ W̊^{0,1}_p(Q)` implies `h ∈ W̊^{0,1}_p(Q ∩ {t < T′})`, for
  `1 ≤ p < ∞`. This is the mirror image of the existing `IsW01pZero.restrict_time`
  (`Assembly/FunctionSpaces.lean`, restriction to `{t > T}`), and it is derived from it by
  conjugation with the time reversal `ρ(t, x) = (−t, x)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-! ### Restriction of `G` -/

theorem tendsto_eLpNorm_restrict_subset {Ω Ω' : Set (ℝ × (Fin d → ℝ))} (hs : Ω' ⊆ Ω)
    {p : ℝ≥0∞} {F : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    (h : Tendsto (fun n => eLpNorm (F n) p (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) p (volume.restrict Ω')) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)

/-- **Restriction in the lift class `G`.** -/
theorem IsLiftClassG.restrict_subset {p : ℝ≥0∞} {Q Q' : Set (ℝ × (Fin d → ℝ))}
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p Q g gt gx) (hs : Q' ⊆ Q) : IsLiftClassG p Q' g gt gx := by
  obtain ⟨hL, htL, hxL, ψ, hψ, hc, hct, hcx⟩ := hg
  have hle : volume.restrict Q' ≤ volume.restrict Q := Measure.restrict_mono hs le_rfl
  exact ⟨hL.mono_measure hle, htL.mono_measure hle, fun i => (hxL i).mono_measure hle, ψ, hψ,
    tendsto_eLpNorm_restrict_subset hs hc, tendsto_eLpNorm_restrict_subset hs hct,
    fun i => tendsto_eLpNorm_restrict_subset hs (hcx i)⟩

/-! ### Restriction of `W̊^{0,1}_p` in time -/

/-- **Restriction of `W̊^{0,1}_p` in time**: `h ∈ W̊^{0,1}_p(Q)` implies
`h ∈ W̊^{0,1}_p(Q ∩ {t < T′})` (`1 ≤ p < ∞`). The existing `IsW01pZero.restrict_time`
(restriction to `{t > T}`) conjugated by the time reversal `ρ`. -/
theorem IsW01pZero.restrict_lt {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} (T' : ℝ) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : IsW01pZero p Q h) : IsW01pZero p (Q ∩ {z | z.1 < T'}) h := by
  have h1 := (IsW01pZero.comp_timeRev hh).restrict_time hp1 hpt (-T')
  have h2 := IsW01pZero.comp_timeRev h1
  have hset : timeRev ⁻¹' (timeRev ⁻¹' Q ∩ {z : ℝ × (Fin d → ℝ) | -T' < z.1}) =
      Q ∩ {z | z.1 < T'} := by
    ext z
    simp only [mem_preimage, mem_inter_iff, timeRev_timeRev, mem_ofPred_eq, timeRev_fst]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hset] at h2
  simpa only [timeRev_timeRev] using h2

end ReactionDiffusionLib.ParabolicOblique.IVP

end
