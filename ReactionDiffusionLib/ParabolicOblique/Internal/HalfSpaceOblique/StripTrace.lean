/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.SliceAe
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strip estimate for functions vanishing on `{x^k = 0}`

Our own lemma (Step 2 (b) of the oblique model, the boundary condition). Write points of
`ℝ × ℝ^{d+1}` as `sliceIncl k s w` (`s = x^k`, `w = (t, x′)`). If `g` vanishes on `{x^k = 0}`
and `∂_{x^k} g = h` with `h` continuous, then for `0 < s ≤ 2δ`
`|g(s, w)| ≤ ∫_0^{2δ} |h(r, w)| dr` (`enorm_slice_le`), hence for every measurable set `W` of
tangential variables
`∫_0^{2δ} ∫_W |g| ≤ 2δ ∫_0^{2δ} ∫_W |h|` (`lintegral_strip_le`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

theorem continuous_sliceSplit_symm (k : Fin (d + 1)) : Continuous (sliceSplit k).symm := by
  have e : ⇑(sliceSplit k).symm = fun p : ℝ × (ℝ × (Fin d → ℝ)) =>
      ((p.2.1, Fin.insertNth k p.1 p.2.2) : ℝ × (Fin (d + 1) → ℝ)) := by
    funext p; rfl
  rw [e]
  refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun j => ?_)
  refine Fin.succAboveCases k ?_ (fun i => ?_) j
  · simp only [Fin.insertNth_apply_same]; exact continuous_fst
  · simp only [Fin.insertNth_apply_succAbove]
    exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)

theorem continuous_sliceIncl' (k : Fin (d + 1)) (w : ℝ × (Fin d → ℝ)) :
    Continuous fun r : ℝ => sliceIncl k r w :=
  (continuous_sliceSplit_symm k).comp (continuous_id.prodMk continuous_const)

/-- **Pointwise strip bound** (fundamental theorem of calculus in `x^k`). -/
theorem enorm_slice_le (k : Fin (d + 1)) {g h : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hh : Continuous h) (hg0 : ∀ w, g (sliceIncl k 0 w) = 0)
    (hgd : ∀ w r, HasDerivAt (fun s => g (sliceIncl k s w)) (h (sliceIncl k r w)) r)
    {δ : ℝ} (w : ℝ × (Fin d → ℝ)) {s : ℝ} (hs : s ∈ Ioc 0 (2 * δ)) :
    ‖g (sliceIncl k s w)‖ₑ ≤ ∫⁻ r in Ioc 0 (2 * δ), ‖h (sliceIncl k r w)‖ₑ := by
  have hc : Continuous fun r => h (sliceIncl k r w) :=
    hh.comp (continuous_sliceIncl' k w)
  have hftc : ∫ r in (0 : ℝ)..s, h (sliceIncl k r w) =
      g (sliceIncl k s w) - g (sliceIncl k 0 w) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hgd w r)
      (hc.intervalIntegrable _ _)
  rw [hg0, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le hs.1.le]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  exact lintegral_mono_set (Ioc_subset_Ioc_right hs.2)

/-- **Integrated strip bound.** -/
theorem lintegral_strip_le (k : Fin (d + 1)) {g h : ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hh : Continuous h) (hg0 : ∀ w, g (sliceIncl k 0 w) = 0)
    (hgd : ∀ w r, HasDerivAt (fun s => g (sliceIncl k s w)) (h (sliceIncl k r w)) r)
    (δ : ℝ) (W : Set (ℝ × (Fin d → ℝ))) :
    ∫⁻ s in Ioc 0 (2 * δ), ∫⁻ w in W, ‖g (sliceIncl k s w)‖ₑ ≤
      ENNReal.ofReal (2 * δ) * ∫⁻ s in Ioc 0 (2 * δ), ∫⁻ w in W, ‖h (sliceIncl k s w)‖ₑ := by
  have hm : Measurable (Function.uncurry fun (w : ℝ × (Fin d → ℝ)) (r : ℝ) =>
      ‖h (sliceIncl k r w)‖ₑ) := by
    have : Continuous fun p : (ℝ × (Fin d → ℝ)) × ℝ => h ((sliceSplit k).symm (p.2, p.1)) :=
      hh.comp (continuous_sliceSplit_symm k |>.comp (continuous_snd.prodMk continuous_fst))
    exact this.measurable.eNorm
  calc ∫⁻ s in Ioc 0 (2 * δ), ∫⁻ w in W, ‖g (sliceIncl k s w)‖ₑ
      ≤ ∫⁻ _s in Ioc 0 (2 * δ), ∫⁻ w in W, ∫⁻ r in Ioc 0 (2 * δ), ‖h (sliceIncl k r w)‖ₑ := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        exact lintegral_mono fun w => enorm_slice_le k hh hg0 hgd w hs
    _ = ENNReal.ofReal (2 * δ) *
          ∫⁻ w in W, ∫⁻ r in Ioc 0 (2 * δ), ‖h (sliceIncl k r w)‖ₑ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ = ENNReal.ofReal (2 * δ) * ∫⁻ s in Ioc 0 (2 * δ), ∫⁻ w in W, ‖h (sliceIncl k s w)‖ₑ := by
        rw [lintegral_lintegral_swap (hm.aemeasurable)]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
