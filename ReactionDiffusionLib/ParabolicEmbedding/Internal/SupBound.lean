/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.Box
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.ParabolicDist
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.ParabolicSobolev.Internal.LpAverage
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sup bounds and parabolic boxes for the whole-space embedding (internal)

Two elementary facts used to pass from the box (oscillation) estimates of the parabolic Sobolev
embedding to the norms of `C^{1+α,(1+α)/2}`:

* `norm_le_add_eLpNorm_of_oscillation_pbox`: if a continuous `f` agrees a.e. with `g ∈ L_q`,
  `q ≥ 1`, and oscillates by at most `K` on the unit box `B(z, 1)` with lower corner `z`, then
  `|f(z)| ≤ K + ‖g‖_q` (average `|f(z)| ≤ |f(z) − f(w)| + |f(w)|` over `w ∈ B(z, 1)`, which has
  measure `1`, and use Hölder's inequality);
* `mem_pbox_min_of_abs_sub_le`: two points `z, w` with `|z₀ − w₀| ≤ r²` and
  `|z_i − w_i| ≤ r` lie in one parabolic box `B(c, r)`; `parabolicDist_swap_le` gives these
  bounds with `r` the sup-norm parabolic distance `δ` (space-first layout of Chen).

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 1, (1.1).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Exercise 10.1.14.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set ReactionDiffusionLib.ParabolicSobolev
open scoped ENNReal

variable {d : ℕ}

/-- The lower corner `z` lies in the box `B(z, r)`, `r ≥ 0`. -/
theorem self_mem_pbox (z : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 ≤ r) : z ∈ pbox z r := by
  rw [mem_pbox]
  exact ⟨⟨le_rfl, by nlinarith⟩, fun i => ⟨le_rfl, by linarith⟩⟩

/-- **Mean-value sup bound.** If `f` is continuous, `f = g` a.e., `g ∈ L_q`, `q ≥ 1`, and
`|f(z) − f(w)| ≤ K` for `w ∈ B(z, 1)`, then `|f(z)| ≤ K + ‖g‖_q`. -/
theorem norm_le_add_eLpNorm_of_oscillation_pbox {F : Type*} [NormedAddCommGroup F]
    {f g : ℝ × (Fin d → ℝ) → F} (hf : Continuous f) (hfg : f =ᵐ[volume] g) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hg : MemLp g q volume) {K : ℝ} (z : ℝ × (Fin d → ℝ))
    (hK : ∀ w ∈ pbox z 1, ‖f z - f w‖ ≤ K) :
    ‖f z‖ ≤ K + (eLpNorm g q volume).toReal := by
  have hvol : volume.real (pbox z 1) = 1 := by rw [measureReal_pbox z zero_le_one]; simp
  have htop := volume_pbox_ne_top z zero_le_one
  have hint : IntegrableOn (fun w => ‖f w‖) (pbox z 1) volume :=
    hf.norm.continuousOn.integrableOn_compact (isCompact_pbox _ _)
  have hL := setIntegral_norm_le_measureReal_rpow_mul_eLpNorm htop hq
    (hg.mono_measure Measure.restrict_le_self)
  rw [hvol, Real.one_rpow, one_mul] at hL
  have hL' : (eLpNorm g q (volume.restrict (pbox z 1))).toReal ≤
      (eLpNorm g q volume).toReal :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hfg' : ∫ w in pbox z 1, ‖f w‖ = ∫ w in pbox z 1, ‖g w‖ :=
    integral_congr_ae (ae_restrict_of_ae (hfg.mono fun w hw => by simp only [hw]))
  calc ‖f z‖ = ∫ _ in pbox z 1, ‖f z‖ := by rw [setIntegral_const, hvol, one_smul]
    _ ≤ ∫ w in pbox z 1, (K + ‖f w‖) :=
        setIntegral_mono_on (integrableOn_const htop) ((integrableOn_const htop).add hint)
          (measurableSet_pbox _ _) fun w hw => by
            linarith [hK w hw, norm_sub_norm_le (f z) (f w)]
    _ = K + ∫ w in pbox z 1, ‖f w‖ := by
        rw [integral_add (integrableOn_const htop) hint, setIntegral_const, hvol, one_smul]
    _ ≤ _ := by linarith

theorem sub_min_le_abs_sub (a b : ℝ) : a - min a b ≤ |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, sub_self]; exact abs_nonneg _
  · rw [min_eq_right h]; exact le_abs_self _

/-- **Two points in one parabolic box.** If `|z₀ − w₀| ≤ r²` and `|z_i − w_i| ≤ r` for all
`i`, then `z` and `w` lie in the box `B(c, r)` with lower corner `c = min(z, w)`
(coordinatewise). -/
theorem mem_pbox_min_of_abs_sub_le {z w : ℝ × (Fin d → ℝ)} {r : ℝ}
    (ht : |z.1 - w.1| ≤ r ^ 2) (hx : ∀ i, |z.2 i - w.2 i| ≤ r) :
    z ∈ pbox (min z.1 w.1, fun i => min (z.2 i) (w.2 i)) r ∧
      w ∈ pbox (min z.1 w.1, fun i => min (z.2 i) (w.2 i)) r := by
  simp only [mem_pbox]
  refine ⟨⟨⟨min_le_left _ _, ?_⟩, fun i => ⟨min_le_left _ _, ?_⟩⟩,
    ⟨⟨min_le_right _ _, ?_⟩, fun i => ⟨min_le_right _ _, ?_⟩⟩⟩
  · linarith [sub_min_le_abs_sub z.1 w.1]
  · linarith [sub_min_le_abs_sub (z.2 i) (w.2 i), hx i]
  · rw [min_comm]; linarith [sub_min_le_abs_sub w.1 z.1, abs_sub_comm z.1 w.1]
  · rw [min_comm]; linarith [sub_min_le_abs_sub (w.2 i) (z.2 i), hx i,
      abs_sub_comm (z.2 i) (w.2 i)]

/-- The sup-norm parabolic distance `δ(X, Y) = max {|x − y|, |t − s|^{1/2}}` (Chen's layout
`X = (x, t)`) bounds the time gap by `δ²` and each space gap by `δ`. -/
theorem abs_sub_le_parabolicDist (X Y : (Fin d → ℝ) × ℝ) :
    |X.2 - Y.2| ≤ parabolicDist X Y ^ 2 ∧ ∀ i, |X.1 i - Y.1 i| ≤ parabolicDist X Y := by
  refine ⟨?_, fun i => ?_⟩
  · calc |X.2 - Y.2| = Real.sqrt |X.2 - Y.2| ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ parabolicDist X Y ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  · calc |X.1 i - Y.1 i| = ‖(X.1 - Y.1) i‖ := by rw [Real.norm_eq_abs, Pi.sub_apply]
      _ ≤ ‖X.1 - Y.1‖ := norm_le_pi_norm _ i
      _ ≤ parabolicDist X Y := le_max_left _ _

/-- `δ(X, Y) > 0` for `X ≠ Y`. -/
theorem parabolicDist_pos {X Y : (Fin d → ℝ) × ℝ} (h : X ≠ Y) : 0 < parabolicDist X Y := by
  by_contra hle
  rw [not_lt] at hle
  have h1 : ‖X.1 - Y.1‖ ≤ 0 := (le_max_left _ _).trans hle
  have h2 : Real.sqrt |X.2 - Y.2| ≤ 0 := (le_max_right _ _).trans hle
  have h2' : |X.2 - Y.2| ≤ 0 :=
    Real.sqrt_eq_zero'.1 (le_antisymm h2 (Real.sqrt_nonneg _))
  rw [abs_nonpos_iff, sub_eq_zero] at h2'
  rw [norm_le_zero_iff, sub_eq_zero] at h1
  exact h (Prod.ext h1 h2')

/-- **Two points in one box, Chen's layout.** For `X = (x, t)`, `Y = (y, s)` and
`δ = δ(X, Y)`, the swapped points `(t, x)`, `(s, y)` lie in one box `B(c, δ)`. -/
theorem swap_mem_pbox_parabolicDist (X Y : (Fin d → ℝ) × ℝ) :
    ∃ c, (X.2, X.1) ∈ pbox c (parabolicDist X Y) ∧ (Y.2, Y.1) ∈ pbox c (parabolicDist X Y) := by
  obtain ⟨ht, hx⟩ := abs_sub_le_parabolicDist X Y
  exact ⟨_, mem_pbox_min_of_abs_sub_le (z := (X.2, X.1)) (w := (Y.2, Y.1)) ht hx⟩

end ReactionDiffusionLib.ParabolicEmbedding

end
