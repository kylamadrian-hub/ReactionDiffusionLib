/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.Energy

/-!
# Backward averages on `[0, 1]` (internal)

Lam–Lou, Remark 2.2.12 (p. 45); a one-dimensional lemma.
For `f : ℝ → ℝ` and `h > 0`, `A_h f(t) = (1/h) ∫_{(t − h)⁺}^t f` (`bavg`). For `f ∈ L²(0, 1)`:

* `integral_bavg_sq_le`: `∫_0^1 (A_h f)² ≤ ∫_0^1 f²` for `0 < h ≤ 1`;
* `tendsto_integral_mul_bavg`: `∫_0^1 g A_h f → ∫_0^1 g f` as `h → 0⁺`, for `g ∈ L²(0, 1)`
  (density of bounded continuous functions, uniform continuity on `[−1, 1]`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_bavg_sq_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.tendsto_integral_mul_bavg`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The backward average `A_h f(t) = (1/h) ∫_{(t − h)⁺}^t f`. -/
@[expose] def bavg (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := (∫ s in (max (t - h) 0)..t, f s) / h

theorem max_sub_mem_Icc {h t : ℝ} (hh : 0 ≤ h) (ht : t ∈ Icc (0 : ℝ) 1) :
    max (t - h) 0 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩

theorem intervalIntegrable_of_Icc {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume a b :=
  (hf.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- `A_h f(t) = (F(t) − F((t − h)⁺)) / h` with `F(t) = ∫_0^t f`. -/
theorem bavg_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) {h : ℝ} (hh : 0 ≤ h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    bavg h f t = ((∫ s in (0 : ℝ)..t, f s) - ∫ s in (0 : ℝ)..(max (t - h) 0), f s) / h := by
  rw [bavg, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_Icc hf (left_mem_Icc.2 zero_le_one) ht)
    (intervalIntegrable_of_Icc hf (left_mem_Icc.2 zero_le_one) (max_sub_mem_Icc hh ht))]

theorem continuousOn_primitive01 {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 1) (μ := volume)
    (f := f) (by rwa [uIcc_of_le zero_le_one])
  simpa [uIcc_of_le zero_le_one] using this

theorem continuousOn_bavg {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) {h : ℝ} (hh : 0 ≤ h) :
    ContinuousOn (bavg h f) (Icc 0 1) := by
  have hF := continuousOn_primitive01 hf
  have h1 : ContinuousOn (fun t => ((∫ s in (0 : ℝ)..t, f s) -
      ∫ s in (0 : ℝ)..(max (t - h) 0), f s) / h) (Icc 0 1) :=
    (hF.sub (hF.comp ((continuous_id.sub continuous_const).max continuous_const).continuousOn
      fun t ht => max_sub_mem_Icc hh ht)).div_const h
  exact h1.congr fun t ht => bavg_eq hf hh ht

/-- **Cauchy–Schwarz for the backward average**: `(A_h f(t))² ≤ (1/h) ∫_{(t − h)⁺}^t f²`. -/
theorem bavg_sq_le {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1))
    (hf2 : IntegrableOn (fun s => f s ^ 2) (Icc 0 1)) {h : ℝ} (hh : 0 < h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    bavg h f t ^ 2 ≤ (∫ s in (max (t - h) 0)..t, f s ^ 2) / h := by
  set a := max (t - h) 0 with ha
  have hat : a ≤ t := max_le (by linarith) ht.1
  have hta : t - a ≤ h := by linarith [le_max_left (t - h) 0]
  have haI := max_sub_mem_Icc hh.le ht
  have hsub : Ioc a t ⊆ Icc 0 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc haI.1 ht.2)
  have hCS := sq_integral_mul_le (μ := volume.restrict (Ioc a t)) (f := f) (g := fun _ => 1)
    (hf2.mono_set hsub) (by simp) ((hf.mono_set hsub).mul_const 1)
  have hμ : (volume.restrict (Ioc a t)).real univ = t - a := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, hμ] at hCS
  have hI2 : 0 ≤ ∫ s in Ioc a t, f s ^ 2 := setIntegral_nonneg measurableSet_Ioc
    fun _ _ => sq_nonneg _
  rw [bavg, intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat, div_pow,
    div_le_div_iff₀ (by positivity) hh]
  calc (∫ s in Ioc a t, f s) ^ 2 * h ≤ ((∫ s in Ioc a t, f s ^ 2) * (t - a)) * h :=
        mul_le_mul_of_nonneg_right hCS hh.le
    _ ≤ ((∫ s in Ioc a t, f s ^ 2) * h) * h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hta hI2) hh.le
    _ = (∫ s in Ioc a t, f s ^ 2) * h ^ 2 := by ring

/-- **`A_h` is a contraction on `L²(0, 1)`**: `∫_0^1 (A_h f)² ≤ ∫_0^1 f²` for `0 < h ≤ 1`. -/
theorem integral_bavg_sq_le {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1))
    (hf2 : IntegrableOn (fun s => f s ^ 2) (Icc 0 1)) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    ∫ t in (0 : ℝ)..1, bavg h f t ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f s ^ 2 with hF
  have hFc : ContinuousOn F (Icc 0 1) := continuousOn_primitive01 hf2
  have hFle : ∀ t ∈ Icc (0 : ℝ) 1, F t ≤ F 1 := fun t ht => by
    have e := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_Icc hf2 (left_mem_Icc.2 zero_le_one) ht)
      (intervalIntegrable_of_Icc hf2 ht (right_mem_Icc.2 zero_le_one))
    have h0 : 0 ≤ ∫ s in t..1, f s ^ 2 :=
      intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _
    simp only [hF]
    linarith
  have hsh : ContinuousOn (fun t => F (max (t - h) 0)) (Icc 0 1) :=
    hFc.comp ((continuous_id.sub continuous_const).max continuous_const).continuousOn
      fun t ht => max_sub_mem_Icc hh.le ht
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, bavg h f t ^ 2 ≤ (F t - F (max (t - h) 0)) / h := fun t ht => by
    have := bavg_sq_le hf hf2 hh ht
    have e : F t - F (max (t - h) 0) = ∫ s in (max (t - h) 0)..t, f s ^ 2 :=
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_Icc hf2 (left_mem_Icc.2 zero_le_one) ht)
        (intervalIntegrable_of_Icc hf2 (left_mem_Icc.2 zero_le_one) (max_sub_mem_Icc hh.le ht))
    rw [e]; exact this
  have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => bavg h f t ^ 2)
    (g := fun t => (F t - F (max (t - h) 0)) / h) zero_le_one
    (((continuousOn_bavg hf hh.le).pow 2).intervalIntegrable_of_Icc zero_le_one)
    (((hFc.sub hsh).div_const h).intervalIntegrable_of_Icc zero_le_one) hb
  -- the shifted integral
  have hi : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a ≤ b →
      IntervalIntegrable (fun t => F (max (t - h) 0)) volume a b :=
    fun a b ha hb hab => (hsh.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hFi : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable F volume a b :=
    fun a b ha hb hab => (hFc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hF0 : F 0 = 0 := by simp [hF]
  have e1 : ∫ t in (0 : ℝ)..1, F (max (t - h) 0) = ∫ t in (0 : ℝ)..(1 - h), F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := h) (hi 0 h le_rfl h1 hh.le)
      (hi h 1 hh.le le_rfl h1)]
    have e2 : ∫ t in (0 : ℝ)..h, F (max (t - h) 0) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
        rw [uIcc_of_le hh.le] at ht
        simp only [max_eq_right (by linarith [ht.2] : t - h ≤ 0), hF0]]
      simp
    have e3 : ∫ t in h..1, F (max (t - h) 0) = ∫ t in (0 : ℝ)..(1 - h), F t := by
      rw [intervalIntegral.integral_congr (g := fun t => F (t - h)) fun t ht => by
        rw [uIcc_of_le h1] at ht
        simp only [max_eq_left (by linarith [ht.1] : 0 ≤ t - h)]]
      rw [intervalIntegral.integral_comp_sub_right (fun t => F t) h, sub_self]
    rw [e2, e3, zero_add]
  have e4 : ∫ t in (0 : ℝ)..1, (F t - F (max (t - h) 0)) / h =
      (∫ t in (1 - h)..1, F t) / h := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (hFi 0 1 le_rfl le_rfl zero_le_one) (hi 0 1 le_rfl le_rfl zero_le_one), e1,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 1 - h)
        (hFi 0 (1 - h) le_rfl (by linarith) (by linarith))
        (hFi (1 - h) 1 (by linarith) le_rfl (by linarith))]
    ring_nf
  have e5 : ∫ t in (1 - h)..1, F t ≤ ∫ _ in (1 - h)..1, F 1 :=
    intervalIntegral.integral_mono_on (by linarith) (hFi (1 - h) 1 (by linarith) le_rfl
      (by linarith)) intervalIntegrable_const fun t ht =>
        hFle t ⟨by linarith [ht.1], ht.2⟩
  simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e5
  rw [e4] at hm
  have : (∫ t in (1 - h)..1, F t) / h ≤ F 1 := by
    rw [div_le_iff₀ hh]; linarith
  exact hm.trans this

/-- `L²(0, 1)` functions and their squares are integrable on `[0, 1]`. -/
theorem integrableOn_Icc_of_memLp {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioc 0 1))) :
    IntegrableOn f (Icc 0 1) ∧ IntegrableOn (fun s => f s ^ 2) (Icc 0 1) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have h1 : IntegrableOn f (Ioc 0 1) := hf.integrable one_le_two
  have h2 : IntegrableOn (fun s => f s ^ 2) (Ioc 0 1) := hf.integrable_sq
  exact ⟨(integrableOn_Icc_iff_integrableOn_Ioc (f := f)).2 h1,
    (integrableOn_Icc_iff_integrableOn_Ioc (f := fun s => f s ^ 2)).2 h2⟩

/-- From `‖φ‖₂ ≤ δ` to `∫ φ² ≤ δ²`. -/
theorem integral_sq_le_of_eLpNorm_le_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hφ : MemLp φ 2 μ)
    (h : eLpNorm φ 2 μ ≤ ENNReal.ofReal δ) : ∫ x, φ x ^ 2 ∂μ ≤ δ ^ 2 := by
  rw [hφ.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff hδ] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  rw [← one_div, ← Real.sqrt_eq_rpow] at h
  have hA : 0 ≤ ∫ x, φ x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  calc _ = (√(∫ x, φ x ^ 2 ∂μ)) ^ 2 := (Real.sq_sqrt hA).symm
    _ ≤ δ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- **Cauchy–Schwarz on `[0, 1]`** with absolute values. -/
theorem abs_integral01_mul_le {g w : ℝ → ℝ} (hg2 : IntegrableOn (fun s => g s ^ 2) (Ioc 0 1))
    (hw2 : IntegrableOn (fun s => w s ^ 2) (Ioc 0 1))
    (hgw : IntegrableOn (fun s => g s * w s) (Ioc 0 1)) :
    |∫ t in (0 : ℝ)..1, g t * w t| ≤
      √(∫ t in (0 : ℝ)..1, g t ^ 2) * √(∫ t in (0 : ℝ)..1, w t ^ 2) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (sq_integral_mul_le hg2 hw2 hgw)

/-- For a bounded continuous `k`, `∫_0^1 (A_h k − k)² ≤ ε` for all small `h > 0`. -/
theorem eventually_integral_bavg_sub_sq_le (k : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∫ t in (0 : ℝ)..1, (bavg h k t - k t) ^ 2 ≤ ε := by
  set C := ‖k‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have hkb : ∀ s, |k s| ≤ C := fun s => by
    simpa [Real.norm_eq_abs] using k.norm_coe_le_norm s
  have huc := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    k.continuous.continuousOn
  obtain ⟨δ, hδ, hδk⟩ := Metric.uniformContinuousOn_iff.1 huc (√(ε / 2)) (by positivity)
  have hpos : (0 : ℝ) < min (min δ 1) (ε / (8 * C ^ 2 + 1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
  have hh0 : 0 < h := hh.1
  have hhδ : h < δ := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh1 : h < 1 := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhε : h < ε / (8 * C ^ 2 + 1) := hh.2.trans_le (min_le_right _ _)
  have hkI : IntegrableOn k (Icc 0 1) := k.continuous.continuousOn.integrableOn_Icc
  have hwc : ContinuousOn (fun t => (bavg h k t - k t) ^ 2) (Icc 0 1) :=
    ((continuousOn_bavg hkI hh0.le).sub k.continuous.continuousOn).pow 2
  -- pointwise bounds
  have hbig : ∀ t ∈ Icc h 1, (bavg h k t - k t) ^ 2 ≤ ε / 2 := by
    intro t ht
    have hmax : max (t - h) 0 = t - h := max_eq_left (by linarith [ht.1])
    have e : bavg h k t - k t = (∫ s in (t - h)..t, (k s - k t)) / h := by
      rw [bavg, hmax, intervalIntegral.integral_sub (k.continuous.intervalIntegrable _ _)
        intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]
      field_simp
    have hn : ‖∫ s in (t - h)..t, (k s - k t)‖ ≤ √(ε / 2) * |t - (t - h)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le (by linarith)] at hs
      have h1 := hδk s ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩ t
        ⟨by linarith [ht.1], ht.2⟩ (by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1])
      rw [Real.dist_eq] at h1
      exact (Real.norm_eq_abs _).le.trans h1.le
    rw [sub_sub_cancel, abs_of_pos hh0, Real.norm_eq_abs] at hn
    rw [e, div_pow]
    have h2 : (∫ s in (t - h)..t, (k s - k t)) ^ 2 ≤ (√(ε / 2) * h) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsmall : ∀ t ∈ Icc 0 h, (bavg h k t - k t) ^ 2 ≤ 4 * C ^ 2 := by
    intro t ht
    have hmax : max (t - h) 0 = 0 := max_eq_right (by linarith [ht.2])
    have hn : ‖∫ s in (0 : ℝ)..t, k s‖ ≤ C * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => k.norm_coe_le_norm s
    rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hn
    have hb : |bavg h k t| ≤ C := by
      rw [bavg, hmax, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
      nlinarith [ht.2]
    have h3 : |bavg h k t - k t| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hkb t])
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := h)
    ((hwc.mono (Icc_subset_Icc le_rfl hh1.le)).intervalIntegrable_of_Icc hh0.le)
    ((hwc.mono (Icc_subset_Icc hh0.le le_rfl)).intervalIntegrable_of_Icc hh1.le)]
  have i1 : ∫ t in (0 : ℝ)..h, (bavg h k t - k t) ^ 2 ≤ ∫ _ in (0 : ℝ)..h, 4 * C ^ 2 :=
    intervalIntegral.integral_mono_on hh0.le
      ((hwc.mono (Icc_subset_Icc le_rfl hh1.le)).intervalIntegrable_of_Icc hh0.le)
      intervalIntegrable_const hsmall
  have i2 : ∫ t in h..1, (bavg h k t - k t) ^ 2 ≤ ∫ _ in h..1, ε / 2 :=
    intervalIntegral.integral_mono_on hh1.le
      ((hwc.mono (Icc_subset_Icc hh0.le le_rfl)).intervalIntegrable_of_Icc hh1.le)
      intervalIntegrable_const hbig
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at i1 i2
  have h5 : h * (4 * C ^ 2) ≤ ε / 2 := by
    have h6 : h * (8 * C ^ 2 + 1) < ε := by rwa [lt_div_iff₀ (by positivity)] at hhε
    nlinarith [sq_nonneg C]
  nlinarith

/-- **Weak convergence of backward averages in `L²(0, 1)`**: `∫_0^1 g A_h f → ∫_0^1 g f` as
`h → 0⁺`. -/
theorem tendsto_integral_mul_bavg {f g : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioc 0 1)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) :
    Tendsto (fun h => ∫ t in (0 : ℝ)..1, g t * bavg h f t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, g t * f t)) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  rw [Metric.tendsto_nhds]
  intro η hη
  set S := √(∫ t in (0 : ℝ)..1, g t ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set δ := η / (3 * S + 3) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨k, hk, hkL⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.2 hδ).ne'
  have hfk := hf.sub hkL
  have hfk2 : ∫ t in (0 : ℝ)..1, (f t - k t) ^ 2 ≤ δ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_sq_le_of_eLpNorm_le_ofReal hδ.le hfk hk
  obtain ⟨hgI, hg2⟩ := integrableOn_Icc_of_memLp hg
  obtain ⟨hfkI, hfk2I⟩ := integrableOn_Icc_of_memLp hfk
  have hfI := (integrableOn_Icc_of_memLp hf).1
  have hkI : IntegrableOn k (Icc 0 1) := k.continuous.continuousOn.integrableOn_Icc
  have hIoc : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  filter_upwards [eventually_integral_bavg_sub_sq_le k (pow_pos hδ 2),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hkh hh
  have hh0 : 0 < h := hh.1
  set w1 : ℝ → ℝ := bavg h (fun s => f s - k s) with hw1
  set w2 : ℝ → ℝ := fun t => bavg h k t - k t with hw2
  have hw1c : ContinuousOn w1 (Icc 0 1) := continuousOn_bavg hfkI hh0.le
  have hw2c : ContinuousOn w2 (Icc 0 1) :=
    (continuousOn_bavg hkI hh0.le).sub k.continuous.continuousOn
  have hbc : ContinuousOn (bavg h f) (Icc 0 1) := continuousOn_bavg hfI hh0.le
  -- decomposition
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, bavg h f t = w1 t + bavg h k t := fun t ht => by
    have hi : ∀ φ : ℝ → ℝ, IntegrableOn φ (Icc 0 1) →
        IntervalIntegrable φ volume (max (t - h) 0) t := fun φ hφ =>
      intervalIntegrable_of_Icc hφ (max_sub_mem_Icc hh0.le ht) ht
    simp only [hw1, bavg]
    rw [intervalIntegral.integral_sub (hi f hfI) (hi k hkI)]
    ring
  have hgi : ∀ {w : ℝ → ℝ}, ContinuousOn w (Icc 0 1) →
      IntervalIntegrable (fun t => g t * w t) volume 0 1 := fun hw =>
    (intervalIntegrable_of_Icc hgI (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)).mul_continuousOn
      (by rwa [uIcc_of_le zero_le_one])
  have hgf : IntervalIntegrable (fun t => g t * f t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hg.integrable_mul hf)
  have hgfk : IntervalIntegrable (fun t => g t * (k t - f t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (hg.integrable_mul (hkL.sub hf))
  have hsplit : (∫ t in (0 : ℝ)..1, g t * bavg h f t) - ∫ t in (0 : ℝ)..1, g t * f t =
      (∫ t in (0 : ℝ)..1, g t * w1 t) + (∫ t in (0 : ℝ)..1, g t * w2 t) +
        ∫ t in (0 : ℝ)..1, g t * (k t - f t) := by
    rw [← intervalIntegral.integral_sub (hgi hbc) hgf, ← intervalIntegral.integral_add
      (hgi hw1c) (hgi hw2c), ← intervalIntegral.integral_add ((hgi hw1c).add (hgi hw2c)) hgfk]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hlin t ht, hw2]
    ring
  -- the three Cauchy–Schwarz bounds
  have hg2' : IntegrableOn (fun s => g s ^ 2) (Ioc 0 1) := hg2.mono_set hIoc
  have hCSc : ∀ {w : ℝ → ℝ}, ContinuousOn w (Icc 0 1) →
      |∫ t in (0 : ℝ)..1, g t * w t| ≤ S * √(∫ t in (0 : ℝ)..1, w t ^ 2) := fun hw =>
    abs_integral01_mul_le hg2' (((hw.pow 2).integrableOn_Icc).mono_set hIoc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hgi hw))
  have b1 : |∫ t in (0 : ℝ)..1, g t * w1 t| ≤ S * δ := by
    refine (hCSc hw1c).trans (mul_le_mul_of_nonneg_left ?_ hS0)
    have h1 := integral_bavg_sq_le hfkI hfk2I hh0 hh.2.le
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt (h1.trans hfk2)
  have b2 : |∫ t in (0 : ℝ)..1, g t * w2 t| ≤ S * δ := by
    refine (hCSc hw2c).trans (mul_le_mul_of_nonneg_left ?_ hS0)
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt hkh
  have b3 : |∫ t in (0 : ℝ)..1, g t * (k t - f t)| ≤ S * δ := by
    have hkf2 : IntegrableOn (fun s => (k s - f s) ^ 2) (Ioc 0 1) := (hkL.sub hf).integrable_sq
    refine (abs_integral01_mul_le hg2' hkf2 (hg.integrable_mul (hkL.sub hf))).trans
      (mul_le_mul_of_nonneg_left ?_ hS0)
    rw [← Real.sqrt_sq hδ.le]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) hfk2)
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [Real.dist_eq, hsplit]
  have h3 : 3 * (S * δ) < η := by
    rw [hδdef, ← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ |(∫ t in (0 : ℝ)..1, g t * w1 t) + ∫ t in (0 : ℝ)..1, g t * w2 t| +
        |∫ t in (0 : ℝ)..1, g t * (k t - f t)| := abs_add_le _ _
    _ ≤ |∫ t in (0 : ℝ)..1, g t * w1 t| + |∫ t in (0 : ℝ)..1, g t * w2 t| +
        |∫ t in (0 : ℝ)..1, g t * (k t - f t)| := by gcongr; exact abs_add_le _ _
    _ < η := by linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
