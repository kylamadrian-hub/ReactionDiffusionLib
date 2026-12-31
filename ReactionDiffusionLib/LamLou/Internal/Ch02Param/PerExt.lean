/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Coord
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.MeasureTheory.Function.Floor
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToChen

/-!
# The time-periodic extension of a source (internal)

A source `f` on `Ω × (0, 1]` (space first) is
extended `1`-periodically in time by `perExt f (x, t) = f (x, toIocMod 1 0 t)`
(`toIocMod 1 0 t ∈ (0, 1]`, `t − toIocMod 1 0 t ∈ ℤ`):

* `perExt_add_one`, `perExt_of_mem`, `perExt_of_mem_Ioc_one_two`: periodicity, agreement with `f`
  on `(0, 1]`, and `f (x, t − 1)` on `(1, 2]`;
* `measurable_perExt`;
* `eLpNorm_perExt_le`: `‖perExt f‖_{L_q(Ω × (0, 2))} ≤ 2 ‖f‖_{L_q(Ω × (0, 1])}` (translation
  invariance of Lebesgue measure on the second period);
* `perSrc f`: the complex Krylov-side source `z ↦ perExt f (toSpaceFirst z)`, real, in
  `L_q((0, 2) × Ω)` (`memLp_perSrc`, `eLpNorm_perSrc_le`), with
  `(perSrc f (toTimeFirst X)).re = perExt f X`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.perExt`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.eLpNorm_perExt_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.memLp_perSrc`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter ReactionDiffusionLib.LamLou.Internal.Ch02Evol
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {N : ℕ}

attribute [local instance] volume_isAddHaarMeasure_eprod'

/-- `t ↦ toIocMod 1 0 t` is measurable. -/
theorem measurable_toIocMod_one : Measurable (toIocMod one_pos (0 : ℝ)) := by
  have e : toIocMod one_pos (0 : ℝ) = fun t => 0 + 1 - Int.fract ((0 + 1 - t) / 1) * 1 :=
    funext fun t => toIocMod_eq_sub_fract_mul one_pos 0 t
  rw [e]
  exact measurable_const.sub
    ((((measurable_const.sub measurable_id).div_const _).fract).mul_const _)

/-- **The `1`-periodic extension in time** of a function on `Ω × (0, 1]`. -/
def perExt (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  f (X.1, toIocMod one_pos 0 X.2)

theorem perExt_add_one (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (t : ℝ) : perExt f (x, t + 1) = perExt f (x, t) := by
  simp only [perExt, toIocMod_add_right]

theorem perExt_of_mem (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) {X : EuclideanSpace ℝ (Fin N) × ℝ}
    (hX : X.2 ∈ Ioc 0 1) : perExt f X = f X := by
  have h : toIocMod one_pos 0 X.2 = X.2 := (toIocMod_eq_self one_pos).2 (by simpa using hX)
  simp only [perExt, h]

theorem perExt_of_mem_Ioc_one_two (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    {X : EuclideanSpace ℝ (Fin N) × ℝ} (hX : X.2 ∈ Ioc 1 2) :
    perExt f X = f (X.1, X.2 - 1) := by
  have h1 := perExt_add_one f X.1 (X.2 - 1)
  rw [sub_add_cancel] at h1
  have h2 : ((X.1, X.2 - 1) : EuclideanSpace ℝ (Fin N) × ℝ).2 ∈ Ioc 0 1 :=
    ⟨by simp only; linarith [hX.1], by simp only; linarith [hX.2]⟩
  change perExt f (X.1, X.2) = _
  rw [h1, perExt_of_mem f h2]

theorem measurable_perExt {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : Measurable f) :
    Measurable (perExt f) :=
  hf.comp (measurable_fst.prodMk (measurable_toIocMod_one.comp measurable_snd))

/-- **`L_q` bound of the periodic extension on two periods.** -/
theorem eLpNorm_perExt_le {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : MeasurableSet Ω)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : Measurable f) :
    eLpNorm (perExt f) q (volume.restrict (Ω ×ˢ Ioo 0 2)) ≤
      2 * eLpNorm f q (volume.restrict (Ω ×ˢ Ioc 0 1)) := by
  set A : Set (EuclideanSpace ℝ (Fin N) × ℝ) := Ω ×ˢ Ioc 0 1 with hA
  set B : Set (EuclideanSpace ℝ (Fin N) × ℝ) := Ω ×ˢ Ioc 1 2 with hB
  have hAm : MeasurableSet A := hΩ.prod measurableSet_Ioc
  have hBm : MeasurableSet B := hΩ.prod measurableSet_Ioc
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), -1) with hh
  set g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := f ∘ (· + h) with hg
  have hgm : Measurable g := hf.comp (measurable_id.add_const _)
  -- the decomposition on `Ω × (0, 2)`
  have hdec : perExt f =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 2)] A.indicator f + B.indicator g := by
    filter_upwards [ae_restrict_mem (hΩ.prod measurableSet_Ioo)] with X hX
    simp only [Pi.add_apply]
    by_cases h1 : X.2 ≤ 1
    · have hXA : X ∈ A := ⟨hX.1, hX.2.1, h1⟩
      have hXB : X ∉ B := fun hb => by linarith [hb.2.1]
      rw [indicator_of_mem hXA, indicator_of_notMem hXB, add_zero,
        perExt_of_mem f ⟨hX.2.1, h1⟩]
    · push Not at h1
      have hXA : X ∉ A := fun ha => by linarith [ha.2.2]
      have hXB : X ∈ B := ⟨hX.1, h1, hX.2.2.le⟩
      rw [indicator_of_notMem hXA, indicator_of_mem hXB, zero_add,
        perExt_of_mem_Ioc_one_two f ⟨h1, hX.2.2.le⟩]
      simp only [hg, hh, Function.comp_apply, sub_eq_add_neg]
      congr 1
      ext <;> simp
  rw [eLpNorm_congr_ae hdec]
  refine (eLpNorm_add_le hq).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hAm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet,
    two_mul]
  gcongr
  · exact Measure.restrict_le_self
  · -- the second period: translation invariance
    have hpre : (· + h) ⁻¹' A = B := by
      ext X
      simp only [hA, hB, hh, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero,
        mem_Ioc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith
    have hmp := (measurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) h).restrict_preimage hAm
    rw [hpre] at hmp
    have he : eLpNorm g q (volume.restrict B) = eLpNorm f q (volume.restrict A) :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
    rw [← he]
    refine eLpNorm_mono_measure g ?_
    rw [Measure.restrict_restrict hBm]
    exact Measure.restrict_mono inter_subset_left le_rfl

/-- `perExt f ∈ L_q(Ω × (0, 2))` for `f ∈ L_q(Ω × (0, 1])` measurable. -/
theorem memLp_perExt {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : MeasurableSet Ω)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : Measurable f)
    (hfq : MemLp f q (volume.restrict (Ω ×ˢ Ioc 0 1))) :
    MemLp (perExt f) q (volume.restrict (Ω ×ˢ Ioo 0 2)) :=
  (eLpNorm_perExt_le hΩ hq hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfq)

/-- **The Krylov-side periodic source**, `z ↦ perExt f (x, t)` for `z = (t, x)`, complex. -/
def perSrc (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (z : ℝ × (Fin N → ℝ)) : ℂ :=
  ((perExt f (WithLp.toLp 2 z.2, z.1) : ℝ) : ℂ)

theorem perSrc_toTimeFirst (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) : perSrc f (toTimeFirst X) = (perExt f X : ℂ) := rfl

theorem perSrc_im (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (z : ℝ × (Fin N → ℝ)) :
    (perSrc f z).im = 0 := Complex.ofReal_im _

theorem perSrc_toTimeFirst_re (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) : (perSrc f (toTimeFirst X)).re = perExt f X :=
  Complex.ofReal_re _

theorem measurable_perSrc {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : Measurable f) :
    Measurable (perSrc f) :=
  Complex.measurable_ofReal.comp ((measurable_perExt hf).comp
    (((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd).prodMk measurable_fst))

/-- **`L_q` bound of the Krylov-side periodic source** on `(0, 2) × Ω`. -/
theorem eLpNorm_perSrc_le {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : Measurable f) :
    eLpNorm (perSrc f) q (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})) ≤
      2 * eLpNorm f q (volume.restrict (Ω ×ˢ Ioc 0 1)) := by
  rw [← eLpNorm_comp_toTimeFirst (measurableSet_cyl hΩ 2)
    (measurable_perSrc hf).aestronglyMeasurable, preimage_toTimeFirst_cyl]
  have e : eLpNorm (perSrc f ∘ toTimeFirst) q (volume.restrict (Ω ×ˢ Ioo 0 2)) =
      eLpNorm (perExt f) q (volume.restrict (Ω ×ˢ Ioo 0 2)) :=
    eLpNorm_congr_norm_ae ((measurable_perSrc hf).comp
      continuous_toTimeFirst.measurable).aestronglyMeasurable
      (measurable_perExt hf).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Function.comp_apply, perSrc_toTimeFirst, Complex.norm_real])
  rw [e]
  exact eLpNorm_perExt_le hΩ.measurableSet hq hf

/-- **The Krylov-side periodic source is in `L_q((0, 2) × Ω)`.** -/
theorem memLp_perSrc {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : Measurable f)
    (hfq : MemLp f q (volume.restrict (Ω ×ˢ Ioc 0 1))) :
    MemLp (perSrc f) q (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2})) :=
  (eLpNorm_perSrc_le hΩ hq hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hfq)

end ReactionDiffusionLib.LamLou.Internal.Ch02Param
