/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.Stopping
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import TauCeti.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Krylov, Corollary 3.2.3 and Theorem 3.2.4: `‖𝓜g‖_p ≤ q‖g‖_p`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
§2:1, pp. 78–80.

* `lintegral_rpow_le_of_mul_measure_lt_le`: Krylov's argument on p. 79: if
  `t |{F > t}| ≤ ∫_{F > t} g` for all `t > 0` and `g ∈ 𝓛₁`, then `‖F‖_p ≤ q ‖g‖_p`,
  `q = p/(p−1)`. The layer cake formula (`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`)
  and the Tonelli exchange (`TauCeti.lintegral_mul_setLIntegral_eq`) are from TauCeti.
* `IsFiltrationOfPartitionsR.cor_3_2_3`, `IsFiltrationOfPartitionsR.thm_3_2_4`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `(⨆ n, a n) ^ p = ⨆ n, a n ^ p` for `p > 0`. -/
theorem iSup_rpow_eq {ι : Sort*} (a : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ n, a n) ^ p = ⨆ n, a n ^ p :=
  Monotone.map_iSup_of_continuousAt (f := fun y : ℝ≥0∞ => y ^ p)
    ENNReal.continuous_rpow_const.continuousAt (ENNReal.monotone_rpow_of_nonneg hp.le)
    (by simp [ENNReal.zero_rpow_of_pos hp])

theorem rpow_one_div_le_iff' {a K : ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    a ^ (1 / p) ≤ K ↔ a ≤ K ^ p := by
  conv_lhs => rw [← ENNReal.rpow_le_rpow_iff hp]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem eLpNorm_eq_lintegral_rpow_of_measurable {F : Ω → ℝ≥0∞} (hF : AEMeasurable F μ)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm F p μ = (∫⁻ x, F x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hF.aestronglyMeasurable]
  simp only [eNorm_eq_self]

/-- **Krylov, p. 79 (proof of Corollary 3.2.3).** If `F` is measurable, `g ∈ 𝓛₁`, and
`t |{F > t}| ≤ ∫_{F > t} g` for every `t > 0`, then `‖F‖_p ≤ q‖g‖_p`, `q = p/(p − 1)`. -/
theorem lintegral_rpow_le_of_mul_measure_lt_le [SFinite μ] {F g : Ω → ℝ≥0∞}
    (hF : Measurable F) (hg : AEMeasurable g μ) (hg1 : ∫⁻ x, g x ∂μ ≠ ∞) {p : ℝ} (hp : 1 < p)
    (hweak : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {x | ENNReal.ofReal t < F x} ≤
      ∫⁻ x in {x | ENNReal.ofReal t < F x}, g x ∂μ) :
    (∫⁻ x, F x ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set K := ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) with hK
  -- The truncations `F_ν = min F ν`.
  have htrunc : ∀ ν : ℕ, ∫⁻ x, min (F x) ν ^ p ∂μ ≤ K ^ p := by
    intro ν
    set Fν : Ω → ℝ≥0∞ := fun x => min (F x) ν with hFν_def
    have hFν : Measurable Fν := hF.min measurable_const
    -- Step 1: `∫ F_ν^p ≤ q ∫ g F_ν^{p-1}`.
    have h1 : ∫⁻ x, Fν x ^ p ∂μ ≤ ENNReal.ofReal (p / (p - 1)) *
        ∫⁻ x, g x * Fν x ^ (p - 1) ∂μ := by
      rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hFν.aemeasurable hp0]
      have hR : MeasurableSet {z : ℝ × Ω | ENNReal.ofReal z.1 < Fν z.2} :=
        measurableSet_lt measurable_fst.ennreal_ofReal (hFν.comp measurable_snd)
      have hpt : ∀ t ∈ Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < Fν x} *
          ENNReal.ofReal (t ^ (p - 1)) ≤ ENNReal.ofReal (t ^ (p - 2)) *
            ∫⁻ x in {x | ENNReal.ofReal t < Fν x}, g x ∂μ := by
        intro t (ht : 0 < t)
        by_cases htν : ENNReal.ofReal t < ν
        · have hset : {x | ENNReal.ofReal t < Fν x} = {x | ENNReal.ofReal t < F x} := by
            ext x
            simp [hFν_def, lt_min_iff, htν]
          rw [hset, show t ^ (p - 1) = t * t ^ (p - 2) by
            rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht, Real.rpow_one],
            ENNReal.ofReal_mul ht.le]
          calc μ {x | ENNReal.ofReal t < F x} * (ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 2)))
              = (ENNReal.ofReal t * μ {x | ENNReal.ofReal t < F x}) *
                  ENNReal.ofReal (t ^ (p - 2)) := by ring
            _ ≤ (∫⁻ x in {x | ENNReal.ofReal t < F x}, g x ∂μ) *
                  ENNReal.ofReal (t ^ (p - 2)) := by gcongr; exact hweak t ht
            _ = _ := mul_comm _ _
        · have hset : {x | ENNReal.ofReal t < Fν x} = ∅ := by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (min_le_right _ _).trans (not_lt.1 htν)
          simp [hset]
      calc ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
            μ {x | ENNReal.ofReal t < Fν x} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
              ∫⁻ x in {x | ENNReal.ofReal t < Fν x}, g x ∂μ := by
            gcongr 1
            exact setLIntegral_mono' measurableSet_Ioi hpt
        _ = ENNReal.ofReal p * ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
              {t : ℝ | ENNReal.ofReal t < Fν x}.indicator
                (fun t => ENNReal.ofReal (t ^ (p - 2))) t) * g x ∂μ := by
            rw [TauCeti.lintegral_mul_setLIntegral_eq (R := fun t x => ENNReal.ofReal t < Fν x)
              hR hg (by fun_prop)]
        _ = ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (1 / (p - 1)) * (g x * Fν x ^ (p - 1)) ∂μ := by
            congr 1
            refine lintegral_congr fun x => ?_
            have := TauCeti.lintegral_indicator_ofReal_rpow_Ioi (s := p - 2) (by linarith)
              one_pos (Fν x)
            simp only [one_mul, Real.one_rpow, show p - 2 + 1 = p - 1 by ring] at this
            rw [this]
            ring
        _ = _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul hp0.le, mul_one_div]
    -- Step 2: Hölder.
    have h2 : ∫⁻ x, g x * Fν x ^ (p - 1) ∂μ ≤ (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) *
        (∫⁻ x, Fν x ^ p ∂μ) ^ (1 / (p / (p - 1))) := by
      have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hg
        (hFν.pow_const (p - 1)).aemeasurable
      simp only [Pi.mul_apply, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj] at this
      exact this
    -- Step 3: finiteness.
    set I := ∫⁻ x, Fν x ^ p ∂μ
    have hItop : I ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ h1
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top hg1 (ENNReal.rpow_ne_top_of_nonneg hp1.le
          (ENNReal.natCast_ne_top ν))) ?_)
      rw [← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1.le
        (ENNReal.natCast_ne_top ν))]
      exact lintegral_mono fun x => mul_le_mul' le_rfl
        (ENNReal.rpow_le_rpow (min_le_right _ _) hp1.le)
    -- Step 4: absorb.
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0]; exact zero_le
    have hsplit : I ^ (1 / p) * I ^ (1 / (p / (p - 1))) = I := by
      rw [← ENNReal.rpow_add _ _ hI0 hItop, hpq.one_div_add_one_div, one_div_one,
        ENNReal.rpow_one]
    have hkey : I ^ (1 / p) * I ^ (1 / (p / (p - 1))) ≤ K * I ^ (1 / (p / (p - 1))) := by
      rw [hsplit, hK, mul_assoc]
      exact h1.trans (mul_le_mul' le_rfl h2)
    have hpos : I ^ (1 / (p / (p - 1))) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hI0, hItop]
    have hfin : I ^ (1 / (p / (p - 1))) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hpq.symm.one_div_nonneg hItop
    exact (rpow_one_div_le_iff' hp0).1 ((ENNReal.mul_le_mul_iff_left hpos hfin).1 hkey)
  -- Step 5: let `ν → ∞`.
  have hsup : ∀ x, F x ^ p = ⨆ ν : ℕ, min (F x) ν ^ p := fun x => by
    rw [← iSup_rpow_eq _ hp0]
    congr 1
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [rpow_one_div_le_iff' hp0]
  calc ∫⁻ x, F x ^ p ∂μ = ∫⁻ x, ⨆ ν : ℕ, min (F x) ν ^ p ∂μ := lintegral_congr hsup
    _ = ⨆ ν : ℕ, ∫⁻ x, min (F x) ν ^ p ∂μ := by
        refine lintegral_iSup (fun ν => (hF.min measurable_const).pow_const p) fun m n hmn x => ?_
        exact ENNReal.rpow_le_rpow (min_le_min le_rfl (by exact_mod_cast hmn)) hp0.le
    _ ≤ K ^ p := iSup_le htrunc

theorem one_lt_toReal {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) : 1 < p.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp

theorem lMaximal_mono {C : ℤ → Set (Set Ω)} {g₁ g₂ : Ω → ℝ≥0∞} (hle : g₁ ≤ g₂) :
    lMaximal μ C g₁ ≤ lMaximal μ C g₂ := fun x =>
  iSup_mono fun n => by
    simp only [cellLAvg, setLAverage_eq]
    exact ENNReal.div_le_div_right (lintegral_mono fun y => hle y) _

namespace IsFiltrationOfPartitionsR

variable {L : Set (Ω → ℝ)} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
  (h : IsFiltrationOfPartitionsR μ L C N₀)
include h

theorem measurable_lMaximal (g : Ω → ℝ≥0∞) : Measurable (lMaximal μ C g) :=
  Measurable.iSup fun n => h.measurable_cellLAvg g n

/-- `‖𝓜g‖_p ≤ q‖g‖_p` for `g ≥ 0`, `g ∈ 𝓛₁` (Krylov, Corollary 3.2.3, `ℝ≥0∞`-valued form). -/
theorem lintegral_lMaximal_rpow_le [SFinite μ] {g : Ω → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hg1 : ∫⁻ x, g x ∂μ ≠ ∞) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, lMaximal μ C g x ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) :=
  lintegral_rpow_le_of_mul_measure_lt_le (h.measurable_lMaximal g) hg hg1 hp fun _t ht =>
    h.mul_measure_lt_lMaximal_le (h.tendsto_cellLAvg_of_lintegral_ne_top hg1)
      (ENNReal.ofReal_pos.2 ht).ne'

/-- **Krylov, Corollary 3.2.3 (p. 78).** "Let `p ∈ (1,∞)`, `g ∈ 𝓛₁(Ω)`, `g ≥ 0`. Then
`‖𝓜g‖_{𝓛_p(Ω)} ≤ q‖g‖_{𝓛_p(Ω)}`, where `q = p/(p − 1)`."

The sign condition is not needed (`𝓜g = 𝓜|g|`); `μ` is σ-finite (standing assumption of
Chapter 3). -/
theorem cor_3_2_3 [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {g : Ω → ℝ}
    (hg : Integrable g μ) :
    eLpNorm (dyadicMaximalR μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_of_measurable (h.measurable_dyadicMaximal g).aemeasurable hp0 hp',
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg.aestronglyMeasurable]
  exact h.lintegral_lMaximal_rpow_le hg.aestronglyMeasurable.eNorm hg.2.ne (one_lt_toReal hp hp')

/-- **Krylov, Theorem 3.2.4 (p. 79).** "For any `p ∈ (1,∞)` and `g ∈ 𝓛_p(Ω)`,
`‖𝓜g‖_{𝓛_p(Ω)} ≤ q‖g‖_{𝓛_p(Ω)}`", `q = p/(p − 1)`; `μ` is σ-finite (standing assumption). -/
theorem thm_3_2_4 [SigmaFinite μ] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {g : Ω → ℝ}
    (hg : MemLp g p μ) :
    eLpNorm (dyadicMaximalR μ C g) p μ ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm g p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr := one_lt_toReal hp hp'
  have hp0r : 0 < p.toReal := by linarith
  set A := spanningSets μ
  set gm : ℕ → Ω → ℝ≥0∞ := fun m => (A m).indicator fun y => ‖g y‖ₑ with hgm
  have hgm_meas : ∀ m, AEMeasurable (gm m) μ := fun m =>
    hg.aestronglyMeasurable.eNorm.indicator (measurableSet_spanningSets μ m)
  have hgm_int : ∀ m, ∫⁻ x, gm m x ∂μ ≠ ∞ := fun m => by
    rw [hgm, lintegral_indicator (measurableSet_spanningSets μ m)]
    have := isFiniteMeasure_restrict.2 (measure_spanningSets_lt_top μ m).ne
    exact ((hg.restrict (A m)).integrable hp.le).2.ne
  have hgm_mono : Monotone gm := fun m n hmn x =>
    indicator_le_indicator_of_subset (monotone_spanningSets μ hmn) (fun _ => zero_le) x
  have hgm_le : ∀ m x, gm m x ≤ ‖g x‖ₑ := fun m x => indicator_le_self _ _ x
  have hgm_sup : ∀ x, ⨆ m, gm m x = ‖g x‖ₑ := fun x => by
    refine le_antisymm (iSup_le fun m => hgm_le m x) ?_
    refine le_iSup_of_le (spanningSetsIndex μ x) ?_
    exact (indicator_of_mem (mem_spanningSetsIndex μ x) (fun y => ‖g y‖ₑ)).ge
  have hM : ∀ x, dyadicMaximalR μ C g x = ⨆ m, lMaximal μ C (gm m) x := fun x => by
    simp only [dyadicMaximal_eq_lMaximal, lMaximal]
    rw [iSup_comm]
    refine iSup_congr fun n => ?_
    simp only [cellLAvg, setLAverage_eq]
    rw [← ENNReal.iSup_div, ← lintegral_iSup' (fun m => (hgm_meas m).restrict)
      (ae_of_all _ fun x m n hmn => hgm_mono hmn x)]
    simp_rw [hgm_sup]
  have hbound : ∀ m, ∫⁻ x, lMaximal μ C (gm m) x ^ p.toReal ∂μ ≤
      (ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
        (∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ^ p.toReal := fun m => by
    rw [← rpow_one_div_le_iff' hp0r]
    refine (h.lintegral_lMaximal_rpow_le (hgm_meas m) (hgm_int m) hpr).trans ?_
    gcongr with x
    exact hgm_le m x
  rw [eLpNorm_eq_lintegral_rpow_of_measurable (h.measurable_dyadicMaximal g).aemeasurable hp0 hp',
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg.aestronglyMeasurable,
    rpow_one_div_le_iff' hp0r]
  calc ∫⁻ x, dyadicMaximalR μ C g x ^ p.toReal ∂μ
      = ∫⁻ x, ⨆ m, lMaximal μ C (gm m) x ^ p.toReal ∂μ :=
        lintegral_congr fun x => by rw [hM x, iSup_rpow_eq _ hp0r]
    _ = ⨆ m, ∫⁻ x, lMaximal μ C (gm m) x ^ p.toReal ∂μ :=
        lintegral_iSup (fun m => (h.measurable_lMaximal _).pow_const _) fun m n hmn x =>
          ENNReal.rpow_le_rpow (lMaximal_mono (hgm_mono hmn) x) hp0r.le
    _ ≤ _ := iSup_le hbound

end IsFiltrationOfPartitionsR

end ReactionDiffusionLib.Krylov

end
