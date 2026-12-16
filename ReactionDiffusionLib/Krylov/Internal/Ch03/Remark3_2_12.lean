/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicSharpP
public import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeFiltration
public import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexFeffermanStein

/-!
# Krylov, Remark 3.2.12, inequality (4) (p. 82)

"Observe that for `1 < p < q < ∞` and `f ∈ 𝓛_q(Ω)` `‖f^#_p‖_{𝓛_q(Ω)} ≤ N(p, q)‖f^#‖_{𝓛_q(Ω)}`
(4) since `f^#_p ≤ 2(𝓜(|f|^p))^{1/p}` and [...]."

* `dyadicSharpP_le`: the pointwise bound `f^#_p ≤ 2(𝓜(|f|^p))^{1/p}` (Minkowski's inequality on
  a cell and `|f|_n| ≤ (⨍|f|^p)^{1/p}`);
* `remark_3_2_12`: Theorem 3.2.4 at the exponent `q/p` for `|f|^p`, then Theorem 3.2.10 at `q`.
  The constant depends on `p`, `q` and `N₀` only.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : Set (Ω → ℝ)}
  {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}

/-- The constant of Remark 3.2.12: `N = 2 (r/(r − 1))^{1/p} (2q/(q − 1))^q N₀^{q−1}`,
`r = q/p`. -/
noncomputable def remarkConst (p q : ℝ≥0∞) (N₀ : ℝ≥0) : ℝ≥0∞ :=
  2 * ENNReal.ofReal ((q / p).toReal / ((q / p).toReal - 1)) ^ (1 / p.toReal) *
    ENNReal.ofReal ((2 * (q.toReal / (q.toReal - 1))) ^ q.toReal *
      (N₀ : ℝ) ^ (q.toReal - 1))

theorem remarkConst_ne_top (p q : ℝ≥0∞) (N₀ : ℝ≥0) : remarkConst p q N₀ ≠ ⊤ := by
  unfold remarkConst
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_) ENNReal.ofReal_ne_top
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

namespace IsFiltrationOfPartitionsR

variable (h : IsFiltrationOfPartitionsR μ L C N₀)
include h

theorem measurable_dyadicSharpP (p : ℝ≥0∞) (f : Ω → ℂ) : Measurable (dyadicSharpP μ C p f) := by
  refine Measurable.iSup fun n => h.measurable_of_partCell n fun x y hy => ?_
  simp only [h.partCell_eq_of_mem_partCell hy]

/-- `|f|_n| ≤ (⨍_{C_n(x)} |f|^p)^{1/p}` on the cell, in the integrated form
`‖f|_n‖_{𝓛_p(C_n(x))} ≤ ‖f‖_{𝓛_p(C_n(x))}`. -/
theorem eLpNorm_condAvg_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : Ω → ℂ}
    (hfm : AEStronglyMeasurable f μ) (n : ℤ) (x : Ω) :
    eLpNorm (condAvg μ C f n) p (μ.restrict (partCell C n x)) ≤
      eLpNorm f p (μ.restrict (partCell C n x)) := by
  set A := partCell C n x
  have hAm : MeasurableSet A := h.measurableSet_partCell n x
  have hAt : μ A ≠ ⊤ := h.measure_partCell_ne_top n x
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  rcases eq_or_ne (μ A) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0]
    simp
  have hconst : condAvg μ C f n =ᵐ[μ.restrict A] fun _ => condAvg μ C f n x := by
    filter_upwards [ae_restrict_mem hAm] with y hy
    simp only [condAvg, h.partCell_eq_of_mem_partCell hy]
  have hμA : μ.restrict A ≠ 0 := by
    rwa [Ne, Measure.restrict_eq_zero]
  rw [eLpNorm_congr_ae hconst, eLpNorm_const _ hp0 hμA, Measure.restrict_apply_univ]
  have hc : ‖condAvg μ C f n x‖ₑ ≤ (μ A)⁻¹ * eLpNorm f 1 (μ.restrict A) := by
    refine (eNorm_condAvgV_le f n x).trans (le_of_eq ?_)
    rw [cellLAvg, setLAverage_eq, eLpNorm_one_eq_lintegral_eNorm hfm.restrict,
      ENNReal.div_eq_inv_mul]
  have h1p := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hfm.restrict (μ := μ.restrict A)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one] at h1p
  calc ‖condAvg μ C f n x‖ₑ * μ A ^ (1 / p.toReal)
      ≤ (μ A)⁻¹ * (eLpNorm f p (μ.restrict A) * μ A ^ (1 / 1 - 1 / p.toReal)) *
          μ A ^ (1 / p.toReal) := by
        gcongr
        exact hc.trans (by gcongr)
    _ = eLpNorm f p (μ.restrict A) *
          ((μ A)⁻¹ * (μ A ^ (1 / 1 - 1 / p.toReal) * μ A ^ (1 / p.toReal))) := by ring
    _ = eLpNorm f p (μ.restrict A) := by
        rw [← ENNReal.rpow_add _ _ h0 hAt, div_one, sub_add_cancel, ENNReal.rpow_one,
          ENNReal.inv_mul_cancel h0 hAt, mul_one]

/-- **Krylov, Remark 3.2.12 (p. 82)**: `f^#_p ≤ 2(𝓜(|f|^p))^{1/p}`. -/
theorem dyadicSharpP_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : Ω → ℂ}
    (hfm : AEStronglyMeasurable f μ) (x : Ω) :
    dyadicSharpP μ C p f x ≤
      2 * dyadicMaximalR μ C (fun y => ‖f y‖ ^ p.toReal) x ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  refine iSup_le fun n => ?_
  set A := partCell C n x
  have hAt : μ A ≠ ⊤ := h.measure_partCell_ne_top n x
  rcases eq_or_ne (μ A) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0]
    simp
  -- Minkowski on the cell
  have hmin : eLpNorm (fun y => f y - condAvg μ C f n y) p (μ.restrict A) ≤
      2 * eLpNorm f p (μ.restrict A) := by
    calc eLpNorm (fun y => f y - condAvg μ C f n y) p (μ.restrict A)
        ≤ eLpNorm f p (μ.restrict A) + eLpNorm (condAvg μ C f n) p (μ.restrict A) :=
          eLpNorm_sub_le (f := f) (g := condAvg μ C f n) hp
      _ ≤ eLpNorm f p (μ.restrict A) + eLpNorm f p (μ.restrict A) := by
          gcongr
          exact h.eLpNorm_condAvg_le hp hp' hfm n x
      _ = 2 * eLpNorm f p (μ.restrict A) := by ring
  -- the normalized `𝓛_p` norm on the cell is the `p`-th root of the average of `|f|^p`
  have havg : eLpNorm f p (μ.restrict A) / μ A ^ (1 / p.toReal) =
      (⨍⁻ y in A, ‖(‖f y‖ ^ p.toReal : ℝ)‖ₑ ∂μ) ^ (1 / p.toReal) := by
    have hpt : ∀ y, ‖(‖f y‖ ^ p.toReal : ℝ)‖ₑ = ‖f y‖ₑ ^ p.toReal := fun y => by
      rw [Real.eNorm_of_nonneg (by positivity), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP.le]
    simp_rw [hpt]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hfm.restrict, setLAverage_eq,
      ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
  have hle : (⨍⁻ y in A, ‖(‖f y‖ ^ p.toReal : ℝ)‖ₑ ∂μ) ≤
      dyadicMaximalR μ C (fun y => ‖f y‖ ^ p.toReal) x :=
    le_iSup (fun m => ⨍⁻ y in partCell C m x, ‖(‖f y‖ ^ p.toReal : ℝ)‖ₑ ∂μ) n
  calc eLpNorm (fun y => f y - condAvg μ C f n y) p (μ.restrict A) / μ A ^ (1 / p.toReal)
      ≤ 2 * eLpNorm f p (μ.restrict A) / μ A ^ (1 / p.toReal) := by gcongr
    _ = 2 * (eLpNorm f p (μ.restrict A) / μ A ^ (1 / p.toReal)) := by
        rw [mul_div_assoc]
    _ ≤ 2 * dyadicMaximalR μ C (fun y => ‖f y‖ ^ p.toReal) x ^ (1 / p.toReal) := by
        rw [havg]
        gcongr

/-- **Krylov, Remark 3.2.12, (4) (p. 82).** For `1 < p < q < ∞` and `f ∈ 𝓛_q(Ω)`,
`‖f^#_p‖_{𝓛_q(Ω)} ≤ N(p, q, N₀)‖f^#‖_{𝓛_q(Ω)}`. -/
theorem remark_3_2_12 [SigmaFinite μ] {p q : ℝ≥0∞} (hp : 1 < p) (hpq : p < q) (hq : q < ⊤)
    {f : Ω → ℂ} (hf : MemLp f q μ) :
    eLpNorm (dyadicSharpP μ C p f) q μ ≤ remarkConst p q N₀ * eLpNorm (dyadicSharp μ C f) q μ := by
  have hp' : p ≠ ⊤ := (hpq.trans hq).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hq0 : q ≠ 0 := (zero_lt_one.trans (hp.trans hpq)).ne'
  have hqpos : 0 < q := pos_iff_ne_zero.2 hq0
  set g : Ω → ℝ := fun y => ‖f y‖ ^ p.toReal with hg
  set r : ℝ≥0∞ := q / p with hr
  have hr1 : 1 < r := by
    rw [hr, ENNReal.lt_div_iff_mul_lt (Or.inl hp0) (Or.inl hp'), one_mul]
    exact hpq
  have hrt : r ≠ ⊤ := ENNReal.div_ne_top hq.ne hp0
  have hgr : MemLp g r μ := hf.norm_rpow_div p
  have hqr : r * ENNReal.ofReal p.toReal = q := by
    rw [ENNReal.ofReal_toReal hp', hr, ENNReal.div_mul_cancel hp0 hp']
  have hqp : q * ENNReal.ofReal (1 / p.toReal) = r := by
    rw [hr, one_div, ENNReal.ofReal_inv_of_pos hP, ENNReal.ofReal_toReal hp', div_eq_mul_inv]
  set M := dyadicMaximalR μ C g
  have hM : Measurable M := h.measurable_dyadicMaximal g
  -- step 1: the pointwise bound
  have step1 : eLpNorm (dyadicSharpP μ C p f) q μ ≤
      2 * eLpNorm (fun x => ‖M x‖ₑ ^ (1 / p.toReal)) q μ := by
    rw [← eLpNorm_const_mul_ennreal_of_pos hqpos]
    refine eLpNorm_mono_eNorm (h.measurable_dyadicSharpP p f).aestronglyMeasurable fun x => ?_
    simp only [eNorm_eq_self]
    exact h.dyadicSharpP_le hp.le hp' hf.aestronglyMeasurable x
  -- step 2: Theorem 3.2.4 at the exponent `r = q/p` for `|f|^p`
  have step2 : eLpNorm (fun x => ‖M x‖ₑ ^ (1 / p.toReal)) q μ ≤
      ENNReal.ofReal (r.toReal / (r.toReal - 1)) ^ (1 / p.toReal) * eLpNorm f q μ := by
    rw [eLpNorm_eNorm_rpow M hM.aestronglyMeasurable (by positivity), hqp]
    have h324 := h.thm_3_2_4 hr1 hrt hgr
    rw [hg, eLpNorm_norm_rpow f hf.aestronglyMeasurable hP, hqr] at h324
    calc eLpNorm M r μ ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal (r.toReal / (r.toReal - 1)) * eLpNorm f q μ ^ p.toReal) ^
            (1 / p.toReal) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hP.ne']
  -- step 3: Theorem 3.2.10 at `q`
  have step3 := h.thm_3_2_10_complex (hp.trans hpq) hq.ne hf
  calc eLpNorm (dyadicSharpP μ C p f) q μ
      ≤ 2 * (ENNReal.ofReal (r.toReal / (r.toReal - 1)) ^ (1 / p.toReal) * eLpNorm f q μ) :=
        step1.trans (by gcongr)
    _ ≤ 2 * (ENNReal.ofReal (r.toReal / (r.toReal - 1)) ^ (1 / p.toReal) *
          (ENNReal.ofReal ((2 * (q.toReal / (q.toReal - 1))) ^ q.toReal *
            (N₀ : ℝ) ^ (q.toReal - 1)) * eLpNorm (dyadicSharpV μ C f) q μ)) := by
        gcongr
    _ = remarkConst p q N₀ * eLpNorm (dyadicSharp μ C f) q μ := by
        rw [remarkConst, ← hr, dyadicSharp_eq_dyadicSharpV]
        ring

end IsFiltrationOfPartitionsR

/-- **Krylov, Remark 3.2.12, (4) (p. 82)**, in the form of the statement `krylov_remark_3_2_12`. -/
theorem krylov_remark_3_2_12_internal {p q : ℝ≥0∞} (hp : 1 < p) (hpq : p < q) (hq : q < ⊤)
    (N₀ : ℝ≥0) :
    ∃ N : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (L : Set (Ω → ℂ)) (C : ℤ → Set (Set Ω)), IsFiltrationOfPartitions μ L C N₀ →
      ∀ f : Ω → ℂ, MemLp f q μ →
        eLpNorm (dyadicSharpP μ C p f) q μ ≤ (N : ℝ≥0∞) * eLpNorm (dyadicSharp μ C f) q μ := by
  refine ⟨(remarkConst p q N₀).toNNReal, fun μ _ L C hC f hf => ?_⟩
  rw [ENNReal.coe_toNNReal (remarkConst_ne_top p q N₀)]
  exact hC.toR.remark_3_2_12 hp hpq hq hf

end ReactionDiffusionLib.Krylov

end
