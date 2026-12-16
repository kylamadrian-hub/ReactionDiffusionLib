/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.WitnessHolder
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hölder continuous representative of `W^{1,2}_p(ℝ^{d+1})`, `p > d + 2` (values)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Definition 2.2.1 and Exercise 10.1.14 (first half). If `u ∈ W^{1,2}_p(ℝ^{d+1})`
(`IsW12pSobolev (ofReal p) univ u ut ux uxx`) with `p > d + 2` and `α = 1 − (d+2)/p`, then `u` has
a continuous modification `U` with
`|U z − U w| ≤ 2 N_α (R ‖∂_t u‖_p + 2 |B_1| Σ_i ‖D_i u‖_p) r^α`
for `z, w` in any box `B(c, r)` with `r ≤ R`.

Proof: the estimate holds for the `C^{1,2}` approximants (`WitnessHolder.lean`); together with
the sup bound `|v z| ≤ 2 N_α (‖∂_t v‖_p + 2 |B_1| Σ_i ‖D_i v‖_p) + ‖v‖_p` it makes the defining
sequence uniformly Cauchy; the uniform limit is continuous, equals `u` a.e. (a subsequence
converges a.e.), and inherits the estimate.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

section Norms

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {E : Type*} [NormedAddCommGroup E]

theorem abs_toReal_eLpNorm_sub_le {q : ℝ≥0∞} (hq : 1 ≤ q) {f g : X → E} (hf : MemLp f q μ)
    (hg : MemLp g q μ) :
    |(eLpNorm f q μ).toReal - (eLpNorm g q μ).toReal| ≤ (eLpNorm (f - g) q μ).toReal := by
  have h1 : eLpNorm f q μ ≤ eLpNorm (f - g) q μ + eLpNorm g q μ := by
    calc eLpNorm f q μ = eLpNorm ((f - g) + g) q μ := by rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le hq
  have h2 : eLpNorm g q μ ≤ eLpNorm (f - g) q μ + eLpNorm f q μ := by
    calc eLpNorm g q μ = eLpNorm (f - (f - g)) q μ := by rw [sub_sub_cancel]
      _ ≤ eLpNorm f q μ + eLpNorm (f - g) q μ :=
        eLpNorm_sub_le hq
      _ = _ := add_comm _ _
  have hfg := (hf.sub hg).eLpNorm_ne_top
  rw [abs_sub_le_iff]
  constructor
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfg, hg.eLpNorm_ne_top⟩) h1
    rw [ENNReal.toReal_add hfg hg.eLpNorm_ne_top] at this
    linarith
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfg, hf.eLpNorm_ne_top⟩) h2
    rw [ENNReal.toReal_add hfg hf.eLpNorm_ne_top] at this
    linarith

theorem toReal_eLpNorm_sub_le_add {q : ℝ≥0∞} (hq : 1 ≤ q) {f g h : X → E}
    (hf : MemLp f q μ) (hg : MemLp g q μ) (hh : MemLp h q μ) :
    (eLpNorm (f - g) q μ).toReal ≤
      (eLpNorm (f - h) q μ).toReal + (eLpNorm (g - h) q μ).toReal := by
  have hle : eLpNorm (f - g) q μ ≤ eLpNorm (f - h) q μ + eLpNorm (g - h) q μ := by
    calc eLpNorm (f - g) q μ = eLpNorm ((f - h) - (g - h)) q μ := by congr 1; abel
      _ ≤ _ := eLpNorm_sub_le hq
  have h1 := (hf.sub hh).eLpNorm_ne_top
  have h2 := (hg.sub hh).eLpNorm_ne_top
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) hle

theorem tendsto_toReal_eLpNorm_sub {q : ℝ≥0∞} {f : ℕ → X → E} {g : X → E}
    (h : Tendsto (fun n => eLpNorm (f n - g) q μ) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (f n - g) q μ).toReal) atTop (𝓝 0) := by
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  exact h2

theorem tendsto_toReal_eLpNorm {q : ℝ≥0∞} (hq : 1 ≤ q) {f : ℕ → X → E} {g : X → E}
    (hf : ∀ n, MemLp (f n) q μ) (hg : MemLp g q μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) q μ) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (f n) q μ).toReal) atTop (𝓝 (eLpNorm g q μ).toReal) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => abs_toReal_eLpNorm_sub_le hq (hf n) hg) (tendsto_toReal_eLpNorm_sub h)

end Norms

/-- **Sup bound for `C^{1,2}(ℝ̄^{d+1})`**: `|v z| ≤ 2 N_α (‖∂_t v‖_p + 2 |B_1| Σ_i ‖D_i v‖_p)
+ ‖v‖_p`. -/
theorem IsC12BarWitness.norm_le_of_memLp {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness univ v vt vx vxx) {p : ℝ} (hp : (d : ℝ) + 2 < p)
    (hv0 : MemLp v (ENNReal.ofReal p) volume) (hvt : MemLp vt (ENNReal.ofReal p) volume)
    (hvx : ∀ i, MemLp (vx i) (ENNReal.ofReal p) volume) (z : ℝ × (Fin d → ℝ)) :
    ‖v z‖ ≤ 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
      ((eLpNorm vt (ENNReal.ofReal p) volume).toReal + 2 * unitBallVol d *
        ∑ i, (eLpNorm (vx i) (ENNReal.ofReal p) volume).toReal) +
      (eLpNorm v (ENNReal.ofReal p) volume).toReal := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set C := 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
      ((eLpNorm vt (ENNReal.ofReal p) volume).toReal + 2 * unitBallVol d *
        ∑ i, (eLpNorm (vx i) (ENNReal.ofReal p) volume).toReal)
  have hz : z ∈ pbox z 1 := by
    rw [mem_pbox]
    exact ⟨⟨le_rfl, by norm_num⟩, fun i => ⟨le_rfl, by norm_num⟩⟩
  have hB : ∀ w ∈ pbox z 1, ‖v z - v w‖ ≤ C := fun w hw => by
    have h := IsC12BarWitness.norm_sub_le_of_memLp hv hp hvt hvx (R := 1) zero_lt_one le_rfl
      hz hw
    simpa [C, Real.one_rpow] using h
  have hvol : volume.real (pbox z 1) = 1 := by rw [measureReal_pbox z zero_le_one]; simp
  have hcv : Continuous v := continuousOn_univ.1 hv.2.2.2.1.2.1
  have htop := volume_pbox_ne_top z zero_le_one
  have hint : IntegrableOn (fun w => ‖v w‖) (pbox z 1) volume :=
    hcv.norm.continuousOn.integrableOn_compact (isCompact_pbox _ _)
  have hL := setIntegral_norm_le_measureReal_rpow_mul_eLpNorm htop hp1
    (hv0.mono_measure Measure.restrict_le_self)
  rw [hvol, Real.one_rpow, one_mul] at hL
  have hL' : (eLpNorm v (ENNReal.ofReal p) (volume.restrict (pbox z 1))).toReal ≤
      (eLpNorm v (ENNReal.ofReal p) volume).toReal :=
    ENNReal.toReal_mono hv0.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  calc ‖v z‖ = ∫ _ in pbox z 1, ‖v z‖ := by rw [setIntegral_const, hvol, one_smul]
    _ ≤ ∫ w in pbox z 1, (C + ‖v w‖) :=
        setIntegral_mono_on (integrableOn_const htop) ((integrableOn_const htop).add hint)
          (measurableSet_pbox _ _) fun w hw => by
            linarith [hB w hw, norm_sub_norm_le (v z) (v w)]
    _ = C + ∫ w in pbox z 1, ‖v w‖ := by
        rw [integral_add (integrableOn_const htop) hint, setIntegral_const, hvol, one_smul]
    _ ≤ _ := by linarith

/-- **Continuous Hölder representative of `u ∈ W^{1,2}_p(ℝ^{d+1})`, `p > d + 2`** (Krylov,
Definition 2.2.1, Exercise 10.1.14, values). There is a continuous `U = u` a.e. with
`|U z − U w| ≤ 2 N_α (R ‖∂_t u‖_p + 2 |B_1| Σ_i ‖D_i u‖_p) r^α` for `z, w ∈ B(c, r)`, `r ≤ R`,
`α = 1 − (d+2)/p`. -/
theorem IsW12pSobolev.exists_continuous_holder {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {p : ℝ} (hp : (d : ℝ) + 2 < p)
    (hu : IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx) :
    ∃ U : ℝ × (Fin d → ℝ) → ℂ, Continuous U ∧ U =ᵐ[volume] u ∧
      ∀ (R : ℝ) (c z w : ℝ × (Fin d → ℝ)) (r : ℝ), 0 < r → r ≤ R → z ∈ pbox c r →
        w ∈ pbox c r →
        ‖U z - U w‖ ≤ 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
          (R * (eLpNorm ut (ENNReal.ofReal p) volume).toReal + 2 * unitBallVol d *
            ∑ i, (eLpNorm (ux i) (ENNReal.ofReal p) volume).toReal) *
          r ^ (1 - (d + 2 : ℝ) / p) := by
  obtain ⟨hu0, hut, hux, -, v, vt, vx, vxx, hw, hmem, hcv, hcvt, hcvx, -⟩ := hu
  simp only [Measure.restrict_univ] at hu0 hut hux hmem hcv hcvt hcvx
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set q := ENNReal.ofReal p with hq
  set Nα := campanatoConst d (1 - (d + 2 : ℝ) / p) with hNαdef
  have hNα : 0 ≤ Nα :=
    campanatoConst_nonneg d (by rw [sub_pos, div_lt_one (by linarith)]; exact hp)
  have hB1 := unitBallVol_nonneg d
  set a : ℕ → ℝ := fun n => 2 * Nα * ((eLpNorm (vt n - ut) q volume).toReal +
    2 * unitBallVol d * ∑ i, (eLpNorm (vx n i - ux i) q volume).toReal) +
    (eLpNorm (v n - u) q volume).toReal with hadef
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := tendsto_toReal_eLpNorm_sub hcvt
    have h2 : ∀ i, Tendsto (fun n => (eLpNorm (vx n i - ux i) q volume).toReal) atTop (𝓝 0) :=
      fun i => tendsto_toReal_eLpNorm_sub (hcvx i)
    have h3 := tendsto_toReal_eLpNorm_sub hcv
    have h4 := ((h1.add ((tendsto_finsetSum Finset.univ fun i _ => h2 i).const_mul
      (2 * unitBallVol d))).const_mul (2 * Nα)).add h3
    simpa using h4
  have e1 : ∀ f g : ℝ × (Fin d → ℝ) → ℂ, f + (-1 : ℂ) • g = f - g := fun f g => by
    rw [neg_one_smul, sub_eq_add_neg]
  have e2 : ∀ f g : Fin d → ℝ × (Fin d → ℝ) → ℂ, f + (-1 : ℂ) • g = f - g := fun f g => by
    rw [neg_one_smul, sub_eq_add_neg]
  have hdiff : ∀ n m z, ‖v n z - v m z‖ ≤ a n + a m := by
    intro n m z
    have hb := IsC12BarWitness.norm_le_of_memLp ((hw n).add ((hw m).const_smul (-1))) hp
      ((hmem n).1.add ((hmem m).1.const_smul (-1)))
      ((hmem n).2.1.add ((hmem m).2.1.const_smul (-1)))
      (fun i => by
        rw [Pi.add_apply, Pi.smul_apply]
        exact ((hmem n).2.2.1 i).add (((hmem m).2.2.1 i).const_smul (-1))) z
    simp only [e1, e2, Pi.sub_apply] at hb
    refine hb.trans ?_
    calc 2 * Nα * ((eLpNorm (vt n - vt m) q volume).toReal + 2 * unitBallVol d *
          ∑ i, (eLpNorm (vx n i - vx m i) q volume).toReal) +
          (eLpNorm (v n - v m) q volume).toReal
        ≤ 2 * Nα * (((eLpNorm (vt n - ut) q volume).toReal +
            (eLpNorm (vt m - ut) q volume).toReal) + 2 * unitBallVol d *
          ∑ i, ((eLpNorm (vx n i - ux i) q volume).toReal +
            (eLpNorm (vx m i - ux i) q volume).toReal)) +
          ((eLpNorm (v n - u) q volume).toReal + (eLpNorm (v m - u) q volume).toReal) := by
          gcongr with i
          · exact toReal_eLpNorm_sub_le_add hp1 (hmem n).2.1 (hmem m).2.1 hut
          · exact toReal_eLpNorm_sub_le_add hp1 ((hmem n).2.2.1 i) ((hmem m).2.2.1 i) (hux i)
          · exact toReal_eLpNorm_sub_le_add hp1 (hmem n).1 (hmem m).1 hu0
      _ = a n + a m := by
          simp only [hadef, Finset.sum_add_distrib]
          ring
  have hUC : UniformCauchySeqOn v atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn z _ => ?_⟩
    rw [dist_eq_norm]
    have h1 := hN m hm
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1 h2
    linarith [hdiff m n z, le_abs_self (a m), le_abs_self (a n)]
  have hlim : ∀ z, ∃ y, Tendsto (fun n => v n z) atTop (𝓝 y) := fun z =>
    cauchySeq_tendsto_of_complete (hUC.cauchySeq (mem_univ z))
  choose U hU using hlim
  have hTU : TendstoUniformlyOn v U atTop univ :=
    hUC.tendstoUniformlyOn_of_tendsto fun z _ => hU z
  have hUc : Continuous U := continuousOn_univ.1
    (hTU.continuousOn (Eventually.of_forall fun n => (hw n).2.2.2.1.2.1).frequently)
  have hTM := tendstoInMeasure_of_tendsto_eLpNorm (ne_of_gt (zero_lt_one.trans_le hp1)) hcv
  obtain ⟨ns, hns, hae⟩ := hTM.exists_seq_tendsto_ae
  have hUu : U =ᵐ[volume] u :=
    hae.mono fun z hz => tendsto_nhds_unique ((hU z).comp hns.tendsto_atTop) hz
  refine ⟨U, hUc, hUu, fun R c z w r hr hrR hz hw' => ?_⟩
  have hest := fun n => IsC12BarWitness.norm_sub_le_of_memLp (hw n) hp (hmem n).2.1
    (fun i => (hmem n).2.2.1 i) hr hrR hz hw'
  refine le_of_tendsto_of_tendsto' (((hU z).sub (hU w)).norm) ?_ hest
  have ht1 := tendsto_toReal_eLpNorm hp1 (fun n => (hmem n).2.1) hut hcvt
  have ht2 := fun i => tendsto_toReal_eLpNorm hp1 (fun n => (hmem n).2.2.1 i) (hux i) (hcvx i)
  exact (((ht1.const_mul R).add ((tendsto_finsetSum Finset.univ fun i _ => ht2 i).const_mul
    (2 * unitBallVol d))).const_mul (2 * Nα)).mul_const _

end ReactionDiffusionLib.ParabolicSobolev

end
