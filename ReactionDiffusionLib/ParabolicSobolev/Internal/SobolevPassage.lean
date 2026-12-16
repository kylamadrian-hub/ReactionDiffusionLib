/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.SobolevValue
public import ReactionDiffusionLib.ParabolicSobolev.Internal.GradHolder
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Passage from `C^{1,2}` approximants to `W^{1,2}_p(ℝ^{d+1})`: tools

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Definition 2.2.1 (defining sequences) and Exercise 10.1.14.

* `exists_continuous_tendstoUniformly_ae_eq`: a sequence of continuous functions with
  `|F n − F m| ≤ a n + a m`, `a n → 0`, converging in `L_q` to `f`, converges uniformly to a
  continuous `U = f` a.e.
* `IsC12BarWitness.norm_sub_le_grad_of_memLp`, `IsC12BarWitness.norm_grad_le_of_memLp`: the
  Hölder estimate (`GradHolder.lean`) and a sup bound for `D_j v`, `v ∈ C^{1,2}(ℝ̄^{d+1})`.
* `defSeq_value_cauchy`, `defSeq_grad_cauchy`: the defining sequence of `u ∈ W^{1,2}_p` and its
  spatial derivatives satisfy the Cauchy bound above.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- Uniform Cauchy sequences of continuous functions converging in `L_q`. -/
theorem exists_continuous_tendstoUniformly_ae_eq {F : ℕ → ℝ × (Fin d → ℝ) → ℂ} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hdiff : ∀ n m z, ‖F n z - F m z‖ ≤ a n + a m)
    (hc : ∀ n, Continuous (F n)) {f : ℝ × (Fin d → ℝ) → ℂ} {q : ℝ≥0∞} (hq : q ≠ 0)
    (hL : Tendsto (fun n => eLpNorm (F n - f) q volume) atTop (𝓝 0)) :
    ∃ U, Continuous U ∧ TendstoUniformly F U atTop ∧ U =ᵐ[volume] f := by
  have hUC : UniformCauchySeqOn F atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn z _ => ?_⟩
    rw [dist_eq_norm]
    have h1 := hN m hm
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1 h2
    linarith [hdiff m n z, le_abs_self (a m), le_abs_self (a n)]
  have hlim : ∀ z, ∃ y, Tendsto (fun n => F n z) atTop (𝓝 y) := fun z =>
    cauchySeq_tendsto_of_complete (hUC.cauchySeq (mem_univ z))
  choose U hU using hlim
  have hTU : TendstoUniformlyOn F U atTop univ :=
    hUC.tendstoUniformlyOn_of_tendsto fun z _ => hU z
  have hUc : Continuous U := continuousOn_univ.1
    (hTU.continuousOn (Eventually.of_forall fun n => (hc n).continuousOn).frequently)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hq hL).exists_seq_tendsto_ae
  exact ⟨U, hUc, tendstoUniformlyOn_univ.1 hTU,
    hae.mono fun z hz => tendsto_nhds_unique ((hU z).comp hns.tendsto_atTop) hz⟩

/-- The gradient Hölder estimate for `C^{1,2}(ℝ̄^{d+1})`. -/
theorem IsC12BarWitness.norm_sub_le_grad_of_memLp {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness univ v vt vx vxx) (j : Fin d) {p : ℝ} (hp : (d : ℝ) + 2 < p)
    (hvt : MemLp vt (ENNReal.ofReal p) volume)
    (hvxx : ∀ i, MemLp (vxx j i) (ENNReal.ofReal p) volume)
    {c z w : ℝ × (Fin d → ℝ)} {r : ℝ} (hr : 0 < r) (hz : z ∈ pbox c r) (hw : w ∈ pbox c r) :
    ‖vx j z - vx j w‖ ≤ 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
      (2 ^ (d + 1) * ((eLpNorm (vxx j j) (ENNReal.ofReal p) volume).toReal +
        (eLpNorm vt (ENNReal.ofReal p) volume).toReal) + 2 * unitBallVol d *
        ∑ i, (eLpNorm (vxx j i) (ENNReal.ofReal p) volume).toReal) *
      r ^ (1 - (d + 2 : ℝ) / p) := by
  obtain ⟨ht, hx, hxx, -, hbvt, hbvx, hbvxx⟩ := hv
  exact ReactionDiffusionLib.ParabolicSobolev.norm_sub_le_grad_of_memLp (v := v) (g := vx j)
    (gx := fun i => vxx j i)
    (fun z => ht z (mem_univ _)) (fun z => hx j z (mem_univ _))
    (fun i z => hxx j i z (mem_univ _)) (continuousOn_univ.1 hbvt.2.1)
    (continuousOn_univ.1 (hbvx j).2.1) (fun i => continuousOn_univ.1 (hbvxx j i).2.1)
    hp hvt hvxx hr hz hw

/-- Sup bound for `D_j v`, `v ∈ C^{1,2}(ℝ̄^{d+1})`. -/
theorem IsC12BarWitness.norm_grad_le_of_memLp {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness univ v vt vx vxx) (j : Fin d) {p : ℝ} (hp : (d : ℝ) + 2 < p)
    (hvt : MemLp vt (ENNReal.ofReal p) volume) (hvx : MemLp (vx j) (ENNReal.ofReal p) volume)
    (hvxx : ∀ i, MemLp (vxx j i) (ENNReal.ofReal p) volume) (z : ℝ × (Fin d → ℝ)) :
    ‖vx j z‖ ≤ 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
      (2 ^ (d + 1) * ((eLpNorm (vxx j j) (ENNReal.ofReal p) volume).toReal +
        (eLpNorm vt (ENNReal.ofReal p) volume).toReal) + 2 * unitBallVol d *
        ∑ i, (eLpNorm (vxx j i) (ENNReal.ofReal p) volume).toReal) +
      (eLpNorm (vx j) (ENNReal.ofReal p) volume).toReal := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set C := 2 * campanatoConst d (1 - (d + 2 : ℝ) / p) *
      (2 ^ (d + 1) * ((eLpNorm (vxx j j) (ENNReal.ofReal p) volume).toReal +
        (eLpNorm vt (ENNReal.ofReal p) volume).toReal) + 2 * unitBallVol d *
        ∑ i, (eLpNorm (vxx j i) (ENNReal.ofReal p) volume).toReal)
  have hz : z ∈ pbox z 1 := by
    rw [mem_pbox]
    exact ⟨⟨le_rfl, by norm_num⟩, fun i => ⟨le_rfl, by norm_num⟩⟩
  have hB : ∀ w ∈ pbox z 1, ‖vx j z - vx j w‖ ≤ C := fun w hw => by
    have h := IsC12BarWitness.norm_sub_le_grad_of_memLp hv j hp hvt hvxx zero_lt_one hz hw
    simpa [C, Real.one_rpow] using h
  have hvol : volume.real (pbox z 1) = 1 := by rw [measureReal_pbox z zero_le_one]; simp
  have hcv : Continuous (vx j) := continuousOn_univ.1 (hv.2.2.2.2.2.1 j).2.1
  have htop := volume_pbox_ne_top z zero_le_one
  have hint : IntegrableOn (fun w => ‖vx j w‖) (pbox z 1) volume :=
    hcv.norm.continuousOn.integrableOn_compact (isCompact_pbox _ _)
  have hL := setIntegral_norm_le_measureReal_rpow_mul_eLpNorm htop hp1
    (hvx.mono_measure Measure.restrict_le_self)
  rw [hvol, Real.one_rpow, one_mul] at hL
  have hL' : (eLpNorm (vx j) (ENNReal.ofReal p) (volume.restrict (pbox z 1))).toReal ≤
      (eLpNorm (vx j) (ENNReal.ofReal p) volume).toReal :=
    ENNReal.toReal_mono hvx.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  calc ‖vx j z‖ = ∫ _ in pbox z 1, ‖vx j z‖ := by rw [setIntegral_const, hvol, one_smul]
    _ ≤ ∫ w in pbox z 1, (C + ‖vx j w‖) :=
        setIntegral_mono_on (integrableOn_const htop) ((integrableOn_const htop).add hint)
          (measurableSet_pbox _ _) fun w hw => by
            linarith [hB w hw, norm_sub_norm_le (vx j z) (vx j w)]
    _ = C + ∫ w in pbox z 1, ‖vx j w‖ := by
        rw [integral_add (integrableOn_const htop) hint, setIntegral_const, hvol, one_smul]
    _ ≤ _ := by linarith

section DefSeq

variable {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
  {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {v vt : ℕ → ℝ × (Fin d → ℝ) → ℂ}
  {vx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
  {p : ℝ}

theorem neg_one_smul_add_eq_sub {X : Type*} (f g : X) [AddCommGroup X] [Module ℂ X] :
    f + (-1 : ℂ) • g = f - g := by
  rw [neg_one_smul, sub_eq_add_neg]

/-- The defining sequence is uniformly Cauchy (values). -/
theorem defSeq_value_cauchy (hp : (d : ℝ) + 2 < p)
    (hw : ∀ n, IsC12BarWitness univ (v n) (vt n) (vx n) (vxx n))
    (hmem : ∀ n, MemLp (v n) (ENNReal.ofReal p) volume ∧
      MemLp (vt n) (ENNReal.ofReal p) volume ∧ (∀ i, MemLp (vx n i) (ENNReal.ofReal p) volume) ∧
      ∀ i j, MemLp (vxx n i j) (ENNReal.ofReal p) volume)
    (hu0 : MemLp u (ENNReal.ofReal p) volume) (hut : MemLp ut (ENNReal.ofReal p) volume)
    (hux : ∀ i, MemLp (ux i) (ENNReal.ofReal p) volume)
    (hcv : Tendsto (fun n => eLpNorm (v n - u) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hcvt : Tendsto (fun n => eLpNorm (vt n - ut) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hcvx : ∀ i, Tendsto (fun n => eLpNorm (vx n i - ux i) (ENNReal.ofReal p) volume) atTop
      (𝓝 0)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ n m z, ‖v n z - v m z‖ ≤ a n + a m := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set q := ENNReal.ofReal p with hq
  set Nα := campanatoConst d (1 - (d + 2 : ℝ) / p) with hNαdef
  refine ⟨fun n => 2 * Nα * ((eLpNorm (vt n - ut) q volume).toReal +
    2 * unitBallVol d * ∑ i, (eLpNorm (vx n i - ux i) q volume).toReal) +
    (eLpNorm (v n - u) q volume).toReal, ?_, ?_⟩
  · have h1 := tendsto_toReal_eLpNorm_sub hcvt
    have h2 : ∀ i, Tendsto (fun n => (eLpNorm (vx n i - ux i) q volume).toReal) atTop (𝓝 0) :=
      fun i => tendsto_toReal_eLpNorm_sub (hcvx i)
    have h3 := tendsto_toReal_eLpNorm_sub hcv
    have h4 := ((h1.add ((tendsto_finsetSum Finset.univ fun i _ => h2 i).const_mul
      (2 * unitBallVol d))).const_mul (2 * Nα)).add h3
    simpa using h4
  · intro n m z
    have hb := IsC12BarWitness.norm_le_of_memLp ((hw n).add ((hw m).const_smul (-1))) hp
      ((hmem n).1.add ((hmem m).1.const_smul (-1)))
      ((hmem n).2.1.add ((hmem m).2.1.const_smul (-1)))
      (fun i => by
        rw [Pi.add_apply, Pi.smul_apply]
        exact ((hmem n).2.2.1 i).add (((hmem m).2.2.1 i).const_smul (-1))) z
    simp only [neg_one_smul_add_eq_sub, Pi.sub_apply] at hb
    refine hb.trans ?_
    calc 2 * Nα * ((eLpNorm (vt n - vt m) q volume).toReal + 2 * unitBallVol d *
          ∑ i, (eLpNorm (vx n i - vx m i) q volume).toReal) +
          (eLpNorm (v n - v m) q volume).toReal
        ≤ 2 * Nα * (((eLpNorm (vt n - ut) q volume).toReal +
            (eLpNorm (vt m - ut) q volume).toReal) + 2 * unitBallVol d *
          ∑ i, ((eLpNorm (vx n i - ux i) q volume).toReal +
            (eLpNorm (vx m i - ux i) q volume).toReal)) +
          ((eLpNorm (v n - u) q volume).toReal + (eLpNorm (v m - u) q volume).toReal) := by
          have hNα : 0 ≤ Nα :=
            campanatoConst_nonneg d (by rw [sub_pos, div_lt_one (by linarith)]; exact hp)
          have hB1 := unitBallVol_nonneg d
          gcongr with i
          · exact toReal_eLpNorm_sub_le_add hp1 (hmem n).2.1 (hmem m).2.1 hut
          · exact toReal_eLpNorm_sub_le_add hp1 ((hmem n).2.2.1 i) ((hmem m).2.2.1 i) (hux i)
          · exact toReal_eLpNorm_sub_le_add hp1 (hmem n).1 (hmem m).1 hu0
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          ring

/-- The spatial derivatives of the defining sequence are uniformly Cauchy. -/
theorem defSeq_grad_cauchy (hp : (d : ℝ) + 2 < p)
    (hw : ∀ n, IsC12BarWitness univ (v n) (vt n) (vx n) (vxx n))
    (hmem : ∀ n, MemLp (v n) (ENNReal.ofReal p) volume ∧
      MemLp (vt n) (ENNReal.ofReal p) volume ∧ (∀ i, MemLp (vx n i) (ENNReal.ofReal p) volume) ∧
      ∀ i j, MemLp (vxx n i j) (ENNReal.ofReal p) volume)
    (hut : MemLp ut (ENNReal.ofReal p) volume)
    (hux : ∀ i, MemLp (ux i) (ENNReal.ofReal p) volume)
    (huxx : ∀ i j, MemLp (uxx i j) (ENNReal.ofReal p) volume)
    (hcvt : Tendsto (fun n => eLpNorm (vt n - ut) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hcvx : ∀ i, Tendsto (fun n => eLpNorm (vx n i - ux i) (ENNReal.ofReal p) volume) atTop
      (𝓝 0))
    (hcvxx : ∀ i j, Tendsto (fun n => eLpNorm (vxx n i j - uxx i j) (ENNReal.ofReal p) volume)
      atTop (𝓝 0)) (j : Fin d) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ n m z, ‖vx n j z - vx m j z‖ ≤ a n + a m := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set q := ENNReal.ofReal p with hq
  set Nα := campanatoConst d (1 - (d + 2 : ℝ) / p) with hNαdef
  refine ⟨fun n => 2 * Nα * (2 ^ (d + 1) * ((eLpNorm (vxx n j j - uxx j j) q volume).toReal +
    (eLpNorm (vt n - ut) q volume).toReal) +
    2 * unitBallVol d * ∑ i, (eLpNorm (vxx n j i - uxx j i) q volume).toReal) +
    (eLpNorm (vx n j - ux j) q volume).toReal, ?_, ?_⟩
  · have h1 := tendsto_toReal_eLpNorm_sub (hcvxx j j)
    have h1' := tendsto_toReal_eLpNorm_sub hcvt
    have h2 : ∀ i, Tendsto (fun n => (eLpNorm (vxx n j i - uxx j i) q volume).toReal) atTop
        (𝓝 0) := fun i => tendsto_toReal_eLpNorm_sub (hcvxx j i)
    have h3 := tendsto_toReal_eLpNorm_sub (hcvx j)
    have h4 := ((((h1.add h1').const_mul (2 ^ (d + 1))).add
      ((tendsto_finsetSum Finset.univ fun i _ => h2 i).const_mul
      (2 * unitBallVol d))).const_mul (2 * Nα)).add h3
    simpa using h4
  · intro n m z
    have hb := IsC12BarWitness.norm_grad_le_of_memLp ((hw n).add ((hw m).const_smul (-1))) j hp
      ((hmem n).2.1.add ((hmem m).2.1.const_smul (-1)))
      (by
        rw [Pi.add_apply, Pi.smul_apply]
        exact ((hmem n).2.2.1 j).add (((hmem m).2.2.1 j).const_smul (-1)))
      (fun i => by
        rw [Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply]
        exact ((hmem n).2.2.2 j i).add (((hmem m).2.2.2 j i).const_smul (-1))) z
    simp only [neg_one_smul_add_eq_sub, Pi.sub_apply] at hb
    refine hb.trans ?_
    have hNα : 0 ≤ Nα :=
      campanatoConst_nonneg d (by rw [sub_pos, div_lt_one (by linarith)]; exact hp)
    have hB1 := unitBallVol_nonneg d
    calc 2 * Nα * (2 ^ (d + 1) * ((eLpNorm (vxx n j j - vxx m j j) q volume).toReal +
          (eLpNorm (vt n - vt m) q volume).toReal) +
          2 * unitBallVol d * ∑ i, (eLpNorm (vxx n j i - vxx m j i) q volume).toReal) +
          (eLpNorm (vx n j - vx m j) q volume).toReal
        ≤ 2 * Nα * (2 ^ (d + 1) * (((eLpNorm (vxx n j j - uxx j j) q volume).toReal +
            (eLpNorm (vxx m j j - uxx j j) q volume).toReal) +
            ((eLpNorm (vt n - ut) q volume).toReal + (eLpNorm (vt m - ut) q volume).toReal)) +
          2 * unitBallVol d * ∑ i, ((eLpNorm (vxx n j i - uxx j i) q volume).toReal +
            (eLpNorm (vxx m j i - uxx j i) q volume).toReal)) +
          ((eLpNorm (vx n j - ux j) q volume).toReal +
            (eLpNorm (vx m j - ux j) q volume).toReal) := by
          gcongr with i
          · exact toReal_eLpNorm_sub_le_add hp1 ((hmem n).2.2.2 j j) ((hmem m).2.2.2 j j)
              (huxx j j)
          · exact toReal_eLpNorm_sub_le_add hp1 (hmem n).2.1 (hmem m).2.1 hut
          · exact toReal_eLpNorm_sub_le_add hp1 ((hmem n).2.2.2 j i) ((hmem m).2.2.2 j i)
              (huxx j i)
          · exact toReal_eLpNorm_sub_le_add hp1 ((hmem n).2.2.1 j) ((hmem m).2.2.1 j) (hux j)
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          ring

end DefSeq

end ReactionDiffusionLib.ParabolicSobolev

end
