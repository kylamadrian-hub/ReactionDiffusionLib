/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The energy estimate for `U' = W + μ U` (Krylov, proof of Lemma 2.1.1, p. 47)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, proof of
Lemma 2.1.1 (p. 47): for each `ξ`, the Fourier transform `ũ(t, ξ)` satisfies
`ũ_t = (λ + A(t, ξ)) ũ + f̃` with `A(t, ξ) ≥ κ|ξ|²`, `ũ(t, ξ) = 0` for large `t`, and
"`∫_T^∞ (λ + κ|ξ|²)² |ũ(t, ξ)|² dt ≤ ∫_T^∞ |f̃(t, ξ)|² dt`".

Krylov derives this from the representation (4) and Minkowski's inequality. Here it is derived
from the energy identity `d/dt |U|² = 2 Re(Ū U')`, which needs no integral representation: with
`W = U' - μ U` and `μ ≥ m > 0`, `d/dt |U|² ≥ m |U|² - |W|²/m`, and integrating from `t₀` to a
time where `U` vanishes gives `m² ∫ |U|² ≤ ∫ |W|²`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

/-- `‖z‖ₑ² = ofReal (‖z‖²)`. -/
theorem eNorm_sq_eq_ofReal {E : Type*} [SeminormedAddCommGroup E] (z : E) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- The energy estimate on an interval `[t₀, b]` with `U b = 0`. -/
theorem energy_estimate_interval {t0 b m : ℝ} (hm : 0 < m) (htb : t0 ≤ b) {U U' : ℝ → ℂ}
    {μ : ℝ → ℝ} (hU : ∀ t ∈ Icc t0 b, HasDerivAt U (U' t) t)
    (hU'c : ContinuousOn U' (Icc t0 b)) (hUb : U b = 0) (hμ : ∀ t ∈ Icc t0 b, m ≤ μ t)
    (hW : IntegrableOn (fun t => ‖U' t - (μ t : ℂ) * U t‖ ^ 2) (Icc t0 b)) :
    m ^ 2 * ∫ t in t0..b, ‖U t‖ ^ 2 ≤ ∫ t in t0..b, ‖U' t - (μ t : ℂ) * U t‖ ^ 2 := by
  set W : ℝ → ℂ := fun t => U' t - (μ t : ℂ) * U t
  have hUc : ContinuousOn U (Icc t0 b) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hU2 : ContinuousOn (fun t => ‖U t‖ ^ 2) (Icc t0 b) := (hUc.norm).pow 2
  have hE : ∀ t ∈ uIcc t0 b, HasDerivAt (fun s => ‖U s‖ ^ 2) (2 * ⟪U t, U' t⟫) t := by
    rw [uIcc_of_le htb]
    exact fun t ht => (hU t ht).norm_sq
  have hEc : ContinuousOn (fun t => 2 * ⟪U t, U' t⟫) (Icc t0 b) :=
    continuousOn_const.mul (hUc.inner hU'c)
  have hEi : IntervalIntegrable (fun t => 2 * ⟪U t, U' t⟫) volume t0 b :=
    (hEc.mono (by rw [uIcc_of_le htb])).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hE hEi
  have hpt : ∀ t ∈ Icc t0 b, m * ‖U t‖ ^ 2 - ‖W t‖ ^ 2 / m ≤ 2 * ⟪U t, U' t⟫ := by
    intro t ht
    have hU' : U' t = W t + (μ t) • U t := by simp [W, Complex.real_smul]
    rw [hU', inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : -(‖U t‖ * ‖W t‖) ≤ ⟪U t, W t⟫ := neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have h2 : 2 * (‖U t‖ * ‖W t‖) ≤ m * ‖U t‖ ^ 2 + ‖W t‖ ^ 2 / m := by
      rw [← sub_nonneg]
      have : m * ‖U t‖ ^ 2 + ‖W t‖ ^ 2 / m - 2 * (‖U t‖ * ‖W t‖) =
          (m * ‖U t‖ - ‖W t‖) ^ 2 / m := by
        field_simp
        ring
      rw [this]
      positivity
    have h3 : m * ‖U t‖ ^ 2 ≤ μ t * ‖U t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hμ t ht) (sq_nonneg _)
    nlinarith
  have hWi : IntervalIntegrable (fun t => ‖W t‖ ^ 2) volume t0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htb).2 hW
  have hUi : IntervalIntegrable (fun t => ‖U t‖ ^ 2) volume t0 b :=
    (hU2.mono (by rw [uIcc_of_le htb])).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on htb
    ((hUi.const_mul m).sub (hWi.div_const m)) hEi hpt
  rw [hFTC, hUb, norm_zero, intervalIntegral.integral_sub (hUi.const_mul m) (hWi.div_const m),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at hmono
  have h4 : m * ∫ t in t0..b, ‖U t‖ ^ 2 ≤ (∫ t in t0..b, ‖W t‖ ^ 2) / m := by
    nlinarith [sq_nonneg ‖U t0‖]
  rw [le_div_iff₀ hm] at h4
  calc m ^ 2 * ∫ t in t0..b, ‖U t‖ ^ 2 = m * (∫ t in t0..b, ‖U t‖ ^ 2) * m := by ring
    _ ≤ ∫ t in t0..b, ‖W t‖ ^ 2 := h4

/-- **The energy estimate** (Krylov, proof of Lemma 2.1.1, p. 47). Let `U` be differentiable on
`(a, ∞)` with derivative `U'` continuous there, `U = 0` on `[b, ∞)`, and `μ ≥ m > 0` measurable
on `(a, ∞)`. Then `m² ∫_a^∞ |U|² ≤ ∫_a^∞ |U' - μ U|²`. -/
theorem energy_estimate {a b m : ℝ} (hm : 0 < m) {U U' : ℝ → ℂ} {μ : ℝ → ℝ}
    (hU : ∀ t, a < t → HasDerivAt U (U' t) t) (hU'c : ContinuousOn U' (Ioi a))
    (hUb : ∀ t, b ≤ t → U t = 0) (hμ : ∀ t, a < t → m ≤ μ t)
    (hμm : AEMeasurable μ (volume.restrict (Ioi a))) :
    ENNReal.ofReal (m ^ 2) * ∫⁻ t in Ioi a, ‖U t‖ₑ ^ 2 ≤
      ∫⁻ t in Ioi a, ‖U' t - (μ t : ℂ) * U t‖ₑ ^ 2 := by
  set W : ℝ → ℂ := fun t => U' t - (μ t : ℂ) * U t
  set s : ℕ → ℝ := fun n => a + 1 / ((n : ℝ) + 1)
  have hs : ∀ n, a < s n := fun n => by
    simp only [s]
    linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
  have hUnion : Ioi a = ⋃ n, Ioi (s n) := by
    ext t
    simp only [mem_Ioi, mem_iUnion]
    refine ⟨fun ht => ?_, fun ⟨n, hn⟩ => (hs n).trans hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
    exact ⟨n, by simp only [s]; linarith⟩
  have hdir : Directed (· ⊆ ·) fun n => Ioi (s n) := by
    refine Monotone.directed_le fun n k hnk => Ioi_subset_Ioi ?_
    simp only [s]
    gcongr
  have hUc : ContinuousOn U (Ioi a) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hWm : AEStronglyMeasurable W (volume.restrict (Ioi a)) :=
    (hU'c.aestronglyMeasurable measurableSet_Ioi).sub
      ((Complex.measurable_ofReal.comp_aemeasurable hμm).aestronglyMeasurable.mul
        (hUc.aestronglyMeasurable measurableSet_Ioi))
  calc ENNReal.ofReal (m ^ 2) * ∫⁻ t in Ioi a, ‖U t‖ₑ ^ 2
      = ⨆ n, ENNReal.ofReal (m ^ 2) * ∫⁻ t in Ioi (s n), ‖U t‖ₑ ^ 2 := by
        rw [hUnion, setLIntegral_iUnion_of_directed _ hdir, ENNReal.mul_iSup]
    _ ≤ ∫⁻ t in Ioi a, ‖W t‖ₑ ^ 2 := by
      refine iSup_le fun n => ?_
      set t0 := s n
      have ht0 := hs n
      rcases le_or_gt b t0 with hb | hb
      · have : ∫⁻ t in Ioi t0, ‖U t‖ₑ ^ 2 = 0 := by
          rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
            (fun t ht => by simp [hUb t (hb.trans (le_of_lt ht))]), lintegral_zero]
        rw [this, mul_zero]
        exact bot_le
      have hsplit : ∫⁻ t in Ioi t0, ‖U t‖ₑ ^ 2 = ∫⁻ t in Ioc t0 b, ‖U t‖ₑ ^ 2 := by
        rw [← Ioc_union_Ioi_eq_Ioi hb.le, lintegral_union measurableSet_Ioi
          (Ioc_disjoint_Ioi le_rfl),
          setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
            (fun t ht => by simp [hUb t (le_of_lt ht)]), lintegral_zero, add_zero]
      have hsub : Icc t0 b ⊆ Ioi a := fun t ht => ht0.trans_le ht.1
      have hWle : ∫⁻ t in Ioc t0 b, ‖W t‖ₑ ^ 2 ≤ ∫⁻ t in Ioi a, ‖W t‖ₑ ^ 2 :=
        lintegral_mono_set (Ioc_subset_Icc_self.trans hsub)
      rcases eq_or_ne (∫⁻ t in Ioc t0 b, ‖W t‖ₑ ^ 2) ∞ with hinf | hfin
      · rw [hinf, top_le_iff] at hWle
        rw [hWle]
        exact le_top
      have hWi : IntegrableOn (fun t => ‖W t‖ ^ 2) (Icc t0 b) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc]
        refine ⟨((hWm.mono_measure (Measure.restrict_mono
          (Ioc_subset_Icc_self.trans hsub) le_rfl)).norm.pow 2), ?_⟩
        rw [HasFiniteIntegral]
        simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _), ← eNorm_sq_eq_ofReal]
        exact hfin.lt_top
      have hUi : IntegrableOn (fun t => ‖U t‖ ^ 2) (Icc t0 b) :=
        ((hUc.mono hsub).norm.pow 2).integrableOn_compact isCompact_Icc
      have hmain := energy_estimate_interval hm hb.le (fun t ht => hU t (hsub ht))
        (hU'c.mono hsub) (hUb b le_rfl) (fun t ht => hμ t (hsub ht)) hWi
      rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le] at hmain
      rw [hsplit]
      refine le_trans ?_ hWle
      simp_rw [eNorm_sq_eq_ofReal]
      rw [← ofReal_integral_eq_lintegral_ofReal (hUi.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun _ => sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal (hWi.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg m)]
      exact ENNReal.ofReal_le_ofReal hmain

end ReactionDiffusionLib.Krylov

end
