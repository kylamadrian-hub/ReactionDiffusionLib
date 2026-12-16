/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.Box
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Parabolic Campanato estimate on boxes (continuous functions)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Exercise 10.1.9 (p. 208): a mean-oscillation bound `M ρ^α` over parabolic cylinders of radius `ρ`
gives `|u(t,x) − u(s,y)| ≤ N M ((t − s, x − y))^α`.

This file proves the quantitative form used for the parabolic embedding, for functions continuous
on a set `S ⊆ ℝ × ℝ^d`, with the closed boxes `B(c, r)` of `Box.lean` in place of cylinders: if
`⨍_B ‖f − f_B‖ ≤ K r^α` for every box `B = B(c, r) ⊆ S`, then
`‖f z − f w‖ ≤ 2 · 2^{d+2} / (1 − 2^{−α}) · K r^α` whenever `z, w ∈ B(c, r) ⊆ S`.

The proof (dyadic telescoping of averages over the boxes obtained by parabolic dilation toward a
point) follows the one of `PDE.Parabolic.exists_parabolicHolder_ae_eq_of_campanato_l1` in
PaperLib (`Analysis/PDE/ParabolicRegularity/CenteredCampanato`), whose public statement
does not record the constant; continuity replaces the Lebesgue differentiation step.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Comparison of averages over nested sets: for `B' ⊆ B`,
`‖f_{B'} − f_B‖ ≤ (|B| / |B'|) ⨍_B ‖f − f_B‖`. -/
theorem norm_setAverage_sub_setAverage_le {B B' : Set X} (h : B' ⊆ B)
    (h0' : μ B' ≠ 0) (htop : μ B ≠ ∞) {f : X → F} (hf : IntegrableOn f B μ) :
    ‖(⨍ y in B', f y ∂μ) - ⨍ y in B, f y ∂μ‖ ≤
      μ.real B / μ.real B' * ⨍ y in B, ‖f y - ⨍ w in B, f w ∂μ‖ ∂μ := by
  have htop' : μ B' ≠ ∞ := ne_top_of_le_ne_top htop (measure_mono h)
  set c := ⨍ w in B, f w ∂μ
  have hg : IntegrableOn (fun y => f y - c) B μ := hf.sub (integrableOn_const htop)
  have h1 : ⨍ y in B', (f y - c) ∂μ = (⨍ y in B', f y ∂μ) - c := by
    rw [setAverage_fun_sub (hf.mono_set h) (integrableOn_const htop'),
      setAverage_const h0' htop']
  have hpos' : 0 < μ.real B' := ENNReal.toReal_pos h0' htop'
  rw [← h1, setAverage_eq, setAverage_eq, smul_eq_mul, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.2 measureReal_nonneg)]
  calc (μ.real B')⁻¹ * ‖∫ y in B', (f y - c) ∂μ‖
      ≤ (μ.real B')⁻¹ * ∫ y in B', ‖f y - c‖ ∂μ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (μ.real B')⁻¹ * ∫ y in B, ‖f y - c‖ ∂μ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hg.norm
          (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun _ hx => h hx))
          (inv_nonneg.2 measureReal_nonneg)
    _ = μ.real B / μ.real B' * ((μ.real B)⁻¹ * ∫ y in B, ‖f y - c‖ ∂μ) := by
        rcases eq_or_ne (μ.real B) 0 with h0 | h0
        · have : μ.real B' = 0 := le_antisymm (h0 ▸ measureReal_mono h htop) measureReal_nonneg
          exact absurd this hpos'.ne'
        · field_simp

/-- An average of `f` over `B` is close to `f z` when `f` is close to `f z` on `B`. -/
theorem norm_setAverage_sub_le_of_forall {B : Set X} (h0 : μ B ≠ 0) (htop : μ B ≠ ∞)
    {f : X → F} (hf : IntegrableOn f B μ) {a : F} {ε : ℝ} (hε : ∀ y ∈ B, ‖f y - a‖ ≤ ε) :
    ‖(⨍ y in B, f y ∂μ) - a‖ ≤ ε := by
  have h1 : ⨍ y in B, (f y - a) ∂μ = (⨍ y in B, f y ∂μ) - a := by
    rw [setAverage_fun_sub hf (integrableOn_const htop), setAverage_const h0 htop]
  have hpos : 0 < μ.real B := ENNReal.toReal_pos h0 htop
  rw [← h1, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := μ) htop.lt_top hε
  calc (μ.real B)⁻¹ * ‖∫ y in B, (f y - a) ∂μ‖ ≤ (μ.real B)⁻¹ * (ε * μ.real B) := by gcongr
    _ = ε := by field_simp

variable {d : ℕ}

/-- The Campanato constant `2^{d+2} / (1 − 2^{−α})`. -/
noncomputable def campanatoConst (d : ℕ) (α : ℝ) : ℝ := 2 ^ (d + 2) / (1 - (1 / 2 : ℝ) ^ α)

theorem campanatoConst_nonneg (d : ℕ) {α : ℝ} (hα : 0 < α) : 0 ≤ campanatoConst d α := by
  have : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  unfold campanatoConst; exact div_nonneg (by positivity) (by linarith)

/-- **Campanato, pointwise step.** If `f` is continuous on `S` and its mean oscillation over every
box `B(c', ρ) ⊆ S` with `ρ ≤ r` is at most `K ρ^α`, then
`‖f z − f_{B(c,r)}‖ ≤ 2^{d+2}/(1 − 2^{−α}) K r^α` for `z ∈ B(c, r) ⊆ S`. -/
theorem norm_sub_setAverage_pbox_le {S : Set (ℝ × (Fin d → ℝ))} {f : ℝ × (Fin d → ℝ) → F}
    {K α : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hf : ContinuousOn f S)
    {c z : ℝ × (Fin d → ℝ)} {r : ℝ}
    (hosc : ∀ c' ρ, 0 < ρ → ρ ≤ r → pbox c' ρ ⊆ S →
      ⨍ y in pbox c' ρ, ‖f y - ⨍ w in pbox c' ρ, f w‖ ≤ K * ρ ^ α)
    (hr : 0 < r) (hS : pbox c r ⊆ S) (hz : z ∈ pbox c r) :
    ‖f z - ⨍ w in pbox c r, f w‖ ≤ campanatoConst d α * K * r ^ α := by
  set q : ℝ := (1 / 2 : ℝ) ^ α with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  -- the dyadic boxes
  set rk : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * r with hrk
  set ck : ℕ → ℝ × (Fin d → ℝ) := fun k => pdil z ((1 / 2 : ℝ) ^ k) c with hck
  set Bk : ℕ → Set (ℝ × (Fin d → ℝ)) := fun k => pbox (ck k) (rk k) with hBk
  have hrk_pos : ∀ k, 0 < rk k := fun k => by positivity
  have hz_k : ∀ k, z ∈ Bk k := fun k => mem_pbox_pdil hz (by positivity)
  have hBS : ∀ k, Bk k ⊆ S := fun k =>
    (pbox_pdil_subset hz (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans hS
  have hnext : ∀ k, Bk (k + 1) = pbox (pdil z (1 / 2) (ck k)) (1 / 2 * rk k) := by
    intro k
    simp only [hBk, hck, hrk, pdil_pdil, pow_succ]
    congr 1 <;> ring_nf
  have hsub : ∀ k, Bk (k + 1) ⊆ Bk k := fun k => by
    rw [hnext k]; exact pbox_pdil_subset (hz_k k) (by norm_num) (by norm_num)
  have hint : ∀ k, IntegrableOn f (Bk k) volume := fun k =>
    (hf.mono (hBS k)).integrableOn_compact (isCompact_pbox _ _)
  -- one dyadic step
  have hstep : ∀ k, ‖(⨍ y in Bk (k + 1), f y) - ⨍ y in Bk k, f y‖ ≤
      2 ^ (d + 2) * K * r ^ α * q ^ k := by
    intro k
    have h := norm_setAverage_sub_setAverage_le (μ := volume) (hsub k)
      (volume_pbox_pos _ (hrk_pos (k + 1))) (volume_pbox_ne_top _ (hrk_pos k).le)
      (hint k)
    have hratio : volume.real (Bk k) / volume.real (Bk (k + 1)) = 2 ^ (d + 2) := by
      have h2 : rk (k + 1) = rk k / 2 := by simp only [hrk, pow_succ]; ring
      have hne : rk k ^ (d + 2) ≠ 0 := pow_ne_zero _ (hrk_pos k).ne'
      simp only [hBk]
      rw [measureReal_pbox _ (hrk_pos _).le, measureReal_pbox _ (hrk_pos _).le, h2, div_pow]
      field_simp
    have hosc' := hosc (ck k) (rk k) (hrk_pos k)
      (mul_le_of_le_one_left hr.le (pow_le_one₀ (by norm_num) (by norm_num))) (hBS k)
    have hpow : rk k ^ α = r ^ α * q ^ k := by
      simp only [hrk, hq]
      rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) α]
      ring
    rw [hratio] at h
    calc _ ≤ 2 ^ (d + 2) * ⨍ y in Bk k, ‖f y - ⨍ w in Bk k, f w‖ := h
      _ ≤ 2 ^ (d + 2) * (K * rk k ^ α) := by gcongr
      _ = _ := by rw [hpow]; ring
  -- telescoping
  have htel : ∀ k, ‖(⨍ y in Bk k, f y) - ⨍ y in Bk 0, f y‖ ≤
      2 ^ (d + 2) * K * r ^ α * ∑ j ∈ Finset.range k, q ^ j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc _ ≤ ‖(⨍ y in Bk (k + 1), f y) - ⨍ y in Bk k, f y‖ +
            ‖(⨍ y in Bk k, f y) - ⨍ y in Bk 0, f y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by linarith [hstep k]
  have hsum : ∀ k, ∑ j ∈ Finset.range k, q ^ j ≤ 1 / (1 - q) := fun k => by
    rw [Finset.range_eq_Ico]
    exact (geom_sum_Ico_le_of_lt_one hq0 hq1).trans_eq (by rw [pow_zero])
  -- the averages converge to `f z`
  have hlim : Tendsto (fun k => ⨍ y in Bk k, f y) atTop (𝓝 (f z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 (hf z (hS hz)) (ε / 2) (half_pos hε)
    have hr0 : Tendsto rk atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const r
      rw [zero_mul] at this
      exact this
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hr0.eventually (gt_mem_nhds (lt_min hδ one_pos)))
    refine ⟨N, fun k hk => ?_⟩
    have hk' := lt_min_iff.1 (hN k hk)
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_setAverage_sub_le_of_forall (volume_pbox_pos _ (hrk_pos k))
      (volume_pbox_ne_top _ (hrk_pos k).le) (hint k) (ε := ε / 2) fun y hy => ?_)
      (half_lt_self hε)
    have hd := dist_le_of_mem_pbox (hrk_pos k).le hy (hz_k k)
    have hmax : max (rk k ^ 2) (rk k) < δ :=
      max_lt (by nlinarith [hk'.1, hk'.2, hrk_pos k]) hk'.1
    rw [← dist_eq_norm]
    exact (hδf (hBS k hy) (hd.trans_lt hmax)).le
  have hB0 : Bk 0 = pbox c r := by
    have hc0 : ck 0 = c := Prod.ext (by simp [hck, pdil]) (funext fun i => by simp [hck, pdil])
    simp only [hBk, hc0, hrk, pow_zero, one_mul]
  rw [← hB0]
  refine le_of_tendsto' ((hlim.sub_const _).norm) fun k => (htel k).trans ?_
  calc 2 ^ (d + 2) * K * r ^ α * ∑ j ∈ Finset.range k, q ^ j
      ≤ 2 ^ (d + 2) * K * r ^ α * (1 / (1 - q)) := by gcongr; exact hsum k
    _ = campanatoConst d α * K * r ^ α := by rw [campanatoConst, hq]; ring

/-- **Parabolic Campanato estimate on boxes** (Krylov, Exercise 10.1.9, for continuous `f`).
If `f` is continuous on `S` and `⨍_B ‖f − f_B‖ ≤ K ρ^α` for every box `B = B(c', ρ) ⊆ S` with
`ρ ≤ r`, then `‖f z − f w‖ ≤ 2 · 2^{d+2}/(1 − 2^{−α}) · K r^α` for all `z, w` in a box
`B(c, r) ⊆ S`. -/
theorem norm_sub_le_of_campanato {S : Set (ℝ × (Fin d → ℝ))} {f : ℝ × (Fin d → ℝ) → F}
    {K α : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hf : ContinuousOn f S)
    {c z w : ℝ × (Fin d → ℝ)} {r : ℝ}
    (hosc : ∀ c' ρ, 0 < ρ → ρ ≤ r → pbox c' ρ ⊆ S →
      ⨍ y in pbox c' ρ, ‖f y - ⨍ w in pbox c' ρ, f w‖ ≤ K * ρ ^ α)
    (hr : 0 < r) (hS : pbox c r ⊆ S) (hz : z ∈ pbox c r)
    (hw : w ∈ pbox c r) :
    ‖f z - f w‖ ≤ 2 * campanatoConst d α * K * r ^ α := by
  have h1 := norm_sub_setAverage_pbox_le hα hK hf hosc hr hS hz
  have h2 := norm_sub_setAverage_pbox_le hα hK hf hosc hr hS hw
  rw [norm_sub_rev] at h2
  calc ‖f z - f w‖ ≤ ‖f z - ⨍ y in pbox c r, f y‖ + ‖(⨍ y in pbox c r, f y) - f w‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

end ReactionDiffusionLib.ParabolicSobolev

end
