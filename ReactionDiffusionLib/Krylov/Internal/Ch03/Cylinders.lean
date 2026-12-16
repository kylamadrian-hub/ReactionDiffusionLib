/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.FeffermanStein
public import ReactionDiffusionLib.Krylov.Internal.Ch03.ParabolicDyadic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Krylov, §3.3: parabolic cylinders, `𝕄g`, `g^♯`, and Theorem 3.3.1

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
§3, pp. 87–88: "In particular applications the following classical maximal and sharp functions
are used: `𝕄g(t,x) = sup_{Q∈ℚ:(t,x)∈Q} ⨍_Q |g(s,y)| dyds`,
`g^♯(t,x) = sup_{Q∈ℚ:(t,x)∈Q} ⨍_Q |g(s,y) − g_Q| dyds`, (1) where `ℚ` is the collection of
cylinders `Q_r(t,x) = (t, t + r²) × B_r(x)`, `(t,x) ∈ ℝ^{d+1}`, `r ∈ (0,∞)`,
`g_Q = ⨍_Q g(s,y) dyds = |Q|⁻¹ ∫_Q g(s,y) dyds`, and `|Q|` is the Lebesgue measure of
`Q ⊂ ℝ^{d+1}`."

`ℝ^{d+1} = ℝ × (Fin d → ℝ)`; `B_r(x)` is the open Euclidean ball (`euclBallL2`). The dyadic sharp
function `g^#` is `dyadicSharpR volume (parabolicDyadicPartition d)` (Example 3.1.3).

* `euclBallL2`, `parabolicCylinderL2`, `cylMaximalR` (`𝕄g`), `cylSharpR` (`g^♯`).
* `thm_3_3_1`: Krylov's Theorem 3.3.1 (parabolic part).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- `B_r(x) = {y ∈ ℝ^d : |y − x| < r}`, `|·|` the Euclidean norm: the open ball, consistent
with the open interval `(t, t + r²)` of `Q_r` and with Krylov's use of open balls. -/
def euclBallL2 (x : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {y | ‖WithLp.toLp 2 (y - x)‖ < r}

/-- **Krylov, p. 87.** The cylinder `Q_r(t,x) = (t, t + r²) × B_r(x)`. -/
def parabolicCylinderL2 (r : ℝ) (z : ℝ × (Fin d → ℝ)) : Set (ℝ × (Fin d → ℝ)) :=
  Ioo z.1 (z.1 + r ^ 2) ×ˢ euclBallL2 z.2 r

/-- **Krylov, §3.3, (1) (p. 87).** `𝕄g(t,x) = sup_{Q∈ℚ:(t,x)∈Q} ⨍_Q |g(s,y)| dyds`, the
supremum over the cylinders `Q = Q_r(s,y) ∈ ℚ`, `r > 0`, containing `(t,x)`. -/
noncomputable def cylMaximalR (g : ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : ℝ × (Fin d → ℝ)) (_ : z ∈ parabolicCylinderL2 r c),
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w‖ₑ

/-- **Krylov, §3.3, (1) (p. 87).** `g^♯(t,x) = sup_{Q∈ℚ:(t,x)∈Q} ⨍_Q |g(s,y) − g_Q| dyds`. -/
noncomputable def cylSharpR (g : ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : ℝ × (Fin d → ℝ)) (_ : z ∈ parabolicCylinderL2 r c),
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w - ⨍ v in parabolicCylinderL2 r c, g v‖ₑ

theorem euclBall_eq_preimage (x : Fin d → ℝ) (r : ℝ) :
    euclBallL2 x r = WithLp.toLp 2 ⁻¹' Metric.ball (WithLp.toLp 2 x) r := by
  ext y
  simp [euclBallL2, dist_eq_norm, ← WithLp.toLp_sub]

theorem isOpen_euclBall (x : Fin d → ℝ) (r : ℝ) : IsOpen (euclBallL2 x r) := by
  rw [euclBall_eq_preimage]
  exact Metric.isOpen_ball.preimage (PiLp.continuous_toLp 2 _)

theorem isOpen_parabolicCylinder (r : ℝ) (z : ℝ × (Fin d → ℝ)) :
    IsOpen (parabolicCylinderL2 r z) :=
  isOpen_Ioo.prod (isOpen_euclBall _ _)

theorem measurableSet_parabolicCylinder (r : ℝ) (z : ℝ × (Fin d → ℝ)) :
    MeasurableSet (parabolicCylinderL2 r z) :=
  (isOpen_parabolicCylinder r z).measurableSet

/-- `ω_d = |B_1|`, the volume of the Euclidean unit ball. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ≥0∞ :=
  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem unitBallVolume_ne_zero : unitBallVolume d ≠ 0 :=
  (Metric.measure_ball_pos _ _ one_pos).ne'

theorem unitBallVolume_ne_top : unitBallVolume d ≠ ∞ :=
  measure_ball_lt_top.ne

theorem volume_euclBall (x : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (euclBallL2 x r) = ENNReal.ofReal (r ^ d) * unitBallVolume d := by
  rw [euclBall_eq_preimage, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    measurableSet_ball.nullMeasurableSet, Measure.addHaar_ball_of_pos _ _ hr,
    finrank_euclideanSpace_fin, unitBallVolume]

theorem volume_parabolicCylinder (z : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 < r) :
    volume (parabolicCylinderL2 r z) = ENNReal.ofReal (r ^ (d + 2)) * unitBallVolume d := by
  rw [parabolicCylinderL2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    volume_euclBall _ hr, add_sub_cancel_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← pow_add, add_comm]

theorem volume_parabolicCylinder_ne_top (z : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 < r) :
    volume (parabolicCylinderL2 r z) ≠ ∞ := by
  rw [volume_parabolicCylinder z hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top unitBallVolume_ne_top

theorem volume_parabolicCylinder_ne_zero (z : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 < r) :
    volume (parabolicCylinderL2 r z) ≠ 0 := by
  rw [volume_parabolicCylinder z hr]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' unitBallVolume_ne_zero

theorem setLAverage_le_cylMaximal (g : ℝ × (Fin d → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    {c z : ℝ × (Fin d → ℝ)} (hz : z ∈ parabolicCylinderL2 r c) :
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w‖ₑ ≤ cylMaximalR g z :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c (_ : z ∈ parabolicCylinderL2 r c) =>
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w‖ₑ) c hz le_rfl)

theorem setLAverage_le_cylSharp (g : ℝ × (Fin d → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    {c z : ℝ × (Fin d → ℝ)} (hz : z ∈ parabolicCylinderL2 r c) :
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w - ⨍ v in parabolicCylinderL2 r c, g v‖ₑ ≤
      cylSharpR g z :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c (_ : z ∈ parabolicCylinderL2 r c) =>
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w - ⨍ v in parabolicCylinderL2 r c, g v‖ₑ) c hz le_rfl)

/-- **Krylov, Exercise* 3.2.5 (first inequality, consequence).** For any constant `c`,
`⨍_C |f − f_C| ≤ 2 ⨍_C |f − c|`. -/
theorem setLAverage_sub_setAverage_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) {f : Ω → ℝ} (hf : IntegrableOn f s μ) (c : ℝ) :
    ⨍⁻ y in s, ‖f y - ⨍ v in s, f v ∂μ‖ₑ ∂μ ≤ 2 * ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ := by
  have hconst : ‖(⨍ v in s, f v ∂μ) - c‖ₑ ≤ ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ := by
    have hsub : ⨍ v in s, (f v - c) ∂μ = (⨍ v in s, f v ∂μ) - c := by
      rw [setAverage_fun_sub hf (integrableOn_const hs), setAverage_const hs0 hs]
    rw [← hsub]
    exact enorm_setAverage_le' μ s _
  calc ⨍⁻ y in s, ‖f y - ⨍ v in s, f v ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ y in s, (‖f y - c‖ₑ + ‖(⨍ v in s, f v ∂μ) - c‖ₑ) ∂μ := by
        simp only [setLAverage_eq]
        gcongr with y
        calc ‖f y - ⨍ v in s, f v ∂μ‖ₑ = ‖(f y - c) - ((⨍ v in s, f v ∂μ) - c)‖ₑ := by ring_nf
          _ ≤ _ := eNorm_sub_le
    _ = ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ + ‖(⨍ v in s, f v ∂μ) - c‖ₑ := by
        simp only [setLAverage_eq]
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.add_div,
          ENNReal.mul_div_cancel_right hs0 hs]
    _ ≤ _ := by rw [two_mul]; gcongr

/-- `⨍_C F ≤ K ⨍_Q F` for `C ⊂ Q`, `|Q| = K|C|`. -/
theorem setLAverage_le_mul_of_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {C Q : Set Ω} (hCQ : C ⊆ Q) {K : ℝ≥0∞} (hQC : μ Q = K * μ C) (hC0 : μ C ≠ 0)
    (hCtop : μ C ≠ ∞) (hQtop : μ Q ≠ ∞) (F : Ω → ℝ≥0∞) :
    ⨍⁻ y in C, F y ∂μ ≤ K * ⨍⁻ y in Q, F y ∂μ := by
  rw [setLAverage_eq, setLAverage_eq]
  refine (ENNReal.div_le_div_right (lintegral_mono_set hCQ) _).trans (le_of_eq ?_)
  rcases eq_or_ne (μ Q) 0 with hQ0 | hQ0
  · rw [setLIntegral_measure_zero _ _ hQ0, ENNReal.zero_div, ENNReal.zero_div, mul_zero]
  have hK : K = μ Q / μ C := by rw [hQC, ENNReal.mul_div_cancel_right hC0 hCtop]
  rw [hK, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc (μ C)⁻¹ * ∫⁻ y in Q, F y ∂μ
      = (μ C)⁻¹ * (∫⁻ y in Q, F y ∂μ) * (μ Q * (μ Q)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hQ0 hQtop, mul_one]
    _ = (μ C)⁻¹ * μ Q * ((μ Q)⁻¹ * ∫⁻ y in Q, F y ∂μ) := by ring

theorem four_zpow_neg (n : ℤ) : (4 : ℝ) ^ (-n) = ((2 : ℝ) ^ (-n)) ^ 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← zpow_natCast, ← zpow_mul, ← zpow_natCast,
    ← zpow_mul, mul_comm]

/-- The center of the cylinder enclosing the parabolic dyadic cube `ℂ_n(i)`. -/
noncomputable def cubeCylCenter (n : ℤ) (i : ℤ × (Fin d → ℤ)) : ℝ × (Fin d → ℝ) :=
  ((i.1 : ℝ) * (4 : ℝ) ^ (-n) - (4 : ℝ) ^ (-n), fun k => ((i.2 k : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n))

/-- A parabolic dyadic cube of level `n` lies in a cylinder of radius `(d + 2)2^{−n}`. -/
theorem parabolicDyadicCube_subset_cylinder (n : ℤ) (i : ℤ × (Fin d → ℤ)) :
    parabolicDyadicCube d n i ⊆
      parabolicCylinderL2 (((d : ℝ) + 2) * (2 : ℝ) ^ (-n)) (cubeCylCenter n i) := by
  have hs : 0 < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  intro y hy
  simp only [parabolicDyadicCube, mem_prod, mem_univ_pi, mem_Ico, four_zpow_neg] at hy
  obtain ⟨⟨ht1, ht2⟩, hx⟩ := hy
  simp only [parabolicCylinderL2, cubeCylCenter, four_zpow_neg, mem_prod, mem_Ioo, euclBallL2,
    mem_ofPred_eq, EuclideanSpace.norm_eq, WithLp.toLp_sub, PiLp.sub_apply, Real.norm_eq_abs,
    sq_abs]
  generalize (2 : ℝ) ^ (-n) = s at *
  have hR : 0 ≤ (((d : ℝ) + 2) ^ 2 - 2) * s ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg s)
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [Real.sqrt_lt' (by positivity)]
  have hterm : ∀ k : Fin d, (y.2 k - ((i.2 k : ℝ) + 1 / 2) * s) ^ 2 ≤ s ^ 2 / 4 := fun k => by
    obtain ⟨h1, h2⟩ := hx k
    nlinarith
  calc ∑ k, (y.2 k - ((i.2 k : ℝ) + 1 / 2) * s) ^ 2
      ≤ ∑ _k : Fin d, s ^ 2 / 4 := Finset.sum_le_sum fun k _ => hterm k
    _ = d * (s ^ 2 / 4) := by simp
    _ < (((d : ℝ) + 2) * s) ^ 2 := by nlinarith [mul_pos hs hs]

theorem volume_cubeCylinder (n : ℤ) (i : ℤ × (Fin d → ℤ)) :
    volume (parabolicCylinderL2 (((d : ℝ) + 2) * (2 : ℝ) ^ (-n)) (cubeCylCenter n i)) =
      (ENNReal.ofReal (((d : ℝ) + 2) ^ (d + 2)) * unitBallVolume d) *
        volume (parabolicDyadicCube d n i) := by
  rw [volume_parabolicCylinder _ (by positivity), volume_parabolicDyadicCube, mul_pow,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- **Krylov, Theorem 3.3.1 (Fefferman–Stein) (p. 87)**, parabolic part. "Let
`g ∈ 𝓛_{1,loc}(ℝ^{d+1})`; then `g^# ≤ N g^♯`, where the constant `N` is independent of `g`.
In particular, owing to Theorem 2.10, if `p ∈ (1,∞)`, `g ∈ 𝓛_p(ℝ^{d+1})`, [...] then
`‖g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^♯‖_{𝓛_p(ℝ^{d+1})}` [...] where `N` is independent of [...] `g`."

`g^#` is the dyadic sharp function for the parabolic dyadic cubes (Example 3.1.3). The
elliptic half is `thm_3_3_1_elliptic` and both halves together are `thm_3_3_1_full`
(`Balls.lean`). -/
theorem thm_3_3_1 (d : ℕ) :
    (∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℝ, LocallyIntegrable g volume → ∀ z,
      dyadicSharpR volume (parabolicDyadicPartition d) g z ≤ N * cylSharpR g z) ∧
    ∀ p : ℝ≥0∞, 1 < p → p ≠ ∞ → ∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℝ, MemLp g p volume →
      eLpNorm g p volume ≤ N * eLpNorm (cylSharpR g) p volume := by
  have hF := isFiltrationOfPartitions_parabolicDyadic d
  set N₁ : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 2) ^ (d + 2)) * unitBallVolume d
  have hN₁ : N₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top unitBallVolume_ne_top
  have h2N₁ : 2 * N₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hN₁
  have hpt : ∀ g : ℝ × (Fin d → ℝ) → ℝ, LocallyIntegrable g volume → ∀ z,
      dyadicSharpR volume (parabolicDyadicPartition d) g z ≤ (2 * N₁) * cylSharpR g z := by
    intro g hg z
    refine iSup_le fun n => ?_
    rw [partCell_parabolicDyadic]
    set i := pdIndex n z
    set C := parabolicDyadicCube d n i
    have hCQ := parabolicDyadicCube_subset_cylinder n i
    have hzC : z ∈ C := mem_parabolicDyadicCube_pdIndex n z
    have hC0 : volume C ≠ 0 := by
      rw [volume_parabolicDyadicCube]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hCtop : volume C ≠ ∞ := by rw [volume_parabolicDyadicCube]; exact ENNReal.ofReal_ne_top
    have hr : 0 < ((d : ℝ) + 2) * (2 : ℝ) ^ (-n) := by positivity
    have hQtop := volume_parabolicCylinder_ne_top (cubeCylCenter n i) hr
    have hCm : MeasurableSet C := hF.measurableSet n C ⟨i, rfl⟩
    have hsub : C ⊆ Icc ((i.1 : ℝ) * (4 : ℝ) ^ (-n)) (((i.1 : ℝ) + 1) * (4 : ℝ) ^ (-n)) ×ˢ
        Set.pi univ fun k =>
          Icc ((i.2 k : ℝ) * (2 : ℝ) ^ (-n)) (((i.2 k : ℝ) + 1) * (2 : ℝ) ^ (-n)) :=
      prod_mono Ico_subset_Icc_self (pi_mono fun k _ => Ico_subset_Icc_self)
    have hCint : IntegrableOn g C volume :=
      (hg.integrableOn_isCompact (isCompact_Icc.prod
        (isCompact_univ_pi fun k => isCompact_Icc))).mono_set hsub
    have hcongr : ⨍⁻ y in C, ‖g y - condAvgR volume (parabolicDyadicPartition d) g n y‖ₑ =
        ⨍⁻ y in C, ‖g y - ⨍ v in C, g v‖ₑ := by
      simp only [setLAverage_eq]
      congr 1
      refine setLIntegral_congr_fun hCm fun y hy => ?_
      rw [condAvgR, partCell_parabolicDyadic, mem_parabolicDyadicCube_iff.1 hy]
    rw [hcongr]
    calc ⨍⁻ y in C, ‖g y - ⨍ v in C, g v‖ₑ
        ≤ 2 * ⨍⁻ y in C, ‖g y - ⨍ v in parabolicCylinderL2 (((d : ℝ) + 2) * (2 : ℝ) ^ (-n))
            (cubeCylCenter n i), g v‖ₑ := setLAverage_sub_setAverage_le hC0 hCtop hCint _
      _ ≤ 2 * (N₁ * ⨍⁻ y in parabolicCylinderL2 (((d : ℝ) + 2) * (2 : ℝ) ^ (-n))
            (cubeCylCenter n i), ‖g y - ⨍ v in parabolicCylinderL2 (((d : ℝ) + 2) * (2 : ℝ) ^ (-n))
              (cubeCylCenter n i), g v‖ₑ) := by
          gcongr
          exact setLAverage_le_mul_of_subset hCQ (volume_cubeCylinder n i) hC0 hCtop hQtop _
      _ ≤ 2 * (N₁ * cylSharpR g z) := by
          gcongr
          exact setLAverage_le_cylSharp g hr (hCQ hzC)
      _ = _ := by ring
  refine ⟨⟨(2 * N₁).toNNReal, fun g hg z => ?_⟩, fun p hp hp' => ?_⟩
  · rw [ENNReal.coe_toNNReal h2N₁]
    exact hpt g hg z
  refine ⟨(ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (((2 ^ (d + 2) : ℝ≥0) : ℝ)) ^ (p.toReal - 1)) * (2 * N₁)).toNNReal, fun g hg => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2N₁)]
  calc eLpNorm g p volume
      ≤ ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
          (((2 ^ (d + 2) : ℝ≥0) : ℝ)) ^ (p.toReal - 1)) *
            eLpNorm (dyadicSharpR volume (parabolicDyadicPartition d) g) p volume :=
        hF.thm_3_2_10 hp hp' hg
    _ ≤ ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
          (((2 ^ (d + 2) : ℝ≥0) : ℝ)) ^ (p.toReal - 1)) *
            eLpNorm (fun z => (2 * N₁) * cylSharpR g z) p volume := by
        gcongr
        exact eLpNorm_mono_eNorm (hF.measurable_dyadicSharp g).aestronglyMeasurable fun z => by
          simpa using hpt g (hg.locallyIntegrable hp.le) z
    _ = _ := by rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)]; ring

end ReactionDiffusionLib.Krylov

end
