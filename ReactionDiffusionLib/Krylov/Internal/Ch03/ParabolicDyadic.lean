/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.Filtration
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicCube
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.ParabolicDyadicPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Krylov, Example 3.1.3: parabolic dyadic cubes

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
p. 74: "Another example, frequently used in the theory of parabolic equations, is given by
*parabolic dyadic cubes* in `Ω = ℝ^{d+1} = {(t, x) : t ∈ ℝ, x ∈ ℝ^d}`, namely,
`ℂ_n = {[i₀4^{−n}, (i₀ + 1)4^{−n}) × C_n(i₁, ..., i_d) : i₀, i₁, ..., i_d ∈ ℤ}`. Here again `μ` is
Lebesgue measure but in `ℝ^{d+1}`", where
`C_n(i₁, ..., i_d) = [i₁2^{−n}, (i₁ + 1)2^{−n}) × ... × [i_d2^{−n}, (i_d + 1)2^{−n})` (p. 74).

`ℝ^{d+1}` is `ℝ × (Fin d → ℝ)` (as in `halfSpace`). The set `𝕃` is the set of continuous
functions with compact support (as in Example 3.1.2).

* `parabolicDyadicCube`, `parabolicDyadicPartition` (public).
* `isFiltrationOfPartitions_parabolicDyadic`: the parabolic dyadic cubes form a filtration of
  partitions with `N₀ = 2^{d+2}`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- The index of the parabolic dyadic cube of level `n` containing `z`. -/
noncomputable def pdIndex (n : ℤ) (z : ℝ × (Fin d → ℝ)) : ℤ × (Fin d → ℤ) :=
  (⌊z.1 / (4 : ℝ) ^ (-n)⌋, fun k => ⌊z.2 k / (2 : ℝ) ^ (-n)⌋)

theorem mem_Ico_mul_iff_floor {a : ℤ} {s t : ℝ} (hs : 0 < s) :
    t ∈ Ico ((a : ℝ) * s) (((a : ℝ) + 1) * s) ↔ ⌊t / s⌋ = a := by
  rw [Int.floor_eq_iff, mem_Ico, le_div_iff₀ hs, div_lt_iff₀ hs]

theorem mem_parabolicDyadicCube_iff {n : ℤ} {i : ℤ × (Fin d → ℤ)} {z : ℝ × (Fin d → ℝ)} :
    z ∈ parabolicDyadicCube d n i ↔ pdIndex n z = i := by
  simp only [parabolicDyadicCube, mem_prod, mem_univ_pi,
    mem_Ico_mul_iff_floor (zpow_pos (by norm_num : (0 : ℝ) < 4) (-n)),
    mem_Ico_mul_iff_floor (zpow_pos (by norm_num : (0 : ℝ) < 2) (-n)), pdIndex, Prod.ext_iff,
    funext_iff]

theorem mem_parabolicDyadicCube_pdIndex (n : ℤ) (z : ℝ × (Fin d → ℝ)) :
    z ∈ parabolicDyadicCube d n (pdIndex n z) :=
  mem_parabolicDyadicCube_iff.2 rfl

theorem pdIndex_sub_one (n : ℤ) (z : ℝ × (Fin d → ℝ)) :
    pdIndex (n - 1) z = ((pdIndex n z).1 / 4, fun k => (pdIndex n z).2 k / 2) := by
  have h4 : (4 : ℝ) ^ (-(n - 1)) = (4 : ℝ) ^ (-n) * 4 := by
    rw [neg_sub, sub_eq_neg_add, zpow_add_one₀ (by norm_num)]
  have h2 : (2 : ℝ) ^ (-(n - 1)) = (2 : ℝ) ^ (-n) * 2 := by
    rw [neg_sub, sub_eq_neg_add, zpow_add_one₀ (by norm_num)]
  simp only [pdIndex, h4, h2, ← div_div]
  refine Prod.ext ?_ (funext fun k => ?_)
  · exact_mod_cast Int.floor_div_natCast (z.1 / (4 : ℝ) ^ (-n)) 4
  · exact_mod_cast Int.floor_div_natCast (z.2 k / (2 : ℝ) ^ (-n)) 2

theorem pdIndex_corner (n : ℤ) (i : ℤ × (Fin d → ℤ)) :
    pdIndex n (((i.1 : ℝ) * (4 : ℝ) ^ (-n)), fun k => (i.2 k : ℝ) * (2 : ℝ) ^ (-n)) = i := by
  have h4 : (4 : ℝ) ^ (-n) ≠ 0 := (zpow_pos (by norm_num) _).ne'
  have h2 : (2 : ℝ) ^ (-n) ≠ 0 := (zpow_pos (by norm_num) _).ne'
  simp only [pdIndex, mul_div_cancel_right₀ _ h4, mul_div_cancel_right₀ _ h2, Int.floor_intCast]

theorem volume_parabolicDyadicCube (n : ℤ) (i : ℤ × (Fin d → ℤ)) :
    volume (parabolicDyadicCube d n i) = ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ (d + 2)) := by
  have h4 : (4 : ℝ) ^ (-n) = ((2 : ℝ) ^ (-n)) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← zpow_natCast, ← zpow_mul, ← zpow_natCast,
      ← zpow_mul, mul_comm]
  rw [parabolicDyadicCube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    Real.volume_pi_Ico]
  simp only [← sub_mul, add_sub_cancel_left, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), h4, ← pow_add,
    add_comm]

theorem measure_parabolicDyadicCube_sub_one (n : ℤ) (i j : ℤ × (Fin d → ℤ)) :
    volume (parabolicDyadicCube d (n - 1) j) =
      ((2 ^ (d + 2) : ℝ≥0) : ℝ≥0∞) * volume (parabolicDyadicCube d n i) := by
  rw [volume_parabolicDyadicCube, volume_parabolicDyadicCube]
  have h2 : (2 : ℝ) ^ (-(n - 1)) = (2 : ℝ) ^ (-n) * 2 := by
    rw [neg_sub, sub_eq_neg_add, zpow_add_one₀ (by norm_num)]
  rw [h2, mul_pow, mul_comm, ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.ofReal_pow (by norm_num)]
  simp

theorem tendsto_two_zpow_neg_atBot : Tendsto (fun n : ℤ => (2 : ℝ) ^ (-n)) atBot atTop := by
  have hmono : Monotone fun m : ℤ => (2 : ℝ) ^ m := fun _ _ h => zpow_le_zpow_right₀ one_le_two h
  refine (tendsto_atTop_atTop_of_monotone hmono fun b => ?_).comp tendsto_neg_atBot_atTop
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact ⟨n, hn.le.trans <| by
    rw [zpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self).le⟩

theorem partCell_parabolicDyadic (n : ℤ) (z : ℝ × (Fin d → ℝ)) :
    partCell (parabolicDyadicPartition d) n z = parabolicDyadicCube d n (pdIndex n z) := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨j, rfl⟩, hzj⟩, hyj⟩
    rw [mem_parabolicDyadicCube_iff] at hzj
    rw [hzj]
    exact hyj
  · exact fun hy => ⟨_, ⟨mem_range_self _, mem_parabolicDyadicCube_pdIndex n z⟩, hy⟩

/-- A point of `C_n(z)` differs from `z` by less than `4^{−n}` in time and `2^{−n}` in space. -/
theorem abs_sub_lt_of_mem_parabolicDyadicCube {n : ℤ} {z y : ℝ × (Fin d → ℝ)}
    (hy : y ∈ parabolicDyadicCube d n (pdIndex n z)) :
    |y.1 - z.1| < (4 : ℝ) ^ (-n) ∧ ∀ k, |y.2 k - z.2 k| < (2 : ℝ) ^ (-n) := by
  have hz := mem_parabolicDyadicCube_pdIndex n z
  simp only [parabolicDyadicCube, mem_prod, mem_univ_pi, mem_Ico] at hy hz
  refine ⟨abs_sub_lt_iff.2 ⟨by nlinarith [hy.1, hz.1], by nlinarith [hy.1, hz.1]⟩,
    fun k => abs_sub_lt_iff.2 ⟨by nlinarith [hy.2 k, hz.2 k], by nlinarith [hy.2 k, hz.2 k]⟩⟩

/-- `𝕃 = C_c ⊂ 𝓛₁(ℝ^{d+1})`. -/
theorem parabolic_hLint (d : ℕ) :
    ∀ g ∈ {f : ℝ × (Fin d → ℝ) → ℝ | Continuous f ∧ HasCompactSupport f},
      Integrable g volume := fun _g hg => hg.1.integrable_of_hasCompactSupport hg.2

/-- `𝕃 = C_c` is dense in `𝓛₁(ℝ^{d+1})`. -/
theorem parabolic_hLdense (d : ℕ) :
    ∀ f : ℝ × (Fin d → ℝ) → ℝ, Integrable f volume → ∀ δ : ℝ≥0∞, δ ≠ 0 →
      ∃ g ∈ {f : ℝ × (Fin d → ℝ) → ℝ | Continuous f ∧ HasCompactSupport f},
        ∫⁻ x, ‖f x - g x‖ₑ < δ := by
  intro f hf δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδt
  · obtain ⟨g, hgc, -, hgcont, hgint⟩ :=
      hf.exists_hasCompactSupport_lintegral_sub_le one_ne_zero
    exact ⟨g, ⟨hgcont, hgc⟩, (hf.sub hgint).2⟩
  · obtain ⟨g, hgc, hle, hgcont, -⟩ :=
      hf.exists_hasCompactSupport_lintegral_sub_le (ENNReal.half_pos hδ).ne'
    exact ⟨g, ⟨hgcont, hgc⟩, hle.trans_lt (ENNReal.half_lt_self hδ hδt)⟩

/-- **Krylov, Example 3.1.3 (p. 74).** The parabolic dyadic cubes form a filtration of
partitions of `ℝ^{d+1}` (Lebesgue measure, `𝕃 = C_c`), with `N₀ = 2^{d+2}`. -/
theorem isFiltrationOfPartitions_parabolicDyadic (d : ℕ) :
    IsFiltrationOfPartitionsR volume {f | Continuous f ∧ HasCompactSupport f}
      (parabolicDyadicPartition d) (2 ^ (d + 2)) where
  countable n := countable_range _
  pairwiseDisjoint n := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    refine disjoint_left.2 fun z hzi hzj => hne ?_
    simp only [id, mem_parabolicDyadicCube_iff] at hzi hzj
    rw [← hzi, ← hzj]
  exists_mem n z := ⟨_, mem_range_self (pdIndex n z), mem_parabolicDyadicCube_pdIndex n z⟩
  measurableSet n := by
    rintro _ ⟨i, rfl⟩
    exact measurableSet_Ico.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  measure_lt_top n := by
    rintro _ ⟨i, rfl⟩
    rw [volume_parabolicDyadicCube]
    exact ENNReal.ofReal_lt_top
  tendsto_iInf := by
    have heq : ∀ n : ℤ, ⨅ A ∈ parabolicDyadicPartition d n, volume A =
        ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ (d + 2)) := fun n => by
      simp only [parabolicDyadicPartition, iInf_range, volume_parabolicDyadicCube, iInf_const]
    simp_rw [heq]
    exact ENNReal.tendsto_ofReal_atTop.comp
      ((tendsto_pow_atTop (by omega)).comp tendsto_two_zpow_neg_atBot)
  integrable_of_mem := parabolic_hLint d
  dense := parabolic_hLdense d
  ae_tendsto f hf := by
    refine Eventually.of_forall fun z => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hf.1 z ε hε
    have hint : Integrable f volume := hf.1.integrable_of_hasCompactSupport hf.2
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min hδ one_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    have hs : (2 : ℝ) ^ (-n) < min δ 1 := by
      refine lt_of_le_of_lt ?_ hN
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two (neg_le_neg hn)
    have hs0 : 0 < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
    have h4 : (4 : ℝ) ^ (-n) < δ := by
      have : (4 : ℝ) ^ (-n) = (2 : ℝ) ^ (-n) * (2 : ℝ) ^ (-n) := by
        rw [← mul_zpow]; norm_num
      rw [this]
      nlinarith [min_le_left δ 1, min_le_right δ 1]
    rw [partCell_parabolicDyadic]
    set A := parabolicDyadicCube d n (pdIndex n z)
    have hball : ∀ y ∈ A, dist (f y) (f z) < ε := fun y hy => by
      obtain ⟨ht, hx⟩ := abs_sub_lt_of_mem_parabolicDyadicCube hy
      refine hcont y ?_
      rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ]
      exact ⟨by rw [Real.dist_eq]; exact ht.trans h4, fun k => by
        rw [Real.dist_eq]; exact (hx k).trans (hs.trans_le (min_le_left _ _))⟩
    have hA0 : volume A ≠ 0 := by
      rw [volume_parabolicDyadicCube]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hAtop : volume A ≠ ∞ := by rw [volume_parabolicDyadicCube]; exact ENNReal.ofReal_ne_top
    obtain ⟨x₁, hx₁, h₁⟩ := exists_le_setAverage hA0 hAtop hint.integrableOn
    obtain ⟨x₂, hx₂, h₂⟩ := exists_setAverage_le hA0 hAtop hint.integrableOn
    have e₁ := hball x₁ hx₁
    have e₂ := hball x₂ hx₂
    rw [Real.dist_eq, abs_sub_lt_iff] at e₁ e₂ ⊢
    constructor <;> linarith
  exists_superset n := by
    rintro _ ⟨i, rfl⟩ -
    set z : ℝ × (Fin d → ℝ) := (((i.1 : ℝ) * (4 : ℝ) ^ (-n)), fun k => (i.2 k : ℝ) * (2 : ℝ) ^ (-n))
    refine ⟨_, mem_range_self (pdIndex (n - 1) z), fun y hy => ?_⟩
    rw [mem_parabolicDyadicCube_iff] at hy ⊢
    rw [pdIndex_sub_one, pdIndex_sub_one, hy, pdIndex_corner]
  measure_le n := by
    rintro _ ⟨i, rfl⟩ - _ ⟨j, rfl⟩ _
    rw [measure_parabolicDyadicCube_sub_one n i j]

end ReactionDiffusionLib.Krylov

end
