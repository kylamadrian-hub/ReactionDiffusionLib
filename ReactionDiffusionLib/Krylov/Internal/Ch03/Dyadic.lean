/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.ParabolicDyadic
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicCube
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.DyadicPartition

/-!
# Krylov, Example 3.1.2: dyadic cubes in `ℝ^d`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
p. 74: "The simplest example of a filtration of partitions in the case `Ω = ℝ^d` with Lebesgue
measure `μ` is given by dyadic cubes, that is, by `ℂ_n = {C_n(i₁, ..., i_d) : i₁, ..., i_d ∈ ℤ}`,
where `C_n(i₁, ..., i_d) = [i₁2^{−n}, (i₁ + 1)2^{−n}) × ... × [i_d2^{−n}, (i_d + 1)2^{−n})`. In
this case, to satisfy requirement (i) in Definition 1, one can take `𝕃` as the set of
continuous functions with compact support."

`ℝ^d` is `Fin d → ℝ`. For `d = 0` the space is a point of measure `1`, all cells have measure
`1`, and (i) fails; the filtration property is proved for `d ≥ 1`.

* `dyadicCube`, `dyadicPartition` (public).
* `isFiltrationOfPartitions_dyadic`: the dyadic cubes form a filtration of partitions with
  `N₀ = 2^d`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- The index of the dyadic cube of level `n` containing `x`. -/
noncomputable def dIndex (n : ℤ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun k => ⌊x k / (2 : ℝ) ^ (-n)⌋

theorem mem_dyadicCube_iff {n : ℤ} {i : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ dyadicCube d n i ↔ dIndex n x = i := by
  simp only [dyadicCube, mem_univ_pi,
    mem_Ico_mul_iff_floor (zpow_pos (by norm_num : (0 : ℝ) < 2) (-n)), dIndex, funext_iff]

theorem mem_dyadicCube_dIndex (n : ℤ) (x : Fin d → ℝ) : x ∈ dyadicCube d n (dIndex n x) :=
  mem_dyadicCube_iff.2 rfl

theorem dIndex_sub_one (n : ℤ) (x : Fin d → ℝ) :
    dIndex (n - 1) x = fun k => dIndex n x k / 2 := by
  have h2 : (2 : ℝ) ^ (-(n - 1)) = (2 : ℝ) ^ (-n) * 2 := by
    rw [neg_sub, sub_eq_neg_add, zpow_add_one₀ (by norm_num)]
  funext k
  change ⌊x k / (2 : ℝ) ^ (-(n - 1))⌋ = ⌊x k / (2 : ℝ) ^ (-n)⌋ / 2
  rw [h2, ← div_div]
  exact_mod_cast Int.floor_div_natCast (x k / (2 : ℝ) ^ (-n)) 2

theorem dIndex_corner (n : ℤ) (i : Fin d → ℤ) :
    dIndex n (fun k => (i k : ℝ) * (2 : ℝ) ^ (-n)) = i := by
  have h2 : (2 : ℝ) ^ (-n) ≠ 0 := (zpow_pos (by norm_num) _).ne'
  funext k
  change ⌊(i k : ℝ) * (2 : ℝ) ^ (-n) / (2 : ℝ) ^ (-n)⌋ = i k
  rw [mul_div_cancel_right₀ _ h2, Int.floor_intCast]

theorem volume_dyadicCube (n : ℤ) (i : Fin d → ℤ) :
    volume (dyadicCube d n i) = ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ d) := by
  rw [dyadicCube, Real.volume_pi_Ico]
  simp only [← sub_mul, add_sub_cancel_left, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

theorem volume_dyadicCube_ne_zero (n : ℤ) (i : Fin d → ℤ) : volume (dyadicCube d n i) ≠ 0 := by
  rw [volume_dyadicCube]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem volume_dyadicCube_ne_top (n : ℤ) (i : Fin d → ℤ) : volume (dyadicCube d n i) ≠ ∞ := by
  rw [volume_dyadicCube]
  exact ENNReal.ofReal_ne_top

theorem measure_dyadicCube_sub_one (n : ℤ) (i j : Fin d → ℤ) :
    volume (dyadicCube d (n - 1) j) = ((2 ^ d : ℝ≥0) : ℝ≥0∞) * volume (dyadicCube d n i) := by
  rw [volume_dyadicCube, volume_dyadicCube]
  have h2 : (2 : ℝ) ^ (-(n - 1)) = (2 : ℝ) ^ (-n) * 2 := by
    rw [neg_sub, sub_eq_neg_add, zpow_add_one₀ (by norm_num)]
  rw [h2, mul_pow, mul_comm, ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.ofReal_pow (by norm_num)]
  simp

theorem partCell_dyadic (n : ℤ) (x : Fin d → ℝ) :
    partCell (dyadicPartition d) n x = dyadicCube d n (dIndex n x) := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨j, rfl⟩, hxj⟩, hyj⟩
    rw [mem_dyadicCube_iff] at hxj
    rw [hxj]
    exact hyj
  · exact fun hy => ⟨_, ⟨mem_range_self _, mem_dyadicCube_dIndex n x⟩, hy⟩

/-- A point of `C_n(x)` differs from `x` by less than `2^{−n}` in each coordinate. -/
theorem abs_sub_lt_of_mem_dyadicCube {n : ℤ} {x y : Fin d → ℝ}
    (hy : y ∈ dyadicCube d n (dIndex n x)) : ∀ k, |y k - x k| < (2 : ℝ) ^ (-n) := by
  have hx := mem_dyadicCube_dIndex n x
  simp only [dyadicCube, mem_univ_pi, mem_Ico] at hy hx
  exact fun k => abs_sub_lt_iff.2 ⟨by nlinarith [hy k, hx k], by nlinarith [hy k, hx k]⟩

/-- `𝕃 = C_c ⊂ 𝓛₁(ℝ^d)`. -/
theorem dyadic_hLint (d : ℕ) :
    ∀ g ∈ {f : (Fin d → ℝ) → ℝ | Continuous f ∧ HasCompactSupport f}, Integrable g volume :=
  fun _g hg => hg.1.integrable_of_hasCompactSupport hg.2

/-- `𝕃 = C_c` is dense in `𝓛₁(ℝ^d)`. -/
theorem dyadic_hLdense (d : ℕ) :
    ∀ f : (Fin d → ℝ) → ℝ, Integrable f volume → ∀ δ : ℝ≥0∞, δ ≠ 0 →
      ∃ g ∈ {f : (Fin d → ℝ) → ℝ | Continuous f ∧ HasCompactSupport f},
        ∫⁻ x, ‖f x - g x‖ₑ < δ := by
  intro f hf δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδt
  · obtain ⟨g, hgc, -, hgcont, hgint⟩ :=
      hf.exists_hasCompactSupport_lintegral_sub_le one_ne_zero
    exact ⟨g, ⟨hgcont, hgc⟩, (hf.sub hgint).2⟩
  · obtain ⟨g, hgc, hle, hgcont, -⟩ :=
      hf.exists_hasCompactSupport_lintegral_sub_le (ENNReal.half_pos hδ).ne'
    exact ⟨g, ⟨hgcont, hgc⟩, hle.trans_lt (ENNReal.half_lt_self hδ hδt)⟩

/-- **Krylov, Example 3.1.2 (p. 74).** For `d ≥ 1` the dyadic cubes form a filtration of
partitions of `ℝ^d` (Lebesgue measure, `𝕃 = C_c`), with `N₀ = 2^d`. -/
theorem isFiltrationOfPartitions_dyadic (hd : 0 < d) :
    IsFiltrationOfPartitionsR volume {f | Continuous f ∧ HasCompactSupport f}
      (dyadicPartition d) (2 ^ d) where
  countable n := countable_range _
  pairwiseDisjoint n := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    refine disjoint_left.2 fun x hxi hxj => hne ?_
    simp only [id, mem_dyadicCube_iff] at hxi hxj
    rw [← hxi, ← hxj]
  exists_mem n x := ⟨_, mem_range_self (dIndex n x), mem_dyadicCube_dIndex n x⟩
  measurableSet n := by
    rintro _ ⟨i, rfl⟩
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  measure_lt_top n := by
    rintro _ ⟨i, rfl⟩
    exact (volume_dyadicCube_ne_top n i).lt_top
  integrable_of_mem := dyadic_hLint d
  dense := dyadic_hLdense d
  tendsto_iInf := by
    have heq : ∀ n : ℤ, ⨅ A ∈ dyadicPartition d n, volume A =
        ENNReal.ofReal (((2 : ℝ) ^ (-n)) ^ d) := fun n => by
      simp only [dyadicPartition, iInf_range, volume_dyadicCube, iInf_const]
    simp_rw [heq]
    exact ENNReal.tendsto_ofReal_atTop.comp
      ((tendsto_pow_atTop (by omega)).comp tendsto_two_zpow_neg_atBot)
  ae_tendsto f hf := by
    refine Eventually.of_forall fun x => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hf.1 x ε hε
    have hint : Integrable f volume := hf.1.integrable_of_hasCompactSupport hf.2
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    have hs : (2 : ℝ) ^ (-n) < δ := by
      refine lt_of_le_of_lt ?_ hN
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two (neg_le_neg hn)
    rw [partCell_dyadic]
    set A := dyadicCube d n (dIndex n x)
    have hball : ∀ y ∈ A, dist (f y) (f x) < ε := fun y hy => by
      refine hcont y ?_
      rw [dist_pi_lt_iff hδ]
      exact fun k => by rw [Real.dist_eq]; exact (abs_sub_lt_of_mem_dyadicCube hy k).trans hs
    obtain ⟨x₁, hx₁, h₁⟩ := exists_le_setAverage (volume_dyadicCube_ne_zero n _)
      (volume_dyadicCube_ne_top n _) hint.integrableOn
    obtain ⟨x₂, hx₂, h₂⟩ := exists_setAverage_le (volume_dyadicCube_ne_zero n _)
      (volume_dyadicCube_ne_top n _) hint.integrableOn
    have e₁ := hball x₁ hx₁
    have e₂ := hball x₂ hx₂
    rw [Real.dist_eq, abs_sub_lt_iff] at e₁ e₂ ⊢
    constructor <;> linarith
  exists_superset n := by
    rintro _ ⟨i, rfl⟩ -
    set x : Fin d → ℝ := fun k => (i k : ℝ) * (2 : ℝ) ^ (-n)
    refine ⟨_, mem_range_self (dIndex (n - 1) x), fun y hy => ?_⟩
    rw [mem_dyadicCube_iff] at hy ⊢
    rw [dIndex_sub_one, dIndex_sub_one, hy, dIndex_corner]
  measure_le n := by
    rintro _ ⟨i, rfl⟩ - _ ⟨j, rfl⟩ _
    rw [measure_dyadicCube_sub_one n i j]

end ReactionDiffusionLib.Krylov

end
