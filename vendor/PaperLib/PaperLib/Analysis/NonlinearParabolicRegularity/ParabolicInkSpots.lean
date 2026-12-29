/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parabolic Dyadic Cubes and Ink-Spots Lemma

This module develops the 1D interval stacking lemma, Euclidean parabolic dyadic cubes, and the
Krylov–Safonov parabolic ink-spots measure growth step (`TauCeti.PDE.parabolic_ink_spots_step`).

## Main declarations

* `TauCeti.PDE.volume_iUnion_leftExtend_Ico_le`: countable 1D stacking lemma — extending every
  interval `[c_i, b_i)` leftward by `γ (b_i - c_i)` multiplies the measure of the union by at most
  `1 + γ`.
* `TauCeti.PDE.parabolic_ink_spots_step`: one step of the parabolic ink-spots lemma on a tall
  parabolic dyadic stack `D_T = eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + N_t * 4^k₀)`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Function MeasureTheory Metric Set Topology
open scoped ENNReal

variable {n : ℕ}

/-! ### 1D interval merging and stacking lemma -/

section Stacking1D

/-- Insert a nonempty interval `[c, b)` into a list of strictly separated nonempty intervals,
merging overlapping or adjacent intervals. -/
private def insertIco (c b : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(c, b)]
  | (x, y) :: rest =>
    if b < x then (c, b) :: (x, y) :: rest
    else if y < c then (x, y) :: insertIco c b rest
    else insertIco (min c x) (max b y) rest

private lemma insertIco_lt {c b : ℝ} (hcb : c < b) :
    ∀ {r : List (ℝ × ℝ)}, (∀ p ∈ r, p.1 < p.2) → ∀ p ∈ insertIco c b r, p.1 < p.2
  | [], _, p, hp => by
    simp only [insertIco, List.mem_singleton] at hp; exact hp ▸ hcb
  | (x, y) :: rest, hr, p, hp => by
    have hxy : x < y := hr (x, y) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 < q.2 := fun q hq ↦ hr q (List.mem_cons_of_mem _ hq)
    dsimp only [insertIco] at hp
    split_ifs at hp with h1 h2
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hcb
      · exact hr p hp'
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hxy
      · exact insertIco_lt hcb hrest p hp'
    · exact insertIco_lt (lt_of_le_of_lt (min_le_left c x) (lt_of_lt_of_le hcb (le_max_left b y)))
        hrest p hp

private lemma insertIco_gt_left {a c b : ℝ} :
    ∀ {r : List (ℝ × ℝ)}, a < c → (∀ p ∈ r, a < p.1) → ∀ p ∈ insertIco c b r, a < p.1
  | [], hac, _, p, hp => by
    simp only [insertIco, List.mem_singleton] at hp; exact hp ▸ hac
  | (x, y) :: rest, hac, hr, p, hp => by
    have hax : a < x := hr (x, y) List.mem_cons_self
    have hrest : ∀ q ∈ rest, a < q.1 := fun q hq ↦ hr q (List.mem_cons_of_mem _ hq)
    dsimp only [insertIco] at hp
    split_ifs at hp with h1 h2
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hac
      · exact hr p hp'
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hax
      · exact insertIco_gt_left hac hrest p hp'
    · exact insertIco_gt_left (lt_min hac hax) hrest p hp

private lemma insertIco_pairwise {c b : ℝ} (hcb : c < b) :
    ∀ {r : List (ℝ × ℝ)}, (∀ p ∈ r, p.1 < p.2) → r.Pairwise (fun p q ↦ p.2 < q.1) →
      (insertIco c b r).Pairwise (fun p q ↦ p.2 < q.1)
  | [], _, _ => List.pairwise_singleton _ _
  | (x, y) :: rest, hr, hpw => by
    have hxy : x < y := hr (x, y) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 < q.2 := fun q hq ↦ hr q (List.mem_cons_of_mem _ hq)
    obtain ⟨hy_lt, hpw_rest⟩ := List.pairwise_cons.mp hpw
    dsimp only [insertIco]
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, hpw⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h1
      · exact h1.trans (hxy.trans (hy_lt q hq'))
    · refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, insertIco_pairwise hcb hrest hpw_rest⟩
      exact insertIco_gt_left h2 hy_lt q hq
    · exact insertIco_pairwise
        (lt_of_le_of_lt (min_le_left c x) (lt_of_lt_of_le hcb (le_max_left b y))) hrest hpw_rest

private lemma Ico_union_Ico_of_overlap {c b x y : ℝ}
    (h1 : x ≤ b) (h2 : c ≤ y) : Ico c b ∪ Ico x y = Ico (min c x) (max b y) := by
  ext t
  simp only [mem_union, mem_Ico, min_le_iff, lt_max_iff]
  constructor
  · rintro (⟨hct, htb⟩ | ⟨hxt, hty⟩)
    · exact ⟨Or.inl hct, Or.inl htb⟩
    · exact ⟨Or.inr hxt, Or.inr hty⟩
  · rintro ⟨hct | hxt, htb | hty⟩
    · exact Or.inl ⟨hct, htb⟩
    · by_cases h : t < b
      · exact Or.inl ⟨hct, h⟩
      · exact Or.inr ⟨h1.trans (not_lt.mp h), hty⟩
    · by_cases h : t < y
      · exact Or.inr ⟨hxt, h⟩
      · exact Or.inl ⟨h2.trans (not_lt.mp h), htb⟩
    · exact Or.inr ⟨hxt, hty⟩

private lemma insertIco_iUnion {c b : ℝ} (hcb : c < b) :
    ∀ {r : List (ℝ × ℝ)}, (∀ p ∈ r, p.1 < p.2) →
      (⋃ p ∈ insertIco c b r, Ico p.1 p.2) = Ico c b ∪ ⋃ p ∈ r, Ico p.1 p.2
  | [], _ => by simp [insertIco]
  | (x, y) :: rest, hr => by
    have hrest : ∀ q ∈ rest, q.1 < q.2 := fun q hq ↦ hr q (List.mem_cons_of_mem _ hq)
    dsimp only [insertIco]
    split_ifs with h1 h2
    · simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
    · simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
      rw [insertIco_iUnion hcb hrest, union_left_comm]
    · have hmin : min c x < max b y :=
        lt_of_le_of_lt (min_le_left c x) (lt_of_lt_of_le hcb (le_max_left b y))
      rw [insertIco_iUnion hmin hrest,
        ← Ico_union_Ico_of_overlap (not_lt.mp h1) (not_lt.mp h2)]
      simp only [List.mem_cons, iUnion_iUnion_eq_or_left, union_assoc]

private lemma exists_strictlySeparated_Ico_union (l : List (ℝ × ℝ))
    (hl : ∀ p ∈ l, p.1 < p.2) :
    ∃ r : List (ℝ × ℝ),
      (∀ p ∈ r, p.1 < p.2) ∧
      r.Pairwise (fun p q ↦ p.2 < q.1) ∧
      (⋃ p ∈ r, Ico p.1 p.2) = ⋃ p ∈ l, Ico p.1 p.2 := by
  induction l with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
  | cons hd tl ih =>
    have hhd : hd.1 < hd.2 := hl hd List.mem_cons_self
    obtain ⟨r, hr_lt, hr_pw, hr_eq⟩ := ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
    refine ⟨insertIco hd.1 hd.2 r, insertIco_lt hhd hr_lt, insertIco_pairwise hhd hr_lt hr_pw, ?_⟩
    rw [insertIco_iUnion hhd hr_lt, hr_eq]
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]

private lemma exists_mem_of_Ico_subset_strictlySeparated {r : List (ℝ × ℝ)}
    (hr_lt : ∀ p ∈ r, p.1 < p.2) (hr_pw : r.Pairwise (fun p q ↦ p.2 < q.1))
    {c b : ℝ} (hcb : c < b) (hsub : Ico c b ⊆ ⋃ p ∈ r, Ico p.1 p.2) :
    ∃ p ∈ r, p.1 ≤ c ∧ b ≤ p.2 := by
  have hc_mem : c ∈ ⋃ p ∈ r, Ico p.1 p.2 := hsub ⟨le_rfl, hcb⟩
  simp only [mem_iUnion, mem_Ico] at hc_mem
  obtain ⟨p, hp_mem, hp1, hp2⟩ := hc_mem
  refine ⟨p, hp_mem, hp1, ?_⟩
  by_contra hnot
  have hlt : p.2 < b := lt_of_not_ge hnot
  have hp2_mem : p.2 ∈ ⋃ q ∈ r, Ico q.1 q.2 := hsub ⟨hp2.le, hlt⟩
  simp only [mem_iUnion, mem_Ico] at hp2_mem
  obtain ⟨q, hq_mem, hq1, hq2⟩ := hp2_mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_mem
  rw [List.pairwise_iff_getElem] at hr_pw
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact not_lt.mpr hq1 (hr_pw i j hi hj hij)
  · exact lt_irrefl _ hq2
  · have hqp : r[j].2 < r[i].1 := hr_pw j i hj hi hji
    have hlt_i : r[i].1 < r[i].2 := hr_lt _ (List.getElem_mem hi)
    linarith

private lemma measurableSet_biUnion_Ico :
    ∀ s : List (ℝ × ℝ), MeasurableSet (⋃ p ∈ s, Ico p.1 p.2)
  | [] => by simp
  | p :: s => by
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
    exact measurableSet_Ico.union (measurableSet_biUnion_Ico s)

private lemma volume_iUnion_strictlySeparated :
    ∀ {r : List (ℝ × ℝ)}, (∀ p ∈ r, p.1 < p.2) → r.Pairwise (fun p q ↦ p.2 < q.1) →
      volume (⋃ p ∈ r, Ico p.1 p.2) = (r.map fun p ↦ ENNReal.ofReal (p.2 - p.1)).sum
  | [], _, _ => by simp
  | (x, y) :: rest, hr_lt, hr_pw => by
    obtain ⟨hy_lt, hpw_rest⟩ := List.pairwise_cons.mp hr_pw
    have hrest_lt : ∀ q ∈ rest, q.1 < q.2 := fun q hq ↦ hr_lt q (List.mem_cons_of_mem _ hq)
    have hdisj : Disjoint (Ico x y) (⋃ p ∈ rest, Ico p.1 p.2) := by
      rw [Set.disjoint_left]
      intro t ht ht_u
      simp only [mem_iUnion, mem_Ico] at ht_u
      obtain ⟨p, hp, hp1, _⟩ := ht_u
      linarith [ht.2, hy_lt p hp]
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left, List.map_cons, List.sum_cons]
    rw [measure_union hdisj (measurableSet_biUnion_Ico rest), Real.volume_Ico,
      volume_iUnion_strictlySeparated hrest_lt hpw_rest]

private lemma volume_iUnion_leftExtend_Ico_list_le (l : List (ℝ × ℝ))
    (hl : ∀ p ∈ l, p.1 < p.2) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume (⋃ p ∈ l, Ico (p.1 - γ * (p.2 - p.1)) p.2) ≤
      ENNReal.ofReal (1 + γ) * volume (⋃ p ∈ l, Ico p.1 p.2) := by
  obtain ⟨r, hr_lt, hr_pw, hr_eq⟩ := exists_strictlySeparated_Ico_union l hl
  have hsub : (⋃ p ∈ l, Ico (p.1 - γ * (p.2 - p.1)) p.2) ⊆
      ⋃ q ∈ r, Ico (q.1 - γ * (q.2 - q.1)) q.2 := by
    intro t ht
    simp only [mem_iUnion] at ht ⊢
    obtain ⟨p, hp, htp⟩ := ht
    have hp_sub : Ico p.1 p.2 ⊆ ⋃ q ∈ r, Ico q.1 q.2 := by
      rw [hr_eq]; exact subset_iUnion₂_of_subset p hp Subset.rfl
    obtain ⟨q, hq, hq1, hq2⟩ :=
      exists_mem_of_Ico_subset_strictlySeparated hr_lt hr_pw (hl p hp) hp_sub
    refine ⟨q, hq, ?_, lt_of_lt_of_le htp.2 hq2⟩
    have hdiff : p.2 - p.1 ≤ q.2 - q.1 := by linarith
    have hmul : γ * (p.2 - p.1) ≤ γ * (q.2 - q.1) := mul_le_mul_of_nonneg_left hdiff hγ
    linarith [htp.1]
  have hsum_le : ∀ s : List (ℝ × ℝ),
      volume (⋃ q ∈ s, Ico (q.1 - γ * (q.2 - q.1)) q.2) ≤
        (s.map fun q ↦ ENNReal.ofReal (1 + γ) * ENNReal.ofReal (q.2 - q.1)).sum := by
    intro s
    induction s with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.mem_cons, iUnion_iUnion_eq_or_left, List.map_cons, List.sum_cons]
      refine (measure_union_le _ _).trans (add_le_add ?_ ih)
      rw [Real.volume_Ico]
      by_cases hle : hd.1 ≤ hd.2
      · rw [← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_; ring_nf; linarith
      · have h1 : hd.2 - hd.1 ≤ 0 := by linarith
        have h2 : hd.2 - (hd.1 - γ * (hd.2 - hd.1)) ≤ 0 := by nlinarith
        rw [ENNReal.ofReal_of_nonpos h2, ENNReal.ofReal_of_nonpos h1, mul_zero]
  have hmap_mul : ∀ s : List (ℝ × ℝ),
      (s.map fun q ↦ ENNReal.ofReal (1 + γ) * ENNReal.ofReal (q.2 - q.1)).sum =
        ENNReal.ofReal (1 + γ) * (s.map fun q ↦ ENNReal.ofReal (q.2 - q.1)).sum := by
    intro s
    induction s with
    | nil => simp
    | cons hd tl ih => simp [ih, mul_add]
  calc volume (⋃ p ∈ l, Ico (p.1 - γ * (p.2 - p.1)) p.2)
      ≤ volume (⋃ q ∈ r, Ico (q.1 - γ * (q.2 - q.1)) q.2) := measure_mono hsub
    _ ≤ (r.map fun q ↦ ENNReal.ofReal (1 + γ) * ENNReal.ofReal (q.2 - q.1)).sum := hsum_le r
    _ = ENNReal.ofReal (1 + γ) * (r.map fun q ↦ ENNReal.ofReal (q.2 - q.1)).sum := hmap_mul r
    _ = ENNReal.ofReal (1 + γ) * volume (⋃ q ∈ r, Ico q.1 q.2) := by
          rw [volume_iUnion_strictlySeparated hr_lt hr_pw]
    _ = ENNReal.ofReal (1 + γ) * volume (⋃ p ∈ l, Ico p.1 p.2) := by rw [hr_eq]

/-- **1D Stacking Lemma (countable form)**: for any countable family of nonempty half-open
intervals `[c_i, b_i)` and any `γ ≥ 0`, extending every interval leftward by `γ (b_i - c_i)`
multiplies the Lebesgue measure of the union by at most `1 + γ`. -/
theorem volume_iUnion_leftExtend_Ico_le {ι : Type*} [Countable ι]
    {c b : ι → ℝ} (hcb : ∀ i, c i < b i) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume (⋃ i, Ico (c i - γ * (b i - c i)) (b i)) ≤
      ENNReal.ofReal (1 + γ) * volume (⋃ i, Ico (c i) (b i)) := by
  by_cases hne : Nonempty ι
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    let U : ℕ → Set ℝ := fun N ↦
      ⋃ k ∈ List.range N, Ico (c (f k) - γ * (b (f k) - c (f k))) (b (f k))
    have hmono : Monotone U := fun N₁ N₂ hN t ht ↦ by
      simp only [U, mem_iUnion, List.mem_range] at ht ⊢
      obtain ⟨k, hk, htk⟩ := ht
      exact ⟨k, lt_of_lt_of_le hk hN, htk⟩
    have hunion : (⋃ i, Ico (c i - γ * (b i - c i)) (b i)) = ⋃ N, U N := by
      ext t
      simp only [U, mem_iUnion, List.mem_range]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨k, rfl⟩ := hf i
        exact ⟨k + 1, k, Nat.lt_succ_self k, hi⟩
      · rintro ⟨_, k, _, hk⟩
        exact ⟨f k, hk⟩
    rw [hunion, hmono.measure_iUnion]
    refine iSup_le fun N ↦ ?_
    let l : List (ℝ × ℝ) := (List.range N).map fun k ↦ (c (f k), b (f k))
    have hl : ∀ p ∈ l, p.1 < p.2 := by
      intro p hp
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      exact hcb (f k)
    have hU_eq : U N = ⋃ p ∈ l, Ico (p.1 - γ * (p.2 - p.1)) p.2 := by
      ext t; simp [U, l]
    have hF_sub : (⋃ p ∈ l, Ico p.1 p.2) ⊆ ⋃ i, Ico (c i) (b i) := by
      intro t ht
      simp only [l, List.mem_map, mem_iUnion] at ht ⊢
      obtain ⟨_, ⟨k, _, rfl⟩, htk⟩ := ht
      exact ⟨f k, htk⟩
    rw [hU_eq]
    exact (volume_iUnion_leftExtend_Ico_list_le l hl hγ).trans
      (mul_le_mul_of_nonneg_left (measure_mono hF_sub) zero_le)
  · have hempty : ∀ i : ι, False := fun i ↦ hne ⟨i⟩
    simp [iUnion_eq_empty.mpr fun i ↦ (hempty i).elim]

end Stacking1D

/-! ### Parabolic dyadic cubes in Euclidean space-time -/

section ParabolicDyadicCubes

/-- Euclidean dyadic cube of level `k` and index `m` in `EuclideanSpace ℝ (Fin n)`. -/
def eCube (k : ℤ) (m : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' dyadicCube k m

/-- Center of the Euclidean dyadic cube `eCube k m`. -/
def eCenter (k : ℤ) (m : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k

/-- Parabolic 4-adic time interval of level `k`, index `j`, shifted by `t₀`. -/
def pTime (t₀ : ℝ) (k j : ℤ) : Set ℝ :=
  Ico (t₀ + (j : ℝ) * (4 : ℝ) ^ k) (t₀ + ((j + 1 : ℤ) : ℝ) * (4 : ℝ) ^ k)

/-- Parabolic dyadic cube of level `k`, spatial index `m`, and time index `j`. -/
def pCube (t₀ : ℝ) (k : ℤ) (m : Fin n → ℤ) (j : ℤ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  eCube k m ×ˢ pTime t₀ k j

/-- Parent key `(k + 1, m / 2, j / 4)` of a parabolic dyadic cube key `(k, m, j)`. -/
private def pParent (p : ℤ × (Fin n → ℤ) × ℤ) : ℤ × (Fin n → ℤ) × ℤ :=
  (p.1 + 1, fun i ↦ p.2.1 i / 2, p.2.2 / 4)

lemma four_zpow_eq_two_zpow_sq (k : ℤ) : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
  rw [h4, ← zpow_mul, mul_comm, zpow_mul]
  norm_cast

lemma measurableSet_eCube (k : ℤ) (m : Fin n → ℤ) : MeasurableSet (eCube k m) :=
  (measurableSet_dyadicCube k m).preimage (PiLp.continuous_ofLp 2 _).measurable

lemma volume_eCube (k : ℤ) (m : Fin n → ℤ) :
    volume (eCube k m) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ n) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin n)
  rw [eCube, hmp.measure_preimage (measurableSet_dyadicCube k m).nullMeasurableSet,
    volume_dyadicCube, Fintype.card_fin]

@[simp]
lemma eCenter_apply (k : ℤ) (m : Fin n → ℤ) (i : Fin n) :
    eCenter k m i = ((m i : ℝ) + 2⁻¹) * 2 ^ k := rfl

@[simp]
lemma eCenter_mem_eCube (k : ℤ) (m : Fin n → ℤ) : eCenter k m ∈ eCube k m :=
  centre_mem_dyadicCube k m

private lemma eCube_nonempty (k : ℤ) (m : Fin n → ℤ) : (eCube k m).Nonempty :=
  ⟨eCenter k m, eCenter_mem_eCube k m⟩

lemma ball_subset_eCube (k : ℤ) (m : Fin n → ℤ) :
    ball (eCenter k m) ((2 : ℝ) ^ k / 2) ⊆ eCube k m := fun x hx ↦
  toLp_preimage_ball_subset_dyadicCube k m (by simpa [eCenter] using hx)

lemma dist_lt_of_mem_eCube (hn : 0 < n) {k : ℤ} {m : Fin n → ℤ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ eCube k m) (hy : y ∈ eCube k m) :
    dist x y < (2 : ℝ) ^ k * √(n : ℝ) := by
  cases n with
  | zero => omega
  | succ m => simpa [Fintype.card_fin] using dist_toLp_lt_of_mem_dyadicCube hx hy

lemma eCube_subset_parent (k : ℤ) (m : Fin n → ℤ) :
    eCube k m ⊆ eCube (k + 1) (fun i ↦ m i / 2) := by
  intro x hx
  have h1 : dyadicIndex k (WithLp.ofLp x) = m := mem_dyadicCube.mp hx
  exact mem_dyadicCube.mpr (by rw [dyadicIndex_add_one, h1])

private lemma eCube_subset_or_disjoint {k k' : ℤ} (hkk' : k ≤ k') (m m' : Fin n → ℤ) :
    eCube k m ⊆ eCube k' m' ∨ Disjoint (eCube k m) (eCube k' m') := by
  rcases dyadicCube_subset_or_disjoint hkk' m m' with hsub | hdisj
  · exact Or.inl (preimage_mono hsub)
  · exact Or.inr (hdisj.preimage _)

lemma disjoint_eCube {k : ℤ} {m m' : Fin n → ℤ} (hne : m ≠ m') :
    Disjoint (eCube k m) (eCube k m') :=
  (TauCeti.disjoint_dyadicCube.mpr hne).preimage _

lemma pTime_nonempty (t₀ : ℝ) (k j : ℤ) : (pTime t₀ k j).Nonempty := by
  refine ⟨t₀ + (j : ℝ) * (4 : ℝ) ^ k, le_rfl, ?_⟩
  have h4 : (0 : ℝ) < (4 : ℝ) ^ k := zpow_pos (by norm_num) k
  push_cast; nlinarith

private lemma volume_pTime (t₀ : ℝ) (k j : ℤ) :
    volume (pTime t₀ k j) = ENNReal.ofReal ((4 : ℝ) ^ k) := by
  rw [pTime, Real.volume_Ico]
  congr 1; push_cast; ring

lemma pTime_index_eq {t₀ t : ℝ} {k j : ℤ} :
    t ∈ pTime t₀ k j ↔ ⌊(t - t₀) / (4 : ℝ) ^ k⌋ = j := by
  have h4 : (0 : ℝ) < (4 : ℝ) ^ k := zpow_pos (by norm_num) k
  simp only [pTime, mem_Ico, Int.floor_eq_iff, le_div_iff₀ h4, div_lt_iff₀ h4]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma pTime_subset_parent (t₀ : ℝ) (k j : ℤ) :
    pTime t₀ k j ⊆ pTime t₀ (k + 1) (j / 4) := by
  intro t ht
  rw [pTime_index_eq] at ht ⊢
  rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0), ← div_div, ← ht]
  exact_mod_cast Int.floor_div_natCast ((t - t₀) / (4 : ℝ) ^ k) 4

private lemma pTime_subset_or_disjoint {t₀ : ℝ} {k k' : ℤ} (hkk' : k ≤ k') (j j' : ℤ) :
    pTime t₀ k j ⊆ pTime t₀ k' j' ∨ Disjoint (pTime t₀ k j) (pTime t₀ k' j') := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨t, ht, ht'⟩
  have hstep : ∀ d : ℤ, k ≤ d → ∀ s ∈ pTime t₀ k j,
      ⌊(s - t₀) / (4 : ℝ) ^ d⌋ = ⌊(t - t₀) / (4 : ℝ) ^ d⌋ := by
    intro d hkd
    induction d, hkd using Int.leInduction with
    | base =>
      intro s hs
      rw [pTime_index_eq.mp hs, pTime_index_eq.mp ht]
    | succ d _ ih =>
      intro s hs
      have h1 : ⌊(s - t₀) / (4 : ℝ) ^ (d + 1)⌋ = ⌊(s - t₀) / (4 : ℝ) ^ d⌋ / 4 := by
        rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0), ← div_div]
        exact_mod_cast Int.floor_div_natCast ((s - t₀) / (4 : ℝ) ^ d) 4
      have h2 : ⌊(t - t₀) / (4 : ℝ) ^ (d + 1)⌋ = ⌊(t - t₀) / (4 : ℝ) ^ d⌋ / 4 := by
        rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0), ← div_div]
        exact_mod_cast Int.floor_div_natCast ((t - t₀) / (4 : ℝ) ^ d) 4
      rw [h1, h2, ih s hs]
  intro s hs
  rw [pTime_index_eq, hstep k' hkk' s hs, pTime_index_eq.mp ht']

private lemma disjoint_pTime {t₀ : ℝ} {k j j' : ℤ} (hne : j ≠ j') :
    Disjoint (pTime t₀ k j) (pTime t₀ k j') := by
  rw [Set.disjoint_left]
  intro t ht ht'
  exact hne ((pTime_index_eq.mp ht).symm.trans (pTime_index_eq.mp ht'))

lemma pCube_nonempty (t₀ : ℝ) (k : ℤ) (m : Fin n → ℤ) (j : ℤ) :
    (pCube t₀ k m j).Nonempty :=
  (eCube_nonempty k m).prod (pTime_nonempty t₀ k j)

private lemma measurableSet_pCube (t₀ : ℝ) (k : ℤ) (m : Fin n → ℤ) (j : ℤ) :
    MeasurableSet (pCube t₀ k m j) :=
  (measurableSet_eCube k m).prod measurableSet_Ico

lemma volume_pCube (t₀ : ℝ) (k : ℤ) (m : Fin n → ℤ) (j : ℤ) :
    volume (pCube t₀ k m j) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ n * (4 : ℝ) ^ k) := by
  rw [pCube, Measure.volume_eq_prod, Measure.prod_prod, volume_eCube, volume_pTime,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma volume_pCube_pos (t₀ : ℝ) (k : ℤ) (m : Fin n → ℤ) (j : ℤ) :
    0 < volume (pCube t₀ k m j) := by
  rw [volume_pCube]
  exact ENNReal.ofReal_pos.mpr (mul_pos (pow_pos (zpow_pos two_pos k) n) (zpow_pos (by norm_num) k))

private lemma pCube_subset_parent (t₀ : ℝ) (p : ℤ × (Fin n → ℤ) × ℤ) :
    pCube t₀ p.1 p.2.1 p.2.2 ⊆ pCube t₀ (pParent p).1 (pParent p).2.1 (pParent p).2.2 :=
  prod_mono (eCube_subset_parent p.1 p.2.1) (pTime_subset_parent t₀ p.1 p.2.2)

private lemma pCube_subset_or_disjoint {t₀ : ℝ} {k k' : ℤ} (hkk' : k ≤ k')
    (m m' : Fin n → ℤ) (j j' : ℤ) :
    pCube t₀ k m j ⊆ pCube t₀ k' m' j' ∨ Disjoint (pCube t₀ k m j) (pCube t₀ k' m' j') := by
  rcases eCube_subset_or_disjoint hkk' m m' with hsp | hsp_d
  · rcases pTime_subset_or_disjoint (t₀ := t₀) hkk' j j' with ht | ht_d
    · exact Or.inl (prod_mono hsp ht)
    · exact Or.inr (Disjoint.set_prod_right ht_d _ _)
  · exact Or.inr (Disjoint.set_prod_left hsp_d _ _)

private lemma disjoint_pCube {t₀ : ℝ} {k : ℤ} {m m' : Fin n → ℤ} {j j' : ℤ}
    (hne : (m, j) ≠ (m', j')) : Disjoint (pCube t₀ k m j) (pCube t₀ k m' j') := by
  by_cases hm : m = m'
  · subst hm
    exact Disjoint.set_prod_right (disjoint_pTime fun hj ↦ hne (Prod.ext rfl hj)) _ _
  · exact Disjoint.set_prod_left (disjoint_eCube hm) _ _

/-- Maximal parabolic dyadic cubes in a level-bounded family form a pairwise disjoint subfamily
containing every cube of the family. -/
private lemma exists_subset_pairwiseDisjoint_forall_pCube_subset {t₀ : ℝ}
    {T : Set (ℤ × (Fin n → ℤ) × ℤ)} {N : ℤ} (hT : ∀ p ∈ T, p.1 ≤ N) :
    ∃ T' ⊆ T, T'.PairwiseDisjoint (fun p ↦ pCube t₀ p.1 p.2.1 p.2.2) ∧
      ∀ p ∈ T, ∃ p' ∈ T', pCube t₀ p.1 p.2.1 p.2.2 ⊆ pCube t₀ p'.1 p'.2.1 p'.2.2 := by
  let Q : ℤ × (Fin n → ℤ) × ℤ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun p ↦ pCube t₀ p.1 p.2.1 p.2.2
  let T' : Set (ℤ × (Fin n → ℤ) × ℤ) := {p ∈ T | ∀ q ∈ T, Q p ⊆ Q q → q.1 ≤ p.1}
  refine ⟨T', sep_subset _ _, ?_, fun p hp ↦ ?_⟩
  · have key : ∀ p ∈ T', ∀ q ∈ T, p.1 ≤ q.1 → p ≠ q → Disjoint (Q p) (Q q) := by
      intro p hp q hq hle hne
      refine (pCube_subset_or_disjoint hle p.2.1 q.2.1 p.2.2 q.2.2).resolve_left fun hsub ↦ hne ?_
      have heq : p.1 = q.1 := le_antisymm hle (hp.2 q hq hsub)
      have hdisj_iff : (p.2.1, p.2.2) = (q.2.1, q.2.2) := by
        by_contra hne2
        have hd : Disjoint (pCube t₀ q.1 p.2.1 p.2.2) (pCube t₀ q.1 q.2.1 q.2.2) :=
          disjoint_pCube hne2
        have hsub' : pCube t₀ q.1 p.2.1 p.2.2 ⊆ pCube t₀ q.1 q.2.1 q.2.2 := heq ▸ hsub
        exact (pCube_nonempty t₀ q.1 p.2.1 p.2.2).ne_empty (hd.eq_bot_of_le hsub')
      exact Prod.ext heq hdisj_iff
    intro p hp q hq hne
    rcases le_total p.1 q.1 with h | h
    · exact key p hp q hq.1 h hne
    · exact (key q hq p hp.1 h hne.symm).symm
  · obtain ⟨k_max, ⟨p₀, hp₀T, rfl, hp₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun k ↦ ∃ q ∈ T, q.1 = k ∧ Q p ⊆ Q q)
      ⟨N, fun k ⟨q, hq, hqk, _⟩ ↦ hqk ▸ hT q hq⟩ ⟨p.1, p, hp, rfl, subset_rfl⟩
    exact ⟨p₀, ⟨hp₀T, fun q hq hsub ↦ hmax _ ⟨q, hq, rfl, hp₀.trans hsub⟩⟩, hp₀⟩

/-- Every point of `U ∩ D_T` (for open `U` and tall stack `D_T`) belongs to a parabolic dyadic cube
of level `≤ k₀` entirely contained in `U ∩ D_T`. -/
private lemma exists_pCube_subset_of_isOpen (hn : 0 < n) {t₀ : ℝ} {k₀ : ℤ} {m₀ : Fin n → ℤ}
    {N_t : ℕ} {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hzU : z ∈ U) (hzD : z ∈ eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀)) :
    ∃ p : ℤ × (Fin n → ℤ) × ℤ,
      p.1 ≤ k₀ ∧ z ∈ pCube t₀ p.1 p.2.1 p.2.2 ∧
        pCube t₀ p.1 p.2.1 p.2.2 ⊆ U ∩ (eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀)) := by
  obtain ⟨ρ, hρ, hball_sub⟩ := Metric.isOpen_iff.mp hU z hzU
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨K_nat, hK⟩ := exists_nat_gt (max (√(n : ℝ) / ρ) (1 / ρ))
  let k : ℤ := min k₀ (-(K_nat : ℤ) - 1)
  have hk_le : k ≤ k₀ := min_le_left _ _
  have hk_neg : (K_nat : ℤ) + 1 ≤ -k := by
    have : k ≤ -(K_nat : ℤ) - 1 := min_le_right _ _
    omega
  have h2k_lt : (2 : ℝ) ^ k < (1 / ((K_nat : ℝ) + 1)) := by
    have hpow : ((K_nat : ℝ) + 1) < (2 : ℝ) ^ (-k).toNat := by
      have h1 : (K_nat : ℕ) + 1 ≤ (-k).toNat := by omega
      have h2 : ((K_nat : ℕ) + 1 : ℝ) < (2 : ℝ) ^ ((K_nat : ℕ) + 1) := by
        exact_mod_cast Nat.lt_two_pow_self (n := K_nat + 1)
      have h3 : (2 : ℝ) ^ ((K_nat : ℕ) + 1) ≤ (2 : ℝ) ^ (-k).toNat :=
        pow_le_pow_right₀ one_le_two h1
      linarith
    have h2k_eq : (2 : ℝ) ^ k = ((2 : ℝ) ^ (-k).toNat)⁻¹ := by
      have hnn : 0 ≤ -k := by omega
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_neg, inv_inv]
    rw [h2k_eq, one_div]
    exact inv_strictAnti₀ (by positivity) hpow
  have h2k_sp : (2 : ℝ) ^ k * √(n : ℝ) < ρ := by
    have h1 : √(n : ℝ) / ρ < (K_nat : ℝ) + 1 :=
      lt_of_le_of_lt (le_max_left _ _) (hK.trans (lt_add_one _))
    have h2 : (1 / ((K_nat : ℝ) + 1)) * √(n : ℝ) < ρ := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity), ← div_lt_iff₀ hρ]
      exact h1
    exact (mul_lt_mul_of_pos_right h2k_lt hsqrt_pos).trans h2
  have h4k_lt : (4 : ℝ) ^ k < ρ := by
    rw [four_zpow_eq_two_zpow_sq]
    have h2k_le1 : (2 : ℝ) ^ k ≤ 1 := by
      have h1 : (1 : ℝ) / ((K_nat : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact h2k_lt.le.trans h1
    have h2k_lt_ρ : (2 : ℝ) ^ k < ρ := by
      have h1 : 1 / ρ < (K_nat : ℝ) + 1 :=
        lt_of_le_of_lt (le_max_right _ _) (hK.trans (lt_add_one _))
      have h2 : 1 / ((K_nat : ℝ) + 1) < ρ := by
        rw [one_div, inv_lt_comm₀ (by positivity) hρ]; simpa [one_div] using h1
      exact h2k_lt.trans h2
    calc ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k * (2 : ℝ) ^ k := sq _
      _ ≤ 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h2k_le1 (zpow_nonneg two_pos.le k)
      _ = (2 : ℝ) ^ k := one_mul _
      _ < ρ := h2k_lt_ρ
  let m : Fin n → ℤ := dyadicIndex k (WithLp.ofLp z.1)
  let j : ℤ := ⌊(z.2 - t₀) / (4 : ℝ) ^ k⌋
  have hz_mem : z ∈ pCube t₀ k m j := ⟨mem_dyadicCube_dyadicIndex k _, pTime_index_eq.mpr rfl⟩
  have hQ_sub_D : pCube t₀ k m j ⊆ eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀) := by
    have hsp : eCube k m ⊆ eCube k₀ m₀ :=
      (eCube_subset_or_disjoint hk_le m m₀).resolve_right
        (Set.not_disjoint_iff.mpr ⟨z.1, hz_mem.1, hzD.1⟩)
    let j₀ : ℤ := ⌊(z.2 - t₀) / (4 : ℝ) ^ k₀⌋
    have hz_j0 : z.2 ∈ pTime t₀ k₀ j₀ := pTime_index_eq.mpr rfl
    have ht_sub : pTime t₀ k j ⊆ pTime t₀ k₀ j₀ :=
      (pTime_subset_or_disjoint hk_le j j₀).resolve_right
        (Set.not_disjoint_iff.mpr ⟨z.2, hz_mem.2, hz_j0⟩)
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ k₀ := zpow_pos (by norm_num) k₀
    have hj0_nn : 0 ≤ j₀ := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hzD.2.1) h4_pos.le)
    have hj0_lt : j₀ < (N_t : ℤ) := by
      have hdiv : (z.2 - t₀) / (4 : ℝ) ^ k₀ < (N_t : ℝ) :=
        (div_lt_iff₀ h4_pos).mpr (by linarith [hzD.2.2])
      exact Int.floor_lt.mpr (by exact_mod_cast hdiv)
    have ht_sub_D : pTime t₀ k₀ j₀ ⊆ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀) := by
      intro s hs
      have h0 : (0 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj0_nn
      have h1 : ((j₀ + 1 : ℤ) : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast (show j₀ + 1 ≤ N_t by omega)
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    exact prod_mono hsp (ht_sub.trans ht_sub_D)
  refine ⟨(k, m, j), hk_le, hz_mem, fun w hw ↦ ⟨hball_sub ?_, hQ_sub_D hw⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_lt_of_mem_eCube hn hw.1 hz_mem.1).trans h2k_sp, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hw.2; have h2 := hz_mem.2
  simp only [pTime, mem_Ico] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

end ParabolicDyadicCubes

/-! ### Open-set parabolic dyadic ink-spots lemma -/

section ParabolicInkSpots

/-- **Open-set parabolic ink-spots step** on the tall stack
`D_T = eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + N_t * 4^k₀)`: if `A = U_A ∩ D_T` (with `U_A` open) has
density `≤ δ` on every top-level cube `pCube t₀ k₀ m₀ j₀` (`j₀ < N_t`), and every subcube `Q` of
density `> δ` forces its `m_st`-stacked spatial parent (`2 ≤ m_st`) into `B`, then
`volume A ≤ δ * (1 + 5 / m_st) * volume B + ((5 + m_st) / (4 * N_t)) * volume D_T`. -/
theorem parabolic_ink_spots_step (hn : 0 < n) {t₀ : ℝ} {k₀ : ℤ} {m₀ : Fin n → ℤ}
    {N_t m_st : ℕ} (hNt : 0 < N_t) (hm_st : 2 ≤ m_st) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {U_A B : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hUA : IsOpen U_A) (hB_meas : MeasurableSet B)
    (htop : ∀ j₀ : ℕ, j₀ < N_t →
      volume ((U_A ∩ (eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀))) ∩
          pCube t₀ k₀ m₀ j₀) ≤
        ENNReal.ofReal δ * volume (pCube t₀ k₀ m₀ j₀))
    (hgrow : ∀ p : ℤ × (Fin n → ℤ) × ℤ,
      p.1 < k₀ →
      pCube t₀ p.1 p.2.1 p.2.2 ⊆ eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀) →
      ENNReal.ofReal δ * volume (pCube t₀ p.1 p.2.1 p.2.2) <
        volume ((U_A ∩ (eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀))) ∩
          pCube t₀ p.1 p.2.1 p.2.2) →
      (eCube (p.1 + 1) (fun i ↦ p.2.1 i / 2) ×ˢ
        Ico (t₀ + ((p.2.2 : ℝ) + 2) * (4 : ℝ) ^ p.1)
          (t₀ + ((p.2.2 : ℝ) + (2 + (m_st : ℝ))) * (4 : ℝ) ^ p.1)) ∩
        (eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀)) ⊆ B) :
    volume (U_A ∩ (eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀))) ≤
      ENNReal.ofReal (δ * (1 + 5 / (m_st : ℝ))) * volume B +
        ENNReal.ofReal ((5 + (m_st : ℝ)) / (4 * (N_t : ℝ))) *
          volume (eCube k₀ m₀ ×ˢ Ico t₀ (t₀ + (N_t : ℝ) * (4 : ℝ) ^ k₀)) := by
  let h₀ : ℝ := (4 : ℝ) ^ k₀
  have hh₀_pos : 0 < h₀ := zpow_pos (by norm_num) k₀
  let t_end : ℝ := t₀ + (N_t : ℝ) * h₀
  let D_T : Set (EuclideanSpace ℝ (Fin n) × ℝ) := eCube k₀ m₀ ×ˢ Ico t₀ t_end
  let A : Set (EuclideanSpace ℝ (Fin n) × ℝ) := U_A ∩ D_T
  let Q : ℤ × (Fin n → ℤ) × ℤ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun p ↦ pCube t₀ p.1 p.2.1 p.2.2
  -- Family of subcubes in `D_T` where `A` has density `> δ`.
  let T : Set (ℤ × (Fin n → ℤ) × ℤ) :=
    {p | p.1 ≤ k₀ ∧ Q p ⊆ D_T ∧ ENNReal.ofReal δ * volume (Q p) < volume (A ∩ Q p)}
  obtain ⟨T', hT'_sub, hT'_disj, hT'_cov⟩ :=
    exists_subset_pairwiseDisjoint_forall_pCube_subset (t₀ := t₀) (T := T) (N := k₀) fun p hp ↦ hp.1
  -- Every cube `p ∈ T` has strictly smaller level `p.1 < k₀`, hence its parent lies in `D_T`.
  have hT_lt : ∀ p ∈ T, p.1 < k₀ := by
    intro p hp
    refine lt_of_le_of_ne hp.1 fun heq ↦ ?_
    obtain ⟨z, hz⟩ := pCube_nonempty t₀ p.1 p.2.1 p.2.2
    have hzD : z ∈ D_T := hp.2.1 hz
    have hm_eq : p.2.1 = m₀ := by
      have h1 : dyadicIndex k₀ (WithLp.ofLp z.1) = p.2.1 := mem_dyadicCube.mp (heq ▸ hz.1)
      have h2 : dyadicIndex k₀ (WithLp.ofLp z.1) = m₀ := mem_dyadicCube.mp hzD.1
      exact h1.symm.trans h2
    have hj_nn : 0 ≤ p.2.2 := by
      have hz_t : z.2 ∈ pTime t₀ k₀ p.2.2 := heq ▸ hz.2
      rw [pTime_index_eq] at hz_t
      exact hz_t ▸ Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hzD.2.1) hh₀_pos.le)
    have hj_lt : p.2.2 < (N_t : ℤ) := by
      have hz_t : z.2 ∈ pTime t₀ k₀ p.2.2 := heq ▸ hz.2
      rw [pTime_index_eq] at hz_t
      have hdiv : (z.2 - t₀) / h₀ < (N_t : ℝ) :=
        (div_lt_iff₀ hh₀_pos).mpr (by linarith [hzD.2.2])
      exact hz_t ▸ Int.floor_lt.mpr (by exact_mod_cast hdiv)
    have hnat : p.2.2 = (p.2.2.toNat : ℤ) := (Int.toNat_of_nonneg hj_nn).symm
    have htop_p := htop p.2.2.toNat (by omega)
    have hQp_eq : Q p = pCube t₀ k₀ m₀ (p.2.2.toNat : ℤ) := by
      dsimp only [Q]; rw [heq, hm_eq, ← hnat]
    exact not_le.mpr hp.2.2 (hQp_eq ▸ htop_p)
  have hPar_sub_D : ∀ p ∈ T, Q (pParent p) ⊆ D_T := by
    intro p hp
    have hle : (pParent p).1 ≤ k₀ := by dsimp only [pParent]; linarith [hT_lt p hp]
    obtain ⟨z, hz⟩ := pCube_nonempty t₀ p.1 p.2.1 p.2.2
    have hzP : z ∈ Q (pParent p) := pCube_subset_parent t₀ p hz
    have hzD : z ∈ D_T := hp.2.1 hz
    let j₀ : ℤ := ⌊(z.2 - t₀) / h₀⌋
    have hz_j0 : z.2 ∈ pTime t₀ k₀ j₀ := pTime_index_eq.mpr rfl
    have hP_sub_top : Q (pParent p) ⊆ pCube t₀ k₀ m₀ j₀ :=
      (pCube_subset_or_disjoint hle _ m₀ _ j₀).resolve_right
        (Set.not_disjoint_iff.mpr ⟨z, hzP, hzD.1, hz_j0⟩)
    have hj0_nn : 0 ≤ j₀ := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hzD.2.1) hh₀_pos.le)
    have hj0_lt : j₀ < (N_t : ℤ) := by
      have hdiv : (z.2 - t₀) / h₀ < (N_t : ℝ) :=
        (div_lt_iff₀ hh₀_pos).mpr (by linarith [hzD.2.2])
      exact Int.floor_lt.mpr (by exact_mod_cast hdiv)
    refine hP_sub_top.trans (prod_mono Subset.rfl fun s hs ↦ ?_)
    have h0 : (0 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj0_nn
    have h1 : ((j₀ + 1 : ℤ) : ℝ) ≤ (N_t : ℝ) := by exact_mod_cast (show j₀ + 1 ≤ N_t by omega)
    exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  -- Every point of `A` lies in some `Q p` (`p ∈ T`), hence in `Q (pParent p')` for some `p' ∈ T'`.
  have hA_sub_T : A ⊆ ⋃ p ∈ T', Q (pParent p) := by
    intro z hz
    obtain ⟨p, hpk, hzp, hp_sub⟩ := exists_pCube_subset_of_isOpen hn hUA hz.1 hz.2
    have hpT : p ∈ T := by
      refine ⟨hpk, hp_sub.trans inter_subset_right, ?_⟩
      have hAq : A ∩ Q p = Q p := inter_eq_right.mpr hp_sub
      rw [hAq]
      have hpos := volume_pCube_pos t₀ p.1 p.2.1 p.2.2
      have hfin : volume (Q p) ≠ ⊤ := by rw [volume_pCube]; exact ENNReal.ofReal_ne_top
      have hδ1' : ENNReal.ofReal δ < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ1
      calc ENNReal.ofReal δ * volume (Q p)
          < 1 * volume (Q p) := by
            rw [mul_comm _ (volume (Q p)), mul_comm (1 : ℝ≥0∞)]
            exact ENNReal.mul_lt_mul_right hpos.ne' hfin hδ1'
        _ = volume (Q p) := one_mul _
    obtain ⟨p', hp', hp_sub'⟩ := hT'_cov p hpT
    exact mem_biUnion hp' (pCube_subset_parent t₀ p' (hp_sub' hzp))
  -- Parents of maximal cubes `T'` are not in `T`, so each parent has `A`-density `≤ δ`.
  let P_fam : Set (ℤ × (Fin n → ℤ) × ℤ) := pParent '' T'
  have hP_le : ∀ q ∈ P_fam, q.1 ≤ k₀ := by
    rintro _ ⟨p, hp, rfl⟩
    dsimp only [pParent]; linarith [hT_lt p (hT'_sub hp)]
  obtain ⟨T'', hT''_sub, hT''_disj, hT''_cov⟩ :=
    exists_subset_pairwiseDisjoint_forall_pCube_subset (t₀ := t₀) (N := k₀) hP_le
  have hT''_dens : ∀ q ∈ T'', volume (A ∩ Q q) ≤ ENNReal.ofReal δ * volume (Q q) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hT''_sub hq
    by_contra hlt
    have hpP_T : pParent p ∈ T :=
      ⟨hP_le _ ⟨p, hp, rfl⟩, hPar_sub_D p (hT'_sub hp), lt_of_not_ge hlt⟩
    obtain ⟨p', hp', hsub'⟩ := hT'_cov (pParent p) hpP_T
    have hsub_p : Q p ⊆ Q p' := (pCube_subset_parent t₀ p).trans hsub'
    have hdisj_or_eq : p = p' := by
      by_contra hne
      have hd := hT'_disj hp hp' hne
      exact (pCube_nonempty t₀ p.1 p.2.1 p.2.2).ne_empty (hd.eq_bot_of_le hsub_p)
    subst hdisj_or_eq
    have hle_lvl : (pParent p).1 ≤ p.1 := by
      have hmem := hsub'
      -- `Q (pParent p) ⊆ Q p` contradicts `volume (Q (pParent p)) > volume (Q p)`
      have hvol_le : volume (Q (pParent p)) ≤ volume (Q p) := measure_mono hmem
      simp only [Q, pParent, volume_pCube] at hvol_le
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ p.1 := zpow_pos two_pos p.1
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ p.1 := zpow_pos (by norm_num) p.1
      have hgt : ((2 : ℝ) ^ p.1) ^ n * (4 : ℝ) ^ p.1 <
          ((2 : ℝ) ^ (p.1 + 1)) ^ n * (4 : ℝ) ^ (p.1 + 1) := by
        rw [zpow_add_one₀ two_ne_zero, zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0), mul_pow]
        have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
        have hpos1 : 0 < ((2 : ℝ) ^ p.1) ^ n * (4 : ℝ) ^ p.1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2n hpos1.le]
      have hvol_lt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt
      exact absurd hvol_le (not_le.mpr hvol_lt)
    dsimp only [pParent] at hle_lvl; omega
  have hA_le_P : volume A ≤ ENNReal.ofReal δ * volume (⋃ p ∈ T', Q (pParent p)) := by
    have hU_eq : (⋃ q ∈ T'', Q q) = ⋃ p ∈ T', Q (pParent p) := by
      refine Subset.antisymm (iUnion₂_subset fun q hq ↦ ?_) (iUnion₂_subset fun p hp ↦ ?_)
      · obtain ⟨p, hp, rfl⟩ := hT''_sub hq
        exact subset_biUnion_of_mem (u := fun p ↦ Q (pParent p)) hp
      · obtain ⟨q, hq, hsub⟩ := hT''_cov (pParent p) ⟨p, hp, rfl⟩
        exact hsub.trans (subset_biUnion_of_mem (u := Q) hq)
    have hA_eq : A = ⋃ q ∈ T'', A ∩ Q q := by
      rw [← inter_iUnion₂, hU_eq, inter_eq_left.mpr hA_sub_T]
    have hdisj_A : T''.PairwiseDisjoint (fun q ↦ A ∩ Q q) :=
      fun q₁ hq₁ q₂ hq₂ hne ↦ (hT''_disj hq₁ hq₂ hne).mono inter_subset_right inter_subset_right
    calc volume A = volume (⋃ q ∈ T'', A ∩ Q q) := congrArg volume hA_eq
      _ = ∑' q : T'', volume (A ∩ Q q.1) := by
          rw [biUnion_eq_iUnion, measure_iUnion (fun (q₁ q₂ : T'') hne ↦
            hdisj_A q₁.property q₂.property (Subtype.coe_ne_coe.mpr hne))
            (fun q ↦ (hUA.measurableSet.inter ((measurableSet_eCube k₀ m₀).prod
              measurableSet_Ico)).inter (measurableSet_pCube t₀ _ _ _))]
      _ ≤ ∑' q : T'', ENNReal.ofReal δ * volume (Q q.1) :=
          tsum_le_tsum fun q ↦ hT''_dens q.1 q.property
      _ = ENNReal.ofReal δ * ∑' q : T'', volume (Q q.1) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal δ * volume (⋃ q ∈ T'', Q q) := by
          rw [biUnion_eq_iUnion, measure_iUnion (fun (q₁ q₂ : T'') hne ↦
            hT''_disj q₁.property q₂.property (Subtype.coe_ne_coe.mpr hne))
            (fun q ↦ measurableSet_pCube t₀ _ _ _)]
      _ = ENNReal.ofReal δ * volume (⋃ p ∈ T', Q (pParent p)) := by rw [hU_eq]
  -- Split `T'` into cubes whose `m_st`-stack fits below `t_end`, and cubes near the top cap.
  let T'_main : Set (ℤ × (Fin n → ℤ) × ℤ) :=
    {p ∈ T' | t₀ + ((p.2.2 : ℝ) + (2 + (m_st : ℝ))) * (4 : ℝ) ^ p.1 ≤ t_end}
  let U_main : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ⋃ p ∈ T'_main, Q (pParent p)
  let Cap : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    eCube k₀ m₀ ×ˢ Ico (t_end - (5 + (m_st : ℝ)) * (h₀ / 4)) t_end
  have hP_split : (⋃ p ∈ T', Q (pParent p)) ⊆ U_main ∪ Cap := by
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨p, hp, hzp⟩ := hz
    by_cases hfit : t₀ + ((p.2.2 : ℝ) + (2 + (m_st : ℝ))) * (4 : ℝ) ^ p.1 ≤ t_end
    · exact Or.inl (mem_biUnion ⟨hp, hfit⟩ hzp)
    · refine Or.inr ?_
      have hP_D : Q (pParent p) ⊆ D_T := hPar_sub_D p (hT'_sub hp)
      have hzD : z ∈ D_T := hP_D hzp
      refine ⟨hzD.1, ?_, hzD.2.2⟩
      have h4_le : (4 : ℝ) ^ p.1 ≤ h₀ / 4 := by
        have hk1 : p.1 + 1 ≤ k₀ := by linarith [hT_lt p (hT'_sub hp)]
        have hle : (4 : ℝ) ^ (p.1 + 1) ≤ (4 : ℝ) ^ k₀ :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk1
        rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0)] at hle
        dsimp only [h₀]; linarith
      have h4p_pos : (0 : ℝ) < (4 : ℝ) ^ p.1 := zpow_pos (by norm_num) p.1
      have hdiv_ge : (p.2.2 : ℝ) - 3 ≤ 4 * ((p.2.2 / 4 : ℤ) : ℝ) := by
        have h1 : p.2.2 - 3 ≤ 4 * (p.2.2 / 4) := by omega
        exact_mod_cast h1
      have hz_t : t₀ + ((p.2.2 / 4 : ℤ) : ℝ) * (4 : ℝ) ^ (p.1 + 1) ≤ z.2 := hzp.2.1
      rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0)] at hz_t
      have hgt : t_end < t₀ + ((p.2.2 : ℝ) + (2 + (m_st : ℝ))) * (4 : ℝ) ^ p.1 := lt_of_not_ge hfit
      have hm_nn : (0 : ℝ) ≤ 5 + (m_st : ℝ) := by positivity
      have h5 : (5 + (m_st : ℝ)) * (4 : ℝ) ^ p.1 ≤ (5 + (m_st : ℝ)) * (h₀ / 4) :=
        mul_le_mul_of_nonneg_left h4_le hm_nn
      nlinarith
  -- Apply Fubini + 1D Stacking Lemma to bound `volume U_main ≤ (1 + 5 / m_st) * volume B`.
  have hU_main_meas : MeasurableSet U_main :=
    MeasurableSet.biUnion (Set.to_countable T'_main) fun p _ ↦ measurableSet_pCube t₀ _ _ _
  have hm_st_pos : (0 : ℝ) < (m_st : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_main_le : volume U_main ≤ ENNReal.ofReal (1 + 5 / (m_st : ℝ)) * volume B := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hU_main_meas, Measure.prod_apply hB_meas,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hB_meas)]
    refine lintegral_mono fun x ↦ ?_
    let Sx : Type := {p : T'_main // x ∈ eCube (pParent p.1).1 (pParent p.1).2.1}
    let c : Sx → ℝ := fun q ↦ t₀ + ((q.1.1.2.2 : ℝ) + 2) * (4 : ℝ) ^ q.1.1.1
    let b : Sx → ℝ := fun q ↦ t₀ + ((q.1.1.2.2 : ℝ) + (2 + (m_st : ℝ))) * (4 : ℝ) ^ q.1.1.1
    have hcb : ∀ q : Sx, c q < b q := fun q ↦ by
      have h4 : (0 : ℝ) < (4 : ℝ) ^ q.1.1.1 := zpow_pos (by norm_num) q.1.1.1
      dsimp only [c, b]; nlinarith
    have hslice_sub : Prod.mk x ⁻¹' U_main ⊆
        ⋃ q : Sx, Ico (c q - (5 / (m_st : ℝ)) * (b q - c q)) (b q) := by
      intro t ht
      simp only [U_main, mem_preimage, mem_iUnion] at ht ⊢
      obtain ⟨p, hp, hxp, htp⟩ := ht
      refine ⟨⟨⟨p, hp⟩, hxp⟩, ?_, ?_⟩
      · have h4p : (0 : ℝ) < (4 : ℝ) ^ p.1 := zpow_pos (by norm_num) p.1
        have hbc : b ⟨⟨p, hp⟩, hxp⟩ - c ⟨⟨p, hp⟩, hxp⟩ = (m_st : ℝ) * (4 : ℝ) ^ p.1 := by
          dsimp only [b, c]; ring
        have hmul : (5 / (m_st : ℝ)) * (b ⟨⟨p, hp⟩, hxp⟩ - c ⟨⟨p, hp⟩, hxp⟩) =
            5 * (4 : ℝ) ^ p.1 := by
          rw [hbc]; field_simp [hm_st_pos.ne']
        have hdiv_ge : (p.2.2 : ℝ) - 3 ≤ 4 * ((p.2.2 / 4 : ℤ) : ℝ) := by
          have h1 : p.2.2 - 3 ≤ 4 * (p.2.2 / 4) := by omega
          exact_mod_cast h1
        have h1 : t₀ + ((p.2.2 / 4 : ℤ) : ℝ) * (4 : ℝ) ^ (p.1 + 1) ≤ t := htp.1
        rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0)] at h1
        rw [hmul]; dsimp only [c]; nlinarith
      · have h4p : (0 : ℝ) < (4 : ℝ) ^ p.1 := zpow_pos (by norm_num) p.1
        have hdiv_le : 4 * ((p.2.2 / 4 : ℤ) : ℝ) ≤ (p.2.2 : ℝ) := by
          have h1 : 4 * (p.2.2 / 4) ≤ p.2.2 := by omega
          exact_mod_cast h1
        have h2 : t < t₀ + (((p.2.2 / 4 + 1 : ℤ) : ℝ)) * (4 : ℝ) ^ (p.1 + 1) := htp.2
        rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0)] at h2
        push_cast at h2
        have hm2 : (2 : ℝ) ≤ (m_st : ℝ) := by exact_mod_cast hm_st
        dsimp only [b]; nlinarith
    have hstack_sub : (⋃ q : Sx, Ico (c q) (b q)) ⊆ Prod.mk x ⁻¹' B := by
      intro t ht
      simp only [mem_iUnion] at ht
      obtain ⟨⟨⟨p, hp_main⟩, hxp⟩, ht_cb⟩ := ht
      have hpT : p ∈ T := hT'_sub hp_main.1
      have hP_D : Q (pParent p) ⊆ D_T := hPar_sub_D p hpT
      have hx_D : x ∈ eCube k₀ m₀ := by
        obtain ⟨s, hs⟩ := pTime_nonempty t₀ (pParent p).1 (pParent p).2.2
        exact (hP_D (show (x, s) ∈ Q (pParent p) from ⟨hxp, hs⟩)).1
      have ha_ge : t₀ ≤ t₀ + (p.2.2 : ℝ) * (4 : ℝ) ^ p.1 := by
        obtain ⟨z, hz⟩ := pCube_nonempty t₀ p.1 p.2.1 p.2.2
        have hzD := hpT.2.1 hz
        have h4p : (0 : ℝ) < (4 : ℝ) ^ p.1 := zpow_pos (by norm_num) p.1
        have hj_nn : 0 ≤ p.2.2 := by
          have hz_t := pTime_index_eq.mp hz.2
          exact hz_t ▸ Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hzD.2.1) h4p.le)
        have : (0 : ℝ) ≤ (p.2.2 : ℝ) := by exact_mod_cast hj_nn
        nlinarith
      have h4p : (0 : ℝ) < (4 : ℝ) ^ p.1 := zpow_pos (by norm_num) p.1
      have ht_D : t ∈ Ico t₀ t_end := ⟨by dsimp only [c] at ht_cb; nlinarith [ht_cb.1],
        lt_of_lt_of_le ht_cb.2 hp_main.2⟩
      exact hgrow p (hT_lt p hpT) hpT.2.1 hpT.2.2 ⟨⟨hxp, ht_cb⟩, ⟨hx_D, ht_D⟩⟩
    exact (measure_mono hslice_sub).trans
      ((@volume_iUnion_leftExtend_Ico_le Sx Subtype.countable c b hcb (5 / (m_st : ℝ))
        (by positivity)).trans
        (mul_le_mul_of_nonneg_left (measure_mono hstack_sub) zero_le))
  have hCap_vol :
      volume Cap = ENNReal.ofReal ((5 + (m_st : ℝ)) / (4 * (N_t : ℝ))) * volume D_T := by
    have hNt_pos : (0 : ℝ) < (N_t : ℝ) := Nat.cast_pos.mpr hNt
    dsimp only [Cap, D_T]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      Real.volume_Ico, Real.volume_Ico]
    have h1 : t_end - (t_end - (5 + (m_st : ℝ)) * (h₀ / 4)) =
        (5 + (m_st : ℝ)) / (4 * (N_t : ℝ)) * (t_end - t₀) := by
      dsimp only [t_end]; field_simp [hNt_pos.ne']; ring
    rw [h1, ENNReal.ofReal_mul (by positivity), mul_left_comm]
  calc volume A
      ≤ ENNReal.ofReal δ * volume (⋃ p ∈ T', Q (pParent p)) := hA_le_P
    _ ≤ ENNReal.ofReal δ * volume (U_main ∪ Cap) :=
        mul_le_mul_of_nonneg_left (measure_mono hP_split) zero_le
    _ ≤ ENNReal.ofReal δ * (volume U_main + volume Cap) :=
        mul_le_mul_of_nonneg_left (measure_union_le U_main Cap) zero_le
    _ = ENNReal.ofReal δ * volume U_main + ENNReal.ofReal δ * volume Cap := mul_add _ _ _
    _ ≤ ENNReal.ofReal δ * (ENNReal.ofReal (1 + 5 / (m_st : ℝ)) * volume B) +
          1 * volume Cap := by
        refine add_le_add (mul_le_mul_of_nonneg_left hU_main_le zero_le)
          (mul_le_mul_of_nonneg_right ?_ zero_le)
        simpa using ENNReal.ofReal_le_ofReal hδ1.le
    _ = ENNReal.ofReal (δ * (1 + 5 / (m_st : ℝ))) * volume B +
          ENNReal.ofReal ((5 + (m_st : ℝ)) / (4 * (N_t : ℝ))) * volume D_T := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hδ0.le, one_mul, hCap_vol]

end ParabolicInkSpots

end TauCeti.PDE

end
