/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.CalderonZygmund.KrylovSafonov
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Gilbarg–Trudinger Lemma 9.23 (the cube decomposition lemma)

Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., §9.8,
Lemma 9.23, p. 248, with the proof of p. 249: by induction on `m`, `sup_{K₀} (w − k) ≤ mC`
whenever `|Γ_k| ≥ δᵐ|K₀|`; the induction step is the cube decomposition (9.20) of §9.2, here the
Krylov–Safonov covering lemma on dyadic cubes (`TauCeti.volume_le_mul_volume_of_subset_dyadicCube`)
transported to the cube `K₀` by an affine map.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.volume_le_mul_volume_of_cube`: the
  covering lemma on an open cube `K₀ = K_{r₀}(z₀)` of `ℝⁿ`.
* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_lemma_9_23_proof`: the statement of
  `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_9_23`.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

open MeasureTheory Set
open scoped ENNReal

variable {n : ℕ}

/-- The open cube `K_r(z)` of Gilbarg–Trudinger p. 247: centre `z`, side length `2r`, parallel to
the coordinate axes. -/
def cube (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i - z i| < r}

theorem measurableSet_cube (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MeasurableSet (cube z r) := by
  have : cube z r = ⋂ i, {x : EuclideanSpace ℝ (Fin n) | |x i - z i| < r} := by
    ext x; simp [cube]
  rw [this]
  refine MeasurableSet.iInter fun i => measurableSet_lt ?_ measurable_const
  exact ((EuclideanSpace.proj i).continuous.sub continuous_const).abs.measurable

/-- The affine map `y ↦ z₀ − r₀ + 2r₀ y` from `ℝⁿ` (as `Fin n → ℝ`) to `EuclideanSpace`, sending the
unit dyadic cube `[0, 1)ⁿ` onto the cube `K_{r₀}(z₀)` up to its boundary. -/
noncomputable def affineToCube (z₀ : EuclideanSpace ℝ (Fin n)) (r₀ : ℝ) (y : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((fun i => z₀ i - r₀) + (2 * r₀) • y)

@[simp]
theorem affineToCube_apply (z₀ : EuclideanSpace ℝ (Fin n)) (r₀ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    affineToCube z₀ r₀ y i = z₀ i - r₀ + 2 * r₀ * y i := by
  simp [affineToCube]

theorem volume_preimage_affineToCube (z₀ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume (affineToCube z₀ r₀ ⁻¹' S) =
      ENNReal.ofReal |((2 * r₀) ^ n)⁻¹| * volume S := by
  have h : affineToCube z₀ r₀ ⁻¹' S =
      ((2 * r₀) • ·) ⁻¹' ((fun y => (fun i => z₀ i - r₀) + y) ⁻¹'
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹' S)) := by
    ext y; simp [affineToCube]
  rw [h, Measure.addHaar_preimage_smul _ (by positivity), measure_preimage_add,
    Module.finrank_fin_fun]
  congr 1
  exact MeasurePreserving.measure_preimage_equiv (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
    (PiLp.volume_preserving_toLp (Fin n)) S

theorem quasiMeasurePreserving_affineToCube (z₀ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : QuasiMeasurePreserving (affineToCube z₀ r₀) volume volume := by
  have h1 := Measure.quasiMeasurePreserving_smul (volume : Measure (Fin n → ℝ))
    (r := 2 * r₀) (by positivity)
  have h2 := (measurePreserving_add_left (volume : Measure (Fin n → ℝ))
    (fun i => z₀ i - r₀)).quasiMeasurePreserving
  have h3 := (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving
  exact h3.comp (h2.comp h1)

/-- The union of the hyperplanes `{yᵢ = j 2ᵏ}`: a null set containing the faces of all dyadic
cubes. -/
def dyadicFaces : Set (Fin n → ℝ) :=
  ⋃ (i : Fin n) (k : ℤ) (j : ℤ), {y | y i = (j : ℝ) * 2 ^ k}

theorem volume_dyadicFaces : volume (dyadicFaces (n := n)) = 0 := by
  refine measure_iUnion_null fun i => measure_iUnion_null fun k => measure_iUnion_null fun j => ?_
  have : {y : Fin n → ℝ | y i = (j : ℝ) * 2 ^ k} =
      Function.eval i ⁻¹' ({(j : ℝ) * 2 ^ k} : Set ℝ) := rfl
  rw [this, volume_pi]
  exact Measure.pi_eval_preimage_null _ (Real.volume_singleton)

/-- Lower and upper endpoints of a dyadic cube, coordinatewise. -/
theorem le_of_mem_dyadicCube {k : ℤ} {m : Fin n → ℤ} {y : Fin n → ℝ}
    (hy : y ∈ TauCeti.dyadicCube k m) (i : Fin n) :
    (m i : ℝ) * 2 ^ k ≤ y i ∧ y i < ((m i : ℝ) + 1) * 2 ^ k := by
  rw [TauCeti.dyadicCube_eq_pi] at hy
  exact hy i (mem_univ _)

theorem corner_mem_dyadicCube (k : ℤ) (m : Fin n → ℤ) :
    (fun i => (m i : ℝ) * 2 ^ k) ∈ TauCeti.dyadicCube k m := by
  rw [TauCeti.dyadicCube_eq_pi]
  intro i _
  have : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  constructor <;> nlinarith

theorem affineToCube_mem_cube_iff (z₀ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (y y' : Fin n → ℝ) (s : ℝ) :
    affineToCube z₀ r₀ y ∈ cube (affineToCube z₀ r₀ y') (2 * r₀ * s) ↔
      ∀ i, |y i - y' i| < s := by
  refine forall_congr' fun i => ?_
  rw [affineToCube_apply, affineToCube_apply,
    show z₀ i - r₀ + 2 * r₀ * y i - (z₀ i - r₀ + 2 * r₀ * y' i) = 2 * r₀ * (y i - y' i) by ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r₀)]
  exact mul_lt_mul_iff_right₀ (by positivity)

theorem affineToCube_half (z₀ : EuclideanSpace ℝ (Fin n)) (r₀ : ℝ) :
    affineToCube z₀ r₀ (fun _ => 1 / 2) = z₀ := by
  ext i
  rw [affineToCube_apply]
  ring

theorem affineToCube_surj (z₀ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (x : EuclideanSpace ℝ (Fin n)) : ∃ y, affineToCube z₀ r₀ y = x := by
  refine ⟨fun i => (x i - z₀ i + r₀) / (2 * r₀), ?_⟩
  ext i
  rw [affineToCube_apply]
  field_simp
  ring

/-- **The covering lemma on a cube** (the cube decomposition of Gilbarg–Trudinger §9.2, (9.20)).
Let `A ⊆ K₀ = K_{r₀}(z₀)` be null-measurable with `|A| ≤ δ |K₀|`, `δ < 1`. If, for every cube
`K = K_r(z) ⊆ K₀` with `δ |K| < |A ∩ K|`, almost all of `K₀ ∩ K_{3r}(z)` lies in `B`, then
`|A| ≤ δ |B|`. -/
theorem volume_le_mul_volume_of_cube {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : NullMeasurableSet A) (hAK : A ⊆ cube z₀ r₀)
    {δ : ℝ≥0∞} (hδ1 : δ < 1) (hAδ : volume A ≤ δ * volume (cube z₀ r₀))
    (hB : ∀ (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → cube z r ⊆ cube z₀ r₀ →
      δ * volume (cube z r) < volume (A ∩ cube z r) →
        volume ((cube z₀ r₀ ∩ cube z (3 * r)) \ B) = 0) :
    volume A ≤ δ * volume B := by
  set F := affineToCube z₀ r₀ with hFdef
  set c : ℝ≥0∞ := ENNReal.ofReal |((2 * r₀) ^ n)⁻¹| with hc
  have hF : ∀ S, volume (F ⁻¹' S) = c * volume S := volume_preimage_affineToCube z₀ hr₀
  have hc0 : c ≠ 0 := by
    rw [hc]; exact ENNReal.ofReal_pos.2 (by positivity) |>.ne'
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hFc : ∀ (y y' : Fin n → ℝ) (s : ℝ), F y ∈ cube (F y') (2 * r₀ * s) ↔
      ∀ i, |y i - y' i| < s := affineToCube_mem_cube_iff z₀ hr₀
  have hK₀ : cube z₀ r₀ = cube (F fun _ => 1 / 2) (2 * r₀ * (1 / 2)) := by
    rw [hFdef, affineToCube_half]; ring_nf
  -- The centre and the radius in `EuclideanSpace` of the image of a dyadic cube.
  let ctr : ℤ → (Fin n → ℤ) → Fin n → ℝ := fun k m i => ((m i : ℝ) + 1 / 2) * 2 ^ k
  let zE : ℤ → (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun k m => F (ctr k m)
  let rE : ℤ → ℝ := fun k => 2 * r₀ * (2 ^ k / 2)
  have hrE : ∀ k, 0 < rE k := fun k => by have := zpow_pos (two_pos (α := ℝ)) k; positivity
  have h3rE : ∀ k, 3 * rE k = 2 * r₀ * (3 * 2 ^ k / 2) := fun k => by ring
  -- The exceptional sets.
  let D : ℤ → (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k m => (cube z₀ r₀ ∩ cube (zE k m) (3 * rE k)) \ B
  let N : Set (EuclideanSpace ℝ (Fin n)) := ⋃ (k : ℤ) (m : Fin n → ℤ),
    {x | volume (D k m) = 0 ∧ x ∈ D k m}
  have hN : volume N = 0 := by
    refine measure_iUnion_null fun k => measure_iUnion_null fun m => ?_
    by_cases h : volume (D k m) = 0
    · exact measure_mono_null (fun x hx => hx.2) h
    · exact measure_mono_null (fun x hx => (h hx.1).elim) measure_empty
  let A' := F ⁻¹' A
  let B' := F ⁻¹' (B ∪ N) ∪ dyadicFaces
  have hFK₀ : ∀ y, F y ∈ cube z₀ r₀ ↔ ∀ i, 0 < y i ∧ y i < 1 := by
    intro y
    rw [hK₀, hFc]
    refine forall_congr' fun i => ?_
    rw [abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hQ₀ : F ⁻¹' cube z₀ r₀ ⊆ TauCeti.dyadicCube 0 (0 : Fin n → ℤ) := by
    intro y hy
    rw [Set.mem_preimage, hFK₀] at hy
    rw [TauCeti.dyadicCube_eq_pi]
    intro i _
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zpow_zero, zero_add, one_mul, mem_Ico]
    exact ⟨(hy i).1.le, (hy i).2⟩
  have key := TauCeti.volume_le_mul_volume_of_subset_dyadicCube (A := A') (B := B')
    (k₀ := 0) (m₀ := 0) (hA.preimage (quasiMeasurePreserving_affineToCube z₀ hr₀)) hδ1
    ((preimage_mono hAK).trans hQ₀) ?_ ?_
  · -- Transport back.
    have hB' : volume B' ≤ c * volume B := by
      calc volume B' ≤ volume (F ⁻¹' (B ∪ N)) + volume (dyadicFaces (n := n)) :=
            measure_union_le _ _
        _ = c * volume (B ∪ N) := by rw [volume_dyadicFaces, add_zero, hF]
        _ ≤ c * volume B :=
            mul_le_mul_right ((measure_union_le _ _).trans (by rw [hN, add_zero])) c
    have h1 : c * volume A ≤ c * (δ * volume B) := by
      calc c * volume A = volume A' := (hF A).symm
        _ ≤ δ * volume B' := key
        _ ≤ δ * (c * volume B) := by gcongr
        _ = c * (δ * volume B) := by ring
    exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 h1
  · calc volume A' = c * volume A := hF A
      _ ≤ c * (δ * volume (cube z₀ r₀)) := by gcongr
      _ = δ * volume (F ⁻¹' cube z₀ r₀) := by rw [hF]; ring
      _ ≤ δ * volume (TauCeti.dyadicCube 0 (0 : Fin n → ℤ)) := by gcongr
  · intro k m m' hk hQ hQP hlt
    have h2k : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    -- The interior of `Q = dyadicCube k m` is the preimage of `K_{rE k}(zE k m)`.
    have hcube : ∀ y, F y ∈ cube (zE k m) (rE k) ↔
        ∀ i, (m i : ℝ) * 2 ^ k < y i ∧ y i < ((m i : ℝ) + 1) * 2 ^ k := by
      intro y
      rw [hFc]
      refine forall_congr' fun i => ?_
      simp only [ctr, abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hsub1 : F ⁻¹' cube (zE k m) (rE k) ⊆ TauCeti.dyadicCube k m := by
      intro y hy
      rw [mem_preimage, hcube] at hy
      rw [TauCeti.dyadicCube_eq_pi]
      intro i _
      exact ⟨(hy i).1.le, (hy i).2⟩
    have hsub2 : TauCeti.dyadicCube k m ⊆ F ⁻¹' cube (zE k m) (rE k) ∪ dyadicFaces := by
      intro y hy
      by_cases hface : y ∈ dyadicFaces
      · exact Or.inr hface
      left
      rw [mem_preimage, hcube]
      intro i
      obtain ⟨h1, h2⟩ := le_of_mem_dyadicCube hy i
      refine ⟨lt_of_le_of_ne h1 fun h => hface ?_, h2⟩
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨m i, h.symm⟩⟩⟩
    have hmeas : ∀ S, volume (S ∩ TauCeti.dyadicCube k m) ≤
        volume (S ∩ F ⁻¹' cube (zE k m) (rE k)) := by
      intro S
      calc volume (S ∩ TauCeti.dyadicCube k m)
          ≤ volume (S ∩ F ⁻¹' cube (zE k m) (rE k) ∪ dyadicFaces) := by
            refine measure_mono fun y hy => ?_
            rcases hsub2 hy.2 with h | h
            · exact Or.inl ⟨hy.1, h⟩
            · exact Or.inr h
        _ ≤ volume (S ∩ F ⁻¹' cube (zE k m) (rE k)) + volume (dyadicFaces (n := n)) :=
            measure_union_le _ _
        _ = volume (S ∩ F ⁻¹' cube (zE k m) (rE k)) := by rw [volume_dyadicFaces, add_zero]
    -- The cube `K_{rE k}(zE k m)` lies in `K₀`.
    have hKsub : cube (zE k m) (rE k) ⊆ cube z₀ r₀ := by
      intro x hx
      obtain ⟨y, rfl⟩ : ∃ y, F y = x := affineToCube_surj z₀ hr₀ x
      have hyQ := hQ (hsub1 hx)
      rw [hcube] at hx
      rw [hFK₀]
      intro i
      have h0 := le_of_mem_dyadicCube (hQ (corner_mem_dyadicCube k m)) i
      have h1 := le_of_mem_dyadicCube hyQ i
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zpow_zero, zero_add, one_mul] at h0 h1
      exact ⟨by linarith [(hx i).1], h1.2⟩
    have hlt' : δ * volume (cube (zE k m) (rE k)) < volume (A ∩ cube (zE k m) (rE k)) := by
      have h1 : c * (δ * volume (cube (zE k m) (rE k))) <
          c * volume (A ∩ cube (zE k m) (rE k)) := by
        calc c * (δ * volume (cube (zE k m) (rE k)))
            = δ * volume (F ⁻¹' cube (zE k m) (rE k)) := by rw [hF]; ring
          _ ≤ δ * volume (TauCeti.dyadicCube k m) := by gcongr
          _ < volume (A' ∩ TauCeti.dyadicCube k m) := hlt
          _ ≤ volume (A' ∩ F ⁻¹' cube (zE k m) (rE k)) := hmeas A'
          _ = c * volume (A ∩ cube (zE k m) (rE k)) := by rw [← hF]; rfl
      exact (ENNReal.mul_lt_mul_iff_right hc0 hctop).1 h1
    have hD : volume (D k m) = 0 := hB _ _ (hrE k) hKsub hlt'
    -- The parent lies in `B'`.
    have hPQ₀ : TauCeti.dyadicCube (k + 1) m' ⊆ TauCeti.dyadicCube 0 (0 : Fin n → ℤ) := by
      refine (TauCeti.dyadicCube_subset_or_disjoint (by omega) m' 0).resolve_right ?_
      rw [not_disjoint_iff]
      exact ⟨_, hQP (corner_mem_dyadicCube k m), hQ (corner_mem_dyadicCube k m)⟩
    intro y hyP
    by_cases hface : y ∈ dyadicFaces
    · exact Or.inr hface
    left
    have hne : ∀ i (j : ℤ) (l : ℤ), y i ≠ (j : ℝ) * 2 ^ l := fun i j l h =>
      hface (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨j, h⟩⟩⟩)
    have hyK₀ : F y ∈ cube z₀ r₀ := by
      rw [hFK₀]
      intro i
      have := le_of_mem_dyadicCube (hPQ₀ hyP) i
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zpow_zero, zero_add, one_mul] at this
      have hy0 : y i ≠ 0 := by simpa using hne i 0 0
      exact ⟨lt_of_le_of_ne this.1 (Ne.symm hy0), this.2⟩
    have hy3 : F y ∈ cube (zE k m) (3 * rE k) := by
      rw [h3rE, hFc]
      intro i
      obtain ⟨hP1, hP2⟩ := le_of_mem_dyadicCube hyP i
      have hP1' : (m' i : ℝ) * 2 ^ (k + 1) < y i := lt_of_le_of_ne hP1 (Ne.symm (hne i _ _))
      obtain ⟨hQ1, hQ2⟩ := le_of_mem_dyadicCube (hQP (corner_mem_dyadicCube k m)) i
      rw [zpow_add_one₀ two_ne_zero] at hP1' hP2 hQ1 hQ2
      -- Integer relations between the positions: `2 m' ≤ m ≤ 2 m' + 1`.
      have e1 : (2 * m' i : ℝ) ≤ m i := by
        have h : ((2 * m' i : ℝ) - m i) * 2 ^ k ≤ 0 := by linarith
        nlinarith
      have e2 : (m i : ℝ) < 2 * m' i + 2 := by
        have h : ((m i : ℝ) - (2 * m' i + 2)) * 2 ^ k < 0 := by linarith
        by_contra hc
        have hc := not_lt.1 hc
        nlinarith
      have e2' : (m i : ℝ) ≤ 2 * m' i + 1 := by
        have : m i < 2 * m' i + 2 := by exact_mod_cast e2
        have : m i ≤ 2 * m' i + 1 := by omega
        exact_mod_cast this
      simp only [ctr]
      rw [abs_lt]
      constructor <;> nlinarith
    by_cases hyB : F y ∈ B
    · exact Or.inl hyB
    · exact Or.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨m, hD, ⟨hyK₀, hy3⟩, hyB⟩⟩)

/-- The sublevel set `Γ_k = {x ∈ K₀ | w x ≤ k}` is null-measurable. -/
theorem nullMeasurableSet_sublevel {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IntegrableOn w (cube z₀ r₀)) (k : ℝ) :
    NullMeasurableSet {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} := by
  have h := nullMeasurableSet_le hw.aestronglyMeasurable.aemeasurable
    (aemeasurable_const (b := k))
  rw [nullMeasurableSet_restrict (measurableSet_cube z₀ r₀).nullMeasurableSet] at h
  convert h using 1
  ext x; simp [cube, and_comm]

/-- The induction of Gilbarg–Trudinger p. 249: `sup_{K₀} (w − k) ≤ mC` whenever
`|Γ_k| ≥ δᵐ |K₀|`, `m ≥ 1`. -/
theorem ae_sub_le_mul_of_pow_le {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IntegrableOn w (cube z₀ r₀))
    {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    (h957 : ∀ (k : ℝ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      cube z r ⊆ cube z₀ r₀ →
        ENNReal.ofReal δ * volume (cube z r) ≤
            volume ({x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} ∩
              cube z r) →
          ∀ᵐ x ∂(volume.restrict (cube z₀ r₀ ∩ cube z (3 * r))), w x - k ≤ C)
    (m : ℕ) (hm : 1 ≤ m) : ∀ k : ℝ,
      ENNReal.ofReal (δ ^ m) * volume (cube z₀ r₀) ≤
          volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} →
        ∀ᵐ x ∂(volume.restrict (cube z₀ r₀)), w x - k ≤ m * C := by
  set Γ : ℝ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k => {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} with hΓ
  have hΓsub : ∀ k, Γ k ⊆ cube z₀ r₀ := fun k x hx => hx.1
  have hK3 : cube z₀ r₀ ∩ cube z₀ (3 * r₀) = cube z₀ r₀ := by
    refine inter_eq_left.2 fun x hx i => (hx i).trans (by linarith)
  -- The case `m = 1`: (9.57) for `K = K₀`.
  have base : ∀ k, ENNReal.ofReal δ * volume (cube z₀ r₀) ≤ volume (Γ k) →
      ∀ᵐ x ∂(volume.restrict (cube z₀ r₀)), w x - k ≤ C := by
    intro k hk
    have h := h957 k z₀ r₀ hr₀ subset_rfl (by rwa [inter_eq_left.2 (hΓsub k)])
    rwa [hK3] at h
  induction m, hm using Nat.le_induction with
  | base => intro k hk; simpa using base k (by simpa using hk)
  | succ m hm ih =>
    intro k hk
    by_cases hbig : ENNReal.ofReal δ * volume (cube z₀ r₀) ≤ volume (Γ k)
    · filter_upwards [base k hbig] with x hx
      have : (1 : ℝ) * C ≤ ((m + 1 : ℕ) : ℝ) * C := by
        gcongr; exact_mod_cast Nat.le_add_left 1 m
      linarith
    · rw [not_le] at hbig
      -- The cube decomposition: `|Γ_k| ≤ δ |Γ_{k+C}|`.
      have hcov := volume_le_mul_volume_of_cube hr₀ (nullMeasurableSet_sublevel hw k)
        (hΓsub k) (ENNReal.ofReal_lt_one.2 hδ1) hbig.le (B := Γ (k + C)) ?_
      · have hk' : ENNReal.ofReal (δ ^ m) * volume (cube z₀ r₀) ≤ volume (Γ (k + C)) := by
          have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
          refine (ENNReal.mul_le_mul_iff_right hδ0 ENNReal.ofReal_ne_top).1 ?_
          calc ENNReal.ofReal δ * (ENNReal.ofReal (δ ^ m) * volume (cube z₀ r₀))
              = ENNReal.ofReal (δ ^ (m + 1)) * volume (cube z₀ r₀) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hδ.le, pow_succ, mul_comm δ]
            _ ≤ volume (Γ k) := hk
            _ ≤ ENNReal.ofReal δ * volume (Γ (k + C)) := hcov
        filter_upwards [ih (k + C) hk'] with x hx
        push_cast at hx ⊢
        linarith
      · intro z r hr hsub hlt
        have h := h957 k z r hr hsub hlt.le
        rw [ae_restrict_iff' ((measurableSet_cube _ _).inter (measurableSet_cube _ _))] at h
        rw [ae_iff] at h
        refine measure_mono_null ?_ h
        intro x hx
        change ¬ (x ∈ cube z₀ r₀ ∩ cube z (3 * r) → w x - k ≤ C)
        rw [not_imp, not_le]
        refine ⟨hx.1, ?_⟩
        have hx2 : ¬ ((∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k + C) := hx.2
        have : ¬ w x ≤ k + C := fun h' => hx2 ⟨hx.1.1, h'⟩
        linarith

/-- **Gilbarg–Trudinger Lemma 9.23** (p. 248), the statement of
`ReactionDiffusionLib.GilbargTrudinger.gt_lemma_9_23`. -/
theorem gt_lemma_9_23_proof {n : ℕ} {z₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IntegrableOn w {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀})
    {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    (h957 : ∀ (k : ℝ) (z : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} ⊆
          {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} →
        ENNReal.ofReal δ * volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r} ≤
            volume ({x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} ∩
              {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < r}) →
          ∀ᵐ x ∂(volume.restrict
              ({x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀} ∩
                {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z i| < 3 * r})),
            w x - k ≤ C)
    (k : ℝ)
    (hk : 0 < volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k}) :
    ∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}),
      w x - k ≤ C * (1 +
        Real.log
            ((volume {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k}).toReal /
              (volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i - z₀ i| < r₀}).toReal) /
          Real.log δ) := by
  set Γ := {x : EuclideanSpace ℝ (Fin n) | (∀ i, |x i - z₀ i| < r₀) ∧ w x ≤ k} with hΓ
  change ∀ᵐ x ∂(volume.restrict (cube z₀ r₀)), w x - k ≤ C * (1 +
    Real.log ((volume Γ).toReal / (volume (cube z₀ r₀)).toReal) / Real.log δ)
  have hΓK : Γ ⊆ cube z₀ r₀ := fun x hx => hx.1
  -- `|K₀|` is positive and finite.
  have hKtop : volume (cube z₀ r₀) ≠ ∞ := by
    have h := volume_preimage_affineToCube z₀ hr₀ (cube z₀ r₀)
    have hc0 : ENNReal.ofReal |((2 * r₀) ^ n)⁻¹| ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hle : volume (affineToCube z₀ r₀ ⁻¹' cube z₀ r₀) ≠ ∞ := by
      refine ne_top_of_le_ne_top (TauCeti.volume_dyadicCube_ne_top 0 (0 : Fin n → ℤ)) ?_
      refine measure_mono fun y hy => ?_
      have hy' : ∀ i, |z₀ i - r₀ + 2 * r₀ * y i - z₀ i| < r₀ := by
        simpa [cube] using hy
      rw [TauCeti.dyadicCube_eq_pi]
      intro i _
      have := hy' i
      rw [abs_lt] at this
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zpow_zero, zero_add, one_mul, mem_Ico]
      constructor <;> nlinarith
    rw [h] at hle
    exact fun htop => hle (by rw [htop, ENNReal.mul_top hc0])
  have hKpos : 0 < volume (cube z₀ r₀) := hk.trans_le (measure_mono hΓK)
  have hΓtop : volume Γ ≠ ∞ := ne_top_of_le_ne_top hKtop (measure_mono hΓK)
  set ρ := (volume Γ).toReal / (volume (cube z₀ r₀)).toReal with hρ
  have hKr : 0 < (volume (cube z₀ r₀)).toReal := ENNReal.toReal_pos hKpos.ne' hKtop
  have hΓr : 0 < (volume Γ).toReal := ENNReal.toReal_pos hk.ne' hΓtop
  have hρ0 : 0 < ρ := div_pos hΓr hKr
  have hρ1 : ρ ≤ 1 := by
    rw [div_le_one hKr]
    exact ENNReal.toReal_mono hKtop (measure_mono hΓK)
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ hδ1
  set t := Real.log ρ / Real.log δ with ht
  have ht0 : 0 ≤ t := div_nonneg_of_nonpos (Real.log_nonpos hρ0.le hρ1) hlogδ.le
  set m := max 1 ⌈t⌉₊ with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  -- `δᵐ ≤ ρ`.
  have hδm : δ ^ m ≤ ρ := by
    calc δ ^ m ≤ δ ^ ⌈t⌉₊ := pow_le_pow_of_le_one hδ.le hδ1.le (le_max_right _ _)
      _ = δ ^ (⌈t⌉₊ : ℝ) := (Real.rpow_natCast δ _).symm
      _ ≤ δ ^ t := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (Nat.le_ceil t)
      _ = ρ := by
        rw [Real.rpow_def_of_pos hδ, ht, mul_div_cancel₀ _ hlogδ.ne, Real.exp_log hρ0]
  have hmeas : ENNReal.ofReal (δ ^ m) * volume (cube z₀ r₀) ≤ volume Γ := by
    calc ENNReal.ofReal (δ ^ m) * volume (cube z₀ r₀)
        ≤ ENNReal.ofReal ρ * volume (cube z₀ r₀) := by gcongr
      _ = volume Γ := by
        rw [← ENNReal.ofReal_toReal hKtop, ← ENNReal.ofReal_mul hρ0.le, hρ,
          div_mul_cancel₀ _ hKr.ne', ENNReal.ofReal_toReal hΓtop]
  have hmain := ae_sub_le_mul_of_pow_le hr₀ hw hδ hδ1 hC h957 m hm1 k hmeas
  filter_upwards [hmain] with x hx
  refine hx.trans ?_
  rw [mul_comm]
  gcongr
  rw [hm]
  push_cast
  refine max_le (by linarith) ?_
  linarith [Nat.ceil_lt_add_one ht0]

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
