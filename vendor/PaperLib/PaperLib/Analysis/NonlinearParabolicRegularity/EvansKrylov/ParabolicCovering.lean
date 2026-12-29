module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Parabolic Dyadic Boxes and the Parabolic Ink-Spots Covering Lemma

This module defines parabolic dyadic boxes in `(Fin n → ℝ) × ℝ` with spatial side length `2^k` and
time step `h_base * (2^k)^2`, proves their nesting, disjointness, maximal-element, and
outer-regularity density properties, and establishes the parabolic ink-spots covering lemma
(`TauCeti.PDE.parabolic_ink_spots_covering`) with the explicit contraction factor `7 / (7 + 3 * μ)`.

## Main declarations

* `TauCeti.PDE.parabolicStep`, `TauCeti.PDE.parabolicTimeInterval`,
  `TauCeti.PDE.parabolicBox`: parabolic dyadic boxes `Q(k, m) × [j h_k, (j + 1) h_k)`.
* `TauCeti.PDE.parabolicParent`, `TauCeti.PDE.parabolicShiftParent`,
  `TauCeti.PDE.parabolicIndex`: parent, time-shifted parent, and level-`k` index of a parabolic
  dyadic box.
* `TauCeti.PDE.measure_diff_biUnion_parabolicBox_eq_zero`: parabolic outer-regularity density lemma.
* `TauCeti.PDE.parabolic_ink_spots_covering`: parabolic ink-spots covering lemma with factor
  `7 / (7 + 3 * μ)`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

variable {n : ℕ}

/-! ### Parabolic dyadic boxes and basic geometry -/

/-- The time step `h_base * (2^k)^2` of a parabolic dyadic box of level `k`. -/
def parabolicStep (h_base : ℝ) (k : ℤ) : ℝ :=
  h_base * ((2 : ℝ) ^ k) ^ 2

/-- Defining equation for `parabolicStep`. -/
theorem parabolicStep_eq (h_base : ℝ) (k : ℤ) :
    parabolicStep h_base k = h_base * ((2 : ℝ) ^ k) ^ 2 := by
  rfl

/-- The parabolic time step `parabolicStep h_base k` is strictly positive when `0 < h_base`. -/
theorem parabolicStep_pos {h_base : ℝ} (hh : 0 < h_base) (k : ℤ) :
    0 < parabolicStep h_base k := by
  rw [parabolicStep_eq]
  positivity

/-- Increasing the level by `1` multiplies the parabolic time step by `4`. -/
theorem parabolicStep_add_one (h_base : ℝ) (k : ℤ) :
    parabolicStep h_base (k + 1) = 4 * parabolicStep h_base k := by
  rw [parabolicStep_eq, parabolicStep_eq, zpow_add_one₀ two_ne_zero]
  ring

/-- The parabolic time step `parabolicStep h_base` is monotone in the level when `0 < h_base`. -/
theorem parabolicStep_mono {h_base : ℝ} (hh : 0 < h_base) {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    parabolicStep h_base k₁ ≤ parabolicStep h_base k₂ := by
  rw [parabolicStep_eq, parabolicStep_eq]
  have h2 : (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ k₂ := zpow_le_zpow_right₀ one_le_two h
  have hsq : ((2 : ℝ) ^ k₁) ^ 2 ≤ ((2 : ℝ) ^ k₂) ^ 2 := by
    nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) k₁]
  exact mul_le_mul_of_nonneg_left hsq hh.le

/-- The time interval `[j h_k, (j + 1) h_k)` of a parabolic dyadic box of level `k` and time
index `j`. -/
def parabolicTimeInterval (h_base : ℝ) (k j : ℤ) : Set ℝ :=
  Ico ((j : ℝ) * parabolicStep h_base k) (((j : ℝ) + 1) * parabolicStep h_base k)

/-- Defining equation for `parabolicTimeInterval`. -/
theorem parabolicTimeInterval_eq (h_base : ℝ) (k j : ℤ) :
    parabolicTimeInterval h_base k j =
      Ico ((j : ℝ) * parabolicStep h_base k) (((j : ℝ) + 1) * parabolicStep h_base k) := by
  rfl

/-- Membership criterion for the half-open time interval `parabolicTimeInterval h_base k j`. -/
@[simp]
theorem mem_parabolicTimeInterval {h_base : ℝ} {k j : ℤ} {t : ℝ} :
    t ∈ parabolicTimeInterval h_base k j ↔
      (j : ℝ) * parabolicStep h_base k ≤ t ∧ t < ((j : ℝ) + 1) * parabolicStep h_base k := by
  rfl

/-- For `0 < h_base`, `t ∈ parabolicTimeInterval h_base k j` if and only if
`⌊t / parabolicStep h_base k⌋ = j`. -/
theorem mem_parabolicTimeInterval_iff_floor {h_base : ℝ} (hh : 0 < h_base) {k j : ℤ} {t : ℝ} :
    t ∈ parabolicTimeInterval h_base k j ↔ ⌊t / parabolicStep h_base k⌋ = j := by
  have hk := parabolicStep_pos hh k
  rw [mem_parabolicTimeInterval, Int.floor_eq_iff, le_div_iff₀ hk, div_lt_iff₀ hk]

/-- Every parabolic time interval `parabolicTimeInterval h_base k j` is measurable. -/
theorem measurableSet_parabolicTimeInterval (h_base : ℝ) (k j : ℤ) :
    MeasurableSet (parabolicTimeInterval h_base k j) :=
  measurableSet_Ico

/-- Every parabolic time interval `parabolicTimeInterval h_base k j` is nonempty when
`0 < h_base`. -/
theorem parabolicTimeInterval_nonempty {h_base : ℝ} (hh : 0 < h_base) (k j : ℤ) :
    (parabolicTimeInterval h_base k j).Nonempty := by
  refine ⟨(j : ℝ) * parabolicStep h_base k, le_rfl, ?_⟩
  nlinarith [parabolicStep_pos hh k]

/-- The one-dimensional Lebesgue measure of `parabolicTimeInterval h_base k j` equals
`ENNReal.ofReal (parabolicStep h_base k)`. -/
theorem volume_parabolicTimeInterval (h_base : ℝ) (k j : ℤ) :
    volume (parabolicTimeInterval h_base k j) = ENNReal.ofReal (parabolicStep h_base k) := by
  rw [parabolicTimeInterval_eq, Real.volume_Ico]
  congr 1
  ring

/-- The parabolic dyadic box `Q(k, m) × [j h_k, (j + 1) h_k)` indexed by `q = (k, m, j)`. -/
def parabolicBox (h_base : ℝ) (q : ℤ × (Fin n → ℤ) × ℤ) : Set ((Fin n → ℝ) × ℝ) :=
  dyadicCube q.1 q.2.1 ×ˢ parabolicTimeInterval h_base q.1 q.2.2

/-- Defining equation for `parabolicBox`. -/
theorem parabolicBox_eq (h_base : ℝ) (q : ℤ × (Fin n → ℤ) × ℤ) :
    parabolicBox h_base q = dyadicCube q.1 q.2.1 ×ˢ parabolicTimeInterval h_base q.1 q.2.2 := by
  rfl

/-- Membership criterion for a parabolic dyadic box `parabolicBox h_base q`. -/
@[simp]
theorem mem_parabolicBox {h_base : ℝ} {q : ℤ × (Fin n → ℤ) × ℤ} {z : (Fin n → ℝ) × ℝ} :
    z ∈ parabolicBox h_base q ↔
      z.1 ∈ dyadicCube q.1 q.2.1 ∧ z.2 ∈ parabolicTimeInterval h_base q.1 q.2.2 := by
  rfl

/-- Every parabolic dyadic box `parabolicBox h_base q` is measurable. -/
theorem measurableSet_parabolicBox (h_base : ℝ) (q : ℤ × (Fin n → ℤ) × ℤ) :
    MeasurableSet (parabolicBox h_base q) :=
  (measurableSet_dyadicCube q.1 q.2.1).prod (measurableSet_parabolicTimeInterval h_base q.1 q.2.2)

/-- Every parabolic dyadic box `parabolicBox h_base q` is nonempty when `0 < h_base`. -/
theorem parabolicBox_nonempty {h_base : ℝ} (hh : 0 < h_base) (q : ℤ × (Fin n → ℤ) × ℤ) :
    (parabolicBox h_base q).Nonempty :=
  (dyadicCube_nonempty q.1 q.2.1).prod (parabolicTimeInterval_nonempty hh q.1 q.2.2)

/-- The Lebesgue volume of a level-`q.1` parabolic dyadic box equals
`ENNReal.ofReal (h_base * ((2 : ℝ) ^ q.1) ^ (n + 2))`. -/
theorem volume_parabolicBox (h_base : ℝ) (q : ℤ × (Fin n → ℤ) × ℤ) :
    volume (parabolicBox h_base q) = ENNReal.ofReal (h_base * ((2 : ℝ) ^ q.1) ^ (n + 2)) := by
  rw [parabolicBox_eq, Measure.volume_eq_prod, Measure.prod_prod, volume_dyadicCube,
    volume_parabolicTimeInterval, parabolicStep_eq, Fintype.card_fin,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Every parabolic dyadic box has strictly positive Lebesgue volume when `0 < h_base`. -/
theorem volume_parabolicBox_pos {h_base : ℝ} (hh : 0 < h_base) (q : ℤ × (Fin n → ℤ) × ℤ) :
    0 < volume (parabolicBox h_base q) := by
  rw [volume_parabolicBox]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- Every parabolic dyadic box has finite Lebesgue volume. -/
theorem volume_parabolicBox_ne_top (h_base : ℝ) (q : ℤ × (Fin n → ℤ) × ℤ) :
    volume (parabolicBox h_base q) ≠ ∞ := by
  rw [volume_parabolicBox]
  exact ENNReal.ofReal_ne_top

/-- Increasing the level by `1` multiplies the Lebesgue volume of a parabolic dyadic box by
`2 ^ (n + 2)`. -/
theorem volume_parabolicBox_add_one (h_base : ℝ)
    (k : ℤ) (m m' : Fin n → ℤ) (j j' : ℤ) :
    volume (parabolicBox h_base (k + 1, m', j')) =
      (2 : ℝ≥0∞) ^ (n + 2) * volume (parabolicBox h_base (k, m, j)) := by
  rw [volume_parabolicBox, volume_parabolicBox, zpow_add_one₀ two_ne_zero, mul_pow]
  have hpow : ((2 : ℝ≥0∞) ^ (n + 2)) = ENNReal.ofReal ((2 : ℝ) ^ (n + 2)) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The parent of a parabolic dyadic box: spatial level increases by `1`, spatial index halves,
and time index divides by `4`. -/
def parabolicParent (q : ℤ × (Fin n → ℤ) × ℤ) : ℤ × (Fin n → ℤ) × ℤ :=
  (q.1 + 1, fun i ↦ q.2.1 i / 2, q.2.2 / 4)

/-- Defining equation for `parabolicParent`. -/
@[simp]
theorem parabolicParent_eq (q : ℤ × (Fin n → ℤ) × ℤ) :
    parabolicParent q = (q.1 + 1, fun i ↦ q.2.1 i / 2, q.2.2 / 4) := by
  rfl

/-- The time-shifted parent of a parabolic dyadic box: the parent box shifted forward by one
parent time step. -/
def parabolicShiftParent (q : ℤ × (Fin n → ℤ) × ℤ) : ℤ × (Fin n → ℤ) × ℤ :=
  (q.1 + 1, fun i ↦ q.2.1 i / 2, q.2.2 / 4 + 1)

/-- Defining equation for `parabolicShiftParent`. -/
@[simp]
theorem parabolicShiftParent_eq (q : ℤ × (Fin n → ℤ) × ℤ) :
    parabolicShiftParent q = (q.1 + 1, fun i ↦ q.2.1 i / 2, q.2.2 / 4 + 1) := by
  rfl

/-- The index `(k, m, j)` of the unique level-`k` parabolic dyadic box containing `z`. -/
def parabolicIndex (h_base : ℝ) (k : ℤ) (z : (Fin n → ℝ) × ℝ) : ℤ × (Fin n → ℤ) × ℤ :=
  (k, dyadicIndex k z.1, ⌊z.2 / parabolicStep h_base k⌋)

/-- Defining equation for `parabolicIndex`. -/
theorem parabolicIndex_def (h_base : ℝ) (k : ℤ) (z : (Fin n → ℝ) × ℝ) :
    parabolicIndex h_base k z = (k, dyadicIndex k z.1, ⌊z.2 / parabolicStep h_base k⌋) := by
  rfl

/-- For `0 < h_base`, `z` belongs to `parabolicBox h_base q` if and only if
`parabolicIndex h_base q.1 z = q`. -/
theorem mem_parabolicBox_iff_parabolicIndex {h_base : ℝ} (hh : 0 < h_base)
    {q : ℤ × (Fin n → ℤ) × ℤ} {z : (Fin n → ℝ) × ℝ} :
    z ∈ parabolicBox h_base q ↔ parabolicIndex h_base q.1 z = q := by
  rw [mem_parabolicBox, mem_dyadicCube, mem_parabolicTimeInterval_iff_floor hh, parabolicIndex_def]
  constructor
  · rintro ⟨h1, h2⟩
    rcases q with ⟨k, m, j⟩
    exact Prod.ext rfl (Prod.ext h1 h2)
  · intro h
    have h1 : dyadicIndex q.1 z.1 = q.2.1 := congrArg (fun p ↦ p.2.1) h
    have h2 : ⌊z.2 / parabolicStep h_base q.1⌋ = q.2.2 := congrArg (fun p ↦ p.2.2) h
    exact ⟨h1, h2⟩

/-- For `0 < h_base`, every point `z` belongs to the level-`k` parabolic dyadic box indexed by
`parabolicIndex h_base k z`. -/
theorem mem_parabolicBox_parabolicIndex {h_base : ℝ} (hh : 0 < h_base) (k : ℤ)
    (z : (Fin n → ℝ) × ℝ) :
    z ∈ parabolicBox h_base (parabolicIndex h_base k z) :=
  (mem_parabolicBox_iff_parabolicIndex hh).2 rfl

private lemma floor_div_parabolicStep_add_one {h_base : ℝ} (k : ℤ) (t : ℝ) :
    ⌊t / parabolicStep h_base (k + 1)⌋ = ⌊t / parabolicStep h_base k⌋ / 4 := by
  rw [parabolicStep_add_one, mul_comm 4, ← div_div]
  exact_mod_cast Int.floor_div_natCast (t / parabolicStep h_base k) 4

/-- The level-`(k + 1)` parabolic index of `z` is the parent of its level-`k` parabolic index. -/
theorem parabolicIndex_add_one (h_base : ℝ) (k : ℤ) (z : (Fin n → ℝ) × ℝ) :
    parabolicIndex h_base (k + 1) z = parabolicParent (parabolicIndex h_base k z) := by
  simp only [parabolicIndex_def, parabolicParent_eq, dyadicIndex_add_one,
    floor_div_parabolicStep_add_one]

/-- For `0 < h_base`, every parabolic dyadic box is contained in its parent box. -/
theorem parabolicBox_subset_parabolicParent {h_base : ℝ} (hh : 0 < h_base)
    (q : ℤ × (Fin n → ℤ) × ℤ) :
    parabolicBox h_base q ⊆ parabolicBox h_base (parabolicParent q) := by
  intro z hz
  have hq : parabolicIndex h_base q.1 z = q := (mem_parabolicBox_iff_parabolicIndex hh).1 hz
  have hparent : parabolicIndex h_base (q.1 + 1) z = parabolicParent q := by
    rw [parabolicIndex_add_one, hq]
  exact (mem_parabolicBox_iff_parabolicIndex hh).2 hparent

/-- Points sharing the same level-`k₁` parabolic index also share the same parabolic index at
every coarser level `k₂ ≥ k₁`. -/
theorem parabolicIndex_eq_of_le {h_base : ℝ} {k₁ k₂ : ℤ} (h : k₁ ≤ k₂)
    {z₁ z₂ : (Fin n → ℝ) × ℝ}
    (hz : parabolicIndex h_base k₁ z₁ = parabolicIndex h_base k₁ z₂) :
    parabolicIndex h_base k₂ z₁ = parabolicIndex h_base k₂ z₂ := by
  induction k₂, h using Int.leInduction with
  | base => exact hz
  | succ k _ ih => rw [parabolicIndex_add_one, parabolicIndex_add_one, ih]

/-- For `0 < h_base`, if `z ∈ parabolicBox h_base q` and `q.1 ≤ k`, then `parabolicBox h_base q`
is contained in the level-`k` parabolic dyadic box containing `z`. -/
theorem parabolicBox_subset_parabolicBox {h_base : ℝ} (hh : 0 < h_base)
    {k : ℤ} {q : ℤ × (Fin n → ℤ) × ℤ} {z : (Fin n → ℝ) × ℝ}
    (hle : q.1 ≤ k) (hz : z ∈ parabolicBox h_base q) :
    parabolicBox h_base q ⊆ parabolicBox h_base (parabolicIndex h_base k z) := by
  intro w hw
  have hqz : parabolicIndex h_base q.1 z = q := (mem_parabolicBox_iff_parabolicIndex hh).1 hz
  have hqw : parabolicIndex h_base q.1 w = q := (mem_parabolicBox_iff_parabolicIndex hh).1 hw
  exact (mem_parabolicBox_iff_parabolicIndex hh).2
    (parabolicIndex_eq_of_le hle (hqw.trans hqz.symm))

/-- For `0 < h_base`, two parabolic dyadic boxes at the same level are disjoint if and only if
their indices are distinct. -/
theorem disjoint_parabolicBox_of_eq_level {h_base : ℝ} (hh : 0 < h_base)
    {q₁ q₂ : ℤ × (Fin n → ℤ) × ℤ} (hlevel : q₁.1 = q₂.1) :
    Disjoint (parabolicBox h_base q₁) (parabolicBox h_base q₂) ↔ q₁ ≠ q₂ := by
  refine ⟨fun hd heq ↦ ?_, fun hne ↦ Set.disjoint_left.2 fun z h1 h2 ↦ ?_⟩
  · subst heq
    exact (parabolicBox_nonempty hh q₁).ne_empty (disjoint_self.1 hd)
  · have e1 := (mem_parabolicBox_iff_parabolicIndex hh).1 h1
    have e2 := (mem_parabolicBox_iff_parabolicIndex hh).1 h2
    rw [← hlevel] at e2
    exact hne (e1.symm.trans e2)

/-- Parabolic dyadic dichotomy: for `0 < h_base` and `q₁.1 ≤ q₂.1`, either
`parabolicBox h_base q₁ ⊆ parabolicBox h_base q₂` or the two boxes are disjoint. -/
theorem parabolicBox_subset_or_disjoint {h_base : ℝ} (hh : 0 < h_base)
    {q₁ q₂ : ℤ × (Fin n → ℤ) × ℤ} (hle : q₁.1 ≤ q₂.1) :
    parabolicBox h_base q₁ ⊆ parabolicBox h_base q₂ ∨
      Disjoint (parabolicBox h_base q₁) (parabolicBox h_base q₂) := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨z, hz1, hz2⟩
  have heq : parabolicIndex h_base q₂.1 z = q₂ := (mem_parabolicBox_iff_parabolicIndex hh).1 hz2
  rw [← heq]
  exact parabolicBox_subset_parabolicBox hh hle hz1

/-- For `0 < h_base`, inclusion of parabolic dyadic boxes implies monotonicity of their levels. -/
theorem level_le_of_parabolicBox_subset {h_base : ℝ} (hh : 0 < h_base)
    {q₁ q₂ : ℤ × (Fin n → ℤ) × ℤ} (hsub : parabolicBox h_base q₁ ⊆ parabolicBox h_base q₂) :
    q₁.1 ≤ q₂.1 := by
  have hvol : volume (parabolicBox h_base q₁) ≤ volume (parabolicBox h_base q₂) :=
    measure_mono hsub
  rw [volume_parabolicBox, volume_parabolicBox,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  have hpow : ((2 : ℝ) ^ q₁.1) ^ (n + 2) ≤ ((2 : ℝ) ^ q₂.1) ^ (n + 2) :=
    le_of_mul_le_mul_left hvol hh
  by_contra hlt
  push Not at hlt
  have h2lt : (2 : ℝ) ^ q₂.1 < (2 : ℝ) ^ q₁.1 := zpow_lt_zpow_right₀ one_lt_two hlt
  have hpowlt : ((2 : ℝ) ^ q₂.1) ^ (n + 2) < ((2 : ℝ) ^ q₁.1) ^ (n + 2) :=
    pow_lt_pow_left₀ h2lt (by positivity) (by positivity)
  linarith

/-! ### Bounded levels and maximal parabolic boxes -/

/-- For `0 < h_base`, `δ ≠ 0`, and finite `a`, the levels of all parabolic dyadic boxes satisfying
`δ * volume (parabolicBox h_base q) < a` are uniformly bounded above. -/
theorem exists_forall_lt_of_mul_volume_parabolicBox_lt {h_base : ℝ} (hh : 0 < h_base)
    {a δ : ℝ≥0∞} (hδ : δ ≠ 0) (ha : a ≠ ∞) :
    ∃ N : ℤ, ∀ q : ℤ × (Fin n → ℤ) × ℤ, δ * volume (parabolicBox h_base q) < a → q.1 < N := by
  have htend : Tendsto (fun k : ℤ ↦ ENNReal.ofReal (h_base * ((2 : ℝ) ^ k) ^ (n + 2)))
      atTop (𝓝 ∞) := by
    refine ENNReal.tendsto_ofReal_atTop.comp ?_
    refine Tendsto.const_mul_atTop hh ?_
    refine (tendsto_pow_atTop (by positivity : n + 2 ≠ 0)).comp ?_
    refine tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ zpow_le_zpow_right₀ one_le_two h) fun b ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt b
    exact ⟨m, hm.le.trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  have hmul : Tendsto (fun k : ℤ ↦ δ * ENNReal.ofReal (h_base * ((2 : ℝ) ^ k) ^ (n + 2)))
      atTop (𝓝 ∞) := by
    have h := ENNReal.Tendsto.const_mul (a := δ) htend (.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top hδ] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hmul).1 a ha.lt_top)
  refine ⟨N, fun q hq ↦ lt_of_not_ge fun hNq ↦ ?_⟩
  have hlt := hN q.1 hNq
  rw [volume_parabolicBox] at hq
  exact (hlt.trans hq).false

/-- Maximal-box extraction: for `0 < h_base`, any family `T` of parabolic dyadic box indices with
levels bounded above by `N` admits a pairwise-disjoint subfamily `T' ⊆ T` of inclusion-maximal
boxes covering every box in `T`. -/
theorem exists_subset_pairwiseDisjoint_forall_parabolicBox_subset {h_base : ℝ} (hh : 0 < h_base)
    {T : Set (ℤ × (Fin n → ℤ) × ℤ)} {N : ℤ} (hT : ∀ q ∈ T, q.1 ≤ N) :
    ∃ T' ⊆ T, T'.PairwiseDisjoint (parabolicBox h_base) ∧
      (∀ q ∈ T, ∃ q' ∈ T', parabolicBox h_base q ⊆ parabolicBox h_base q') ∧
      (∀ q' ∈ T', ∀ q ∈ T, parabolicBox h_base q' ⊆ parabolicBox h_base q → q = q') := by
  let T' : Set (ℤ × (Fin n → ℤ) × ℤ) :=
    {q ∈ T | ∀ q' ∈ T, parabolicBox h_base q ⊆ parabolicBox h_base q' → q'.1 ≤ q.1}
  have heq_of_sub : ∀ q' ∈ T', ∀ q ∈ T,
      parabolicBox h_base q' ⊆ parabolicBox h_base q → q = q' := by
    intro q' hq' q hq hsub
    have hle1 : q'.1 ≤ q.1 := level_le_of_parabolicBox_subset hh hsub
    have hle2 : q.1 ≤ q'.1 := hq'.2 q hq hsub
    have hlev : q.1 = q'.1 := le_antisymm hle2 hle1
    by_contra hne
    have hd : Disjoint (parabolicBox h_base q) (parabolicBox h_base q') :=
      (disjoint_parabolicBox_of_eq_level hh hlev).2 hne
    exact (parabolicBox_nonempty hh q').ne_empty (hd.symm.eq_bot_of_le hsub)
  refine ⟨T', sep_subset _ _, ?_, fun q hq ↦ ?_, heq_of_sub⟩
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases le_total q₁.1 q₂.1 with hle | hle
    · refine (parabolicBox_subset_or_disjoint hh hle).resolve_left fun hsub ↦ ?_
      exact hne (heq_of_sub q₁ hq₁ q₂ hq₂.1 hsub).symm
    · refine ((parabolicBox_subset_or_disjoint hh hle).resolve_left fun hsub ↦ ?_).symm
      exact hne (heq_of_sub q₂ hq₂ q₁ hq₁.1 hsub)
  · obtain ⟨j₀, ⟨q₀, hq₀T, rfl, hq₀sub⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := fun j ↦ ∃ q' ∈ T, q'.1 = j ∧ parabolicBox h_base q ⊆ parabolicBox h_base q')
      ⟨N, fun j ⟨q', hq', hqj, _⟩ ↦ hqj ▸ hT q' hq'⟩ ⟨q.1, q, hq, rfl, subset_rfl⟩
    exact ⟨q₀, ⟨hq₀T, fun q' hq' hsub ↦ hmax _ ⟨q', hq', rfl, hq₀sub.trans hsub⟩⟩, hq₀sub⟩

/-! ### Outer-regularity parabolic density lemma -/

private lemma exists_level_parabolicBox_subset_ball {h_base : ℝ} (hh : 0 < h_base)
    {z : (Fin n → ℝ) × ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℤ, parabolicBox h_base (parabolicIndex h_base k z) ⊆ ball z ε := by
  have htend : Tendsto (fun k : ℤ ↦ (2 : ℝ) ^ k) atBot (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, Real.rpow_intCast] using
      (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
        ((tendsto_intCast_atBot_iff (R := ℝ)).2 tendsto_id)
  have hpos : 0 < min (min ε (ε / h_base)) 1 := by positivity
  obtain ⟨k, hk_all⟩ := eventually_atBot.1 ((tendsto_order.1 htend).2 _ hpos)
  have hk : (2 : ℝ) ^ k < min (min ε (ε / h_base)) 1 := hk_all k le_rfl
  have hk_lt_eps : (2 : ℝ) ^ k < ε := hk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hk_lt_div : (2 : ℝ) ^ k < ε / h_base :=
    hk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hk_lt_one : (2 : ℝ) ^ k < 1 := hk.trans_le (min_le_right _ _)
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (two_pos : (0 : ℝ) < 2) k
  have hstep_lt : parabolicStep h_base k < ε := by
    rw [parabolicStep_eq]
    have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ (2 : ℝ) ^ k := by nlinarith
    have hmul : h_base * (2 : ℝ) ^ k < ε := (lt_div_iff₀' hh).1 hk_lt_div
    nlinarith
  refine ⟨k, fun w hw ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  have hz := mem_parabolicBox_parabolicIndex hh k z
  refine ⟨(dist_lt_of_mem_dyadicCube hw.1 hz.1).trans hk_lt_eps, ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hw2 := mem_parabolicTimeInterval.1 hw.2
  have hz2 := mem_parabolicTimeInterval.1 hz.2
  have hk1 : (parabolicIndex h_base k z).1 = k := rfl
  rw [hk1] at hw2 hz2
  constructor <;> linarith

/-- Points of `E` outside all parabolic dyadic boxes of density `> δ` (`δ < 1`) form a null set. -/
theorem measure_diff_biUnion_parabolicBox_eq_zero {h_base : ℝ} (hh : 0 < h_base)
    {E : Set ((Fin n → ℝ) × ℝ)} (hE : MeasurableSet E) (hE_fin : volume E ≠ ∞)
    {δ : ℝ≥0∞} (hδ1 : δ < 1) :
    volume (E \ ⋃ q ∈ {q : ℤ × (Fin n → ℤ) × ℤ |
      δ * volume (parabolicBox h_base q) < volume (E ∩ parabolicBox h_base q)},
      parabolicBox h_base q) = 0 := by
  let S : Set (ℤ × (Fin n → ℤ) × ℤ) :=
    {q | δ * volume (parabolicBox h_base q) < volume (E ∩ parabolicBox h_base q)}
  let A : Set ((Fin n → ℝ) × ℝ) := E \ ⋃ q ∈ S, parabolicBox h_base q
  have hA_meas : MeasurableSet A :=
    hE.diff (MeasurableSet.biUnion (to_countable S) fun q _ ↦ measurableSet_parabolicBox h_base q)
  have hA_fin : volume A ≠ ∞ := ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset)
  have hbound : ∀ r : ℝ≥0∞, volume A < r → r ≠ ∞ → volume A ≤ δ * r := by
    intro r hAr hr_fin
    obtain ⟨G, hAG, hGopen, hGr⟩ := A.exists_isOpen_lt_of_lt r hAr
    let T : Set (ℤ × (Fin n → ℤ) × ℤ) :=
      {q | parabolicBox h_base q ⊆ G ∧ (A ∩ parabolicBox h_base q).Nonempty}
    obtain ⟨N, hN⟩ := exists_forall_lt_of_mul_volume_parabolicBox_lt (n := n) hh
      (a := r) (δ := 1) one_ne_zero hr_fin
    have hT_bdd : ∀ q ∈ T, q.1 ≤ N := fun q hq ↦ by
      refine (hN q ?_).le
      rw [one_mul]
      exact (measure_mono hq.1).trans_lt hGr
    obtain ⟨T', hT'sub, hT'disj, hT'cov, _⟩ :=
      exists_subset_pairwiseDisjoint_forall_parabolicBox_subset hh hT_bdd
    have hA_cov : A ⊆ ⋃ q ∈ T', parabolicBox h_base q := by
      intro z hz
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hGopen z (hAG hz)
      obtain ⟨k, hk⟩ := exists_level_parabolicBox_subset_ball hh hε
      have hqT : parabolicIndex h_base k z ∈ T :=
        ⟨hk.trans hball, ⟨z, hz, mem_parabolicBox_parabolicIndex hh k z⟩⟩
      obtain ⟨q', hq'T', hsub⟩ := hT'cov _ hqT
      exact mem_biUnion hq'T' (hsub (mem_parabolicBox_parabolicIndex hh k z))
    have hnotS : ∀ q ∈ T', q ∉ S := by
      intro q hq hqS
      obtain ⟨z, hzA, hzq⟩ := (hT'sub hq).2
      exact hzA.2 (mem_biUnion hqS hzq)
    have hA_eq : A = ⋃ q ∈ T', A ∩ parabolicBox h_base q := by
      ext z
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hz ↦ by
        obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hA_cov hz)
        exact ⟨q, hq, hz, hzq⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
    have hdisj_inter : T'.PairwiseDisjoint (fun q ↦ A ∩ parabolicBox h_base q) :=
      hT'disj.mono fun _ ↦ inter_subset_right
    calc volume A
        = volume (⋃ q ∈ T', A ∩ parabolicBox h_base q) := by rw [← hA_eq]
      _ = ∑' q : T', volume (A ∩ parabolicBox h_base q.1) :=
            measure_biUnion (to_countable T') hdisj_inter
              (fun q _ ↦ hA_meas.inter (measurableSet_parabolicBox h_base q))
      _ ≤ ∑' q : T', δ * volume (parabolicBox h_base q.1) := by
            refine tsum_le_tsum fun q ↦ ?_
            have hle1 : volume (A ∩ parabolicBox h_base q.1) ≤
                volume (E ∩ parabolicBox h_base q.1) :=
              measure_mono (inter_subset_inter_left _ sdiff_subset)
            have hle2 : volume (E ∩ parabolicBox h_base q.1) ≤
                δ * volume (parabolicBox h_base q.1) := not_lt.1 (hnotS q.1 q.2)
            exact hle1.trans hle2
      _ = δ * ∑' q : T', volume (parabolicBox h_base q.1) := by rw [ENNReal.tsum_mul_left]
      _ = δ * volume (⋃ q ∈ T', parabolicBox h_base q) := by
            rw [measure_biUnion (to_countable T') hT'disj
              (fun q _ ↦ measurableSet_parabolicBox h_base q)]
      _ ≤ δ * volume G := by
            gcongr
            exact iUnion₂_subset fun q hq ↦ (hT'sub hq).1
      _ ≤ δ * r := by gcongr
  by_contra hA0
  by_cases hδ0 : δ = 0
  · have hle := hbound (volume A + 1)
      (ENNReal.lt_add_right hA_fin one_ne_zero)
      (ENNReal.add_ne_top.2 ⟨hA_fin, ENNReal.one_ne_top⟩)
    rw [hδ0, zero_mul, nonpos_iff_eq_zero] at hle
    exact hA0 hle
  · have hδ_ne_top : δ ≠ ∞ := ne_top_of_lt (hδ1.trans ENNReal.one_lt_top)
    have hinv_gt : 1 < δ⁻¹ := by
      have hmul : δ * 1 < δ * δ⁻¹ := by
        rw [mul_one, ENNReal.mul_inv_cancel hδ0 hδ_ne_top]
        exact hδ1
      exact lt_of_mul_lt_mul_left hmul bot_le
    have hlt : volume A < δ⁻¹ * volume A := by
      simpa only [one_mul] using ENNReal.mul_lt_mul_left hA0 hA_fin hinv_gt
    obtain ⟨r, hAr, hrlt⟩ := exists_between hlt
    have hr_fin : r ≠ ∞ :=
      ne_top_of_lt (hrlt.trans (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hδ0) hA_fin).lt_top)
    have hle := hbound r hAr hr_fin
    have hstrict : δ * r < δ * (δ⁻¹ * volume A) := ENNReal.mul_lt_mul_right hδ0 hδ_ne_top hrlt
    rw [← mul_assoc, ENNReal.mul_inv_cancel hδ0 hδ_ne_top, one_mul] at hstrict
    exact (hle.trans_lt hstrict).false

/-! ### Fiberwise time-interval estimate and the parabolic ink-spots lemma -/

private lemma right_endpoint_eq_left_endpoint_of_disjoint_shift {h_base : ℝ} (hh : 0 < h_base)
    {m₁ m₂ : ℤ × (Fin n → ℤ) × ℤ}
    (hdisj : Disjoint (parabolicTimeInterval h_base m₁.1 m₁.2.2)
      (parabolicTimeInterval h_base m₂.1 m₂.2.2))
    (hsub : parabolicTimeInterval h_base m₁.1 (m₁.2.2 + 1) ⊆
      parabolicTimeInterval h_base m₂.1 m₂.2.2) :
    ((m₁.2.2 : ℝ) + 1) * parabolicStep h_base m₁.1 =
      (m₂.2.2 : ℝ) * parabolicStep h_base m₂.1 := by
  have h1 := parabolicStep_pos hh m₁.1
  have h2 := parabolicStep_pos hh m₂.1
  have hmem : ((m₁.2.2 : ℝ) + 1) * parabolicStep h_base m₁.1 ∈
      parabolicTimeInterval h_base m₂.1 m₂.2.2 := by
    refine hsub ?_
    rw [mem_parabolicTimeInterval]
    push_cast
    constructor <;> nlinarith
  have hle : (m₂.2.2 : ℝ) * parabolicStep h_base m₂.1 ≤
      ((m₁.2.2 : ℝ) + 1) * parabolicStep h_base m₁.1 := (mem_parabolicTimeInterval.1 hmem).1
  refine le_antisymm ?_ hle
  by_contra hlt
  push Not at hlt
  let a := max ((m₁.2.2 : ℝ) * parabolicStep h_base m₁.1)
    ((m₂.2.2 : ℝ) * parabolicStep h_base m₂.1)
  let b := ((m₁.2.2 : ℝ) + 1) * parabolicStep h_base m₁.1
  have ha1 : (m₁.2.2 : ℝ) * parabolicStep h_base m₁.1 ≤ a := le_max_left _ _
  have ha2 : (m₂.2.2 : ℝ) * parabolicStep h_base m₂.1 ≤ a := le_max_right _ _
  have hab : a < b := max_lt (by nlinarith) hlt
  have hmid1 : (a + b) / 2 ∈ parabolicTimeInterval h_base m₁.1 m₁.2.2 := by
    rw [mem_parabolicTimeInterval]
    exact ⟨by linarith, by linarith⟩
  have hmid2 : (a + b) / 2 ∈ parabolicTimeInterval h_base m₂.1 m₂.2.2 := by
    rw [mem_parabolicTimeInterval]
    exact ⟨by linarith, by linarith [(mem_parabolicTimeInterval.1 hmem).2]⟩
  exact Set.disjoint_left.1 hdisj hmid1 hmid2

private lemma eq_of_disjoint_same_right_endpoint {h_base : ℝ} (hh : 0 < h_base)
    {m₁ m₂ : ℤ × (Fin n → ℤ) × ℤ}
    (hdisj : Disjoint (parabolicTimeInterval h_base m₁.1 m₁.2.2)
      (parabolicTimeInterval h_base m₂.1 m₂.2.2))
    (hr : ((m₁.2.2 : ℝ) + 1) * parabolicStep h_base m₁.1 =
      ((m₂.2.2 : ℝ) + 1) * parabolicStep h_base m₂.1) : False := by
  have h1 := parabolicStep_pos hh m₁.1
  have h2 := parabolicStep_pos hh m₂.1
  let a := max ((m₁.2.2 : ℝ) * parabolicStep h_base m₁.1)
    ((m₂.2.2 : ℝ) * parabolicStep h_base m₂.1)
  let b := ((m₁.2.2 : ℝ) + 1) * parabolicStep h_base m₁.1
  have ha1 : (m₁.2.2 : ℝ) * parabolicStep h_base m₁.1 ≤ a := le_max_left _ _
  have ha2 : (m₂.2.2 : ℝ) * parabolicStep h_base m₂.1 ≤ a := le_max_right _ _
  have hab : a < b := max_lt (by nlinarith)
    (by change _ < ((m₁.2.2 : ℝ) + 1) * _; rw [hr]; nlinarith)
  have hmid1 : (a + b) / 2 ∈ parabolicTimeInterval h_base m₁.1 m₁.2.2 := by
    rw [mem_parabolicTimeInterval]
    exact ⟨by linarith, by linarith⟩
  have hmid2 : (a + b) / 2 ∈ parabolicTimeInterval h_base m₂.1 m₂.2.2 := by
    rw [mem_parabolicTimeInterval, ← hr]
    exact ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.1 hdisj hmid1 hmid2

private lemma tsum_indicator_volume_parabolicBox (h_base : ℝ)
    (A : Set (ℤ × (Fin n → ℤ) × ℤ)) :
    ∑' m : A, volume (parabolicBox h_base m.1) =
      ∫⁻ x : Fin n → ℝ, ∑' m : A,
        (dyadicCube m.1.1 m.1.2.1).indicator
          (fun _ ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2)) x := by
  rw [lintegral_tsum (f := fun (m : A) (x : Fin n → ℝ) ↦
    (dyadicCube m.1.1 m.1.2.1).indicator
      (fun _ ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2)) x)
    (fun m ↦ (measurable_const.indicator
      (measurableSet_dyadicCube m.1.1 m.1.2.1)).aemeasurable)]
  refine tsum_congr fun m ↦ ?_
  rw [lintegral_indicator (measurableSet_dyadicCube m.1.1 m.1.2.1), setLIntegral_const,
    parabolicBox_eq, Measure.volume_eq_prod, Measure.prod_prod, mul_comm]

/-- **Parabolic ink-spots covering lemma.**
If `E ⊆ F` with `E` measurable of finite volume, `0 < μ < 1`, and every parabolic dyadic box `Q`
meeting `E` in density strictly greater than `1 - μ` has its time-shifted parent `P̂(Q)` contained
in `F`, then `volume E ≤ (7 / (7 + 3 * μ)) * volume F`. -/
theorem parabolic_ink_spots_covering {h_base : ℝ} (hh : 0 < h_base)
    {E F : Set ((Fin n → ℝ) × ℝ)} (hE : MeasurableSet E) (hEF : E ⊆ F) (hE_fin : volume E ≠ ∞)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hspot : ∀ q : ℤ × (Fin n → ℤ) × ℤ,
      ENNReal.ofReal (1 - μ) * volume (parabolicBox h_base q) <
        volume (E ∩ parabolicBox h_base q) →
      parabolicBox h_base (parabolicShiftParent q) ⊆ F) :
    volume E ≤ ENNReal.ofReal (7 / (7 + 3 * μ)) * volume F := by
  let δ : ℝ≥0∞ := ENNReal.ofReal (1 - μ)
  have hδ0 : δ ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hδ1 : δ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
  have hδ_add : δ + ENNReal.ofReal μ = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hμ0.le]
    norm_num
  -- Step 1: Collect maximal dense boxes `S_max`.
  let S : Set (ℤ × (Fin n → ℤ) × ℤ) :=
    {q | δ * volume (parabolicBox h_base q) < volume (E ∩ parabolicBox h_base q)}
  obtain ⟨N, hN⟩ := exists_forall_lt_of_mul_volume_parabolicBox_lt (n := n) hh hδ0 hE_fin
  have hS_bdd : ∀ q ∈ S, q.1 ≤ N := fun q hq ↦
    (hN q (hq.trans_le (measure_mono inter_subset_left))).le
  obtain ⟨S_max, hSmax_sub, hSmax_disj, hSmax_cov, _⟩ :=
    exists_subset_pairwiseDisjoint_forall_parabolicBox_subset hh hS_bdd
  have hSmax_sum_fin : ∑' q : S_max, volume (parabolicBox h_base q.1) ≠ ∞ := by
    have hdisj_inter : S_max.PairwiseDisjoint (fun q ↦ E ∩ parabolicBox h_base q) :=
      hSmax_disj.mono fun _ ↦ inter_subset_right
    have hmul_le : δ * ∑' q : S_max, volume (parabolicBox h_base q.1) ≤ volume E := by
      rw [← ENNReal.tsum_mul_left]
      calc ∑' q : S_max, δ * volume (parabolicBox h_base q.1)
          ≤ ∑' q : S_max, volume (E ∩ parabolicBox h_base q.1) :=
            tsum_le_tsum fun q ↦ (hSmax_sub q.2).le
        _ = volume (⋃ q ∈ S_max, E ∩ parabolicBox h_base q) :=
            (measure_biUnion (to_countable S_max) hdisj_inter
              (fun q _ ↦ hE.inter (measurableSet_parabolicBox h_base q))).symm
        _ ≤ volume E := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_left)
    intro htop
    rw [htop, ENNReal.mul_top hδ0, top_le_iff] at hmul_le
    exact hE_fin hmul_le
  -- Step 2: Build parents `P`, shifted parents `B`, and maximal family `M ⊆ P ∪ B`.
  let P : Set (ℤ × (Fin n → ℤ) × ℤ) := parabolicParent '' S_max
  let B : Set (ℤ × (Fin n → ℤ) × ℤ) := parabolicShiftParent '' S_max
  let U : Set (ℤ × (Fin n → ℤ) × ℤ) := P ∪ B
  have hU_bdd : ∀ q ∈ U, q.1 ≤ N + 1 := by
    rintro q (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · have := hS_bdd r (hSmax_sub hr); rw [parabolicParent_eq]; omega
    · have := hS_bdd r (hSmax_sub hr); rw [parabolicShiftParent_eq]; omega
  obtain ⟨M, hM_sub, hM_disj, hM_cov, hM_max⟩ :=
    exists_subset_pairwiseDisjoint_forall_parabolicBox_subset hh hU_bdd
  let M_B : Set (ℤ × (Fin n → ℤ) × ℤ) := M ∩ B
  let M_P : Set (ℤ × (Fin n → ℤ) × ℤ) := M \ B
  have hE_le_M : volume E ≤ ∑' m : M, volume (parabolicBox h_base m.1) := by
    have hnull := measure_diff_biUnion_parabolicBox_eq_zero hh hE hE_fin hδ1
    have hsub : ⋃ q ∈ S, parabolicBox h_base q ⊆ ⋃ m ∈ M, parabolicBox h_base m := by
      refine iUnion₂_subset fun q hq ↦ ?_
      obtain ⟨r, hr, hqr⟩ := hSmax_cov q hq
      obtain ⟨m, hm, hpm⟩ := hM_cov (parabolicParent r) (Or.inl ⟨r, hr, rfl⟩)
      exact (hqr.trans (parabolicBox_subset_parabolicParent hh r)).trans
        (hpm.trans (subset_biUnion_of_mem hm))
    have hE_cov : volume E ≤ volume (⋃ m ∈ M, parabolicBox h_base m) := by
      calc volume E
          ≤ volume ((⋃ q ∈ S, parabolicBox h_base q) ∪
              (E \ ⋃ q ∈ S, parabolicBox h_base q)) :=
            measure_mono fun z hz ↦ by
              by_cases h : z ∈ ⋃ q ∈ S, parabolicBox h_base q
              · exact Or.inl h
              · exact Or.inr ⟨hz, h⟩
        _ ≤ volume (⋃ q ∈ S, parabolicBox h_base q) +
              volume (E \ ⋃ q ∈ S, parabolicBox h_base q) := measure_union_le _ _
        _ = volume (⋃ q ∈ S, parabolicBox h_base q) := by rw [hnull, add_zero]
        _ ≤ volume (⋃ m ∈ M, parabolicBox h_base m) := measure_mono hsub
    exact hE_cov.trans_eq (measure_biUnion (to_countable M) hM_disj
      (fun m _ ↦ measurableSet_parabolicBox h_base m))
  have hM_sum_fin : ∑' m : M, volume (parabolicBox h_base m.1) ≠ ∞ := by
    have hsub : ⋃ m ∈ M, parabolicBox h_base m ⊆
        ⋃ q ∈ S_max, (parabolicBox h_base (parabolicParent q) ∪
          parabolicBox h_base (parabolicShiftParent q)) := by
      refine iUnion₂_subset fun m hm ↦ ?_
      rcases hM_sub hm with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact subset_union_left.trans (subset_biUnion_of_mem
          (u := fun r ↦ parabolicBox h_base (parabolicParent r) ∪
            parabolicBox h_base (parabolicShiftParent r)) hq)
      · exact subset_union_right.trans (subset_biUnion_of_mem
          (u := fun r ↦ parabolicBox h_base (parabolicParent r) ∪
            parabolicBox h_base (parabolicShiftParent r)) hq)
    have hle : ∑' m : M, volume (parabolicBox h_base m.1) ≤
        ((2 : ℝ≥0∞) * 2 ^ (n + 2)) * ∑' q : S_max, volume (parabolicBox h_base q.1) := by
      calc ∑' m : M, volume (parabolicBox h_base m.1)
          = volume (⋃ m ∈ M, parabolicBox h_base m) :=
            (measure_biUnion (to_countable M) hM_disj
              (fun m _ ↦ measurableSet_parabolicBox h_base m)).symm
        _ ≤ volume (⋃ q ∈ S_max, (parabolicBox h_base (parabolicParent q) ∪
              parabolicBox h_base (parabolicShiftParent q))) := measure_mono hsub
        _ ≤ ∑' q : S_max, volume (parabolicBox h_base (parabolicParent q.1) ∪
              parabolicBox h_base (parabolicShiftParent q.1)) :=
            measure_biUnion_le volume (to_countable S_max) _
        _ ≤ ∑' q : S_max, ((2 : ℝ≥0∞) * 2 ^ (n + 2)) * volume (parabolicBox h_base q.1) := by
            refine tsum_le_tsum fun q ↦ ?_
            refine (measure_union_le _ _).trans ?_
            rw [parabolicParent_eq, parabolicShiftParent_eq,
              volume_parabolicBox_add_one h_base q.1.1 q.1.2.1 _ q.1.2.2 _,
              volume_parabolicBox_add_one h_base q.1.1 q.1.2.1 _ q.1.2.2 _,
              two_mul, add_mul]
        _ = ((2 : ℝ≥0∞) * 2 ^ (n + 2)) * ∑' q : S_max, volume (parabolicBox h_base q.1) := by
            rw [ENNReal.tsum_mul_left]
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp)))
      hSmax_sum_fin
  -- Step 3: No element of `M` belongs to `S`.
  have hM_not_S : ∀ m ∈ M, m ∉ S := by
    intro m hm hmS
    obtain ⟨q, hq, hmq⟩ := hSmax_cov m hmS
    have hsub : parabolicBox h_base m ⊆ parabolicBox h_base (parabolicParent q) :=
      hmq.trans (parabolicBox_subset_parabolicParent hh q)
    have heq := hM_max m hm (parabolicParent q) (Or.inl ⟨q, hq, rfl⟩) hsub
    have hlev : m.1 ≤ q.1 := level_le_of_parabolicBox_subset hh hmq
    have hlev' : m.1 = q.1 + 1 := congrArg Prod.fst heq.symm
    omega
  -- Step 4: Fiberwise Fubini/Tonelli bound `3 * ∑_{M_P} |m| ≤ 4 * ∑_{M_B} |m|`.
  let LP : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦
    ∑' m : M_P, (dyadicCube m.1.1 m.1.2.1).indicator
      (fun _ ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2)) x
  let LB : (Fin n → ℝ) → ℝ≥0∞ := fun x ↦
    ∑' m : M_B, (dyadicCube m.1.1 m.1.2.1).indicator
      (fun _ ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2)) x
  have hLP_int : ∫⁻ x, LP x = ∑' m : M_P, volume (parabolicBox h_base m.1) :=
    (tsum_indicator_volume_parabolicBox h_base M_P).symm
  have hLB_int : ∫⁻ x, LB x = ∑' m : M_B, volume (parabolicBox h_base m.1) :=
    (tsum_indicator_volume_parabolicBox h_base M_B).symm
  have hLP_int_fin : ∫⁻ x, LP x ≠ ∞ := by
    rw [hLP_int]
    refine ne_top_of_le_ne_top hM_sum_fin ?_
    let incl : M_P → M := fun m ↦ ⟨m.1, m.2.1⟩
    have hincl : Function.Injective incl := fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : M → _) hab)
    exact tsum_comp_le_tsum_of_injective hincl (fun m : M ↦ volume (parabolicBox h_base m.1))
  have hLP_ae_fin : ∀ᵐ x : Fin n → ℝ, LP x < ∞ :=
    ae_lt_top (Measurable.tsum fun m ↦
      measurable_const.indicator (measurableSet_dyadicCube m.1.1 m.1.2.1)) hLP_int_fin
  have hfiber : ∀ x : Fin n → ℝ, LP x < ∞ → 3 * LP x ≤ 4 * LB x := by
    intro x hx_fin
    let M_x : Set (ℤ × (Fin n → ℤ) × ℤ) := {m ∈ M | x ∈ dyadicCube m.1 m.2.1}
    let M_Px : Set (ℤ × (Fin n → ℤ) × ℤ) := {m ∈ M_P | x ∈ dyadicCube m.1 m.2.1}
    let M_Bx : Set (ℤ × (Fin n → ℤ) × ℤ) := {m ∈ M_B | x ∈ dyadicCube m.1 m.2.1}
    have hdisj_x : M_x.PairwiseDisjoint (fun m ↦ parabolicTimeInterval h_base m.1 m.2.2) := by
      intro m₁ hm₁ m₂ hm₂ hne
      refine Set.disjoint_left.2 fun t ht₁ ht₂ ↦ ?_
      exact Set.disjoint_left.1 (hM_disj hm₁.1 hm₂.1 hne)
        (show (x, t) ∈ parabolicBox h_base m₁ from ⟨hm₁.2, ht₁⟩)
        (show (x, t) ∈ parabolicBox h_base m₂ from ⟨hm₂.2, ht₂⟩)
    have hLP_eq : LP x = ∑' m : M_Px, volume (parabolicTimeInterval h_base m.1.1 m.1.2.2) := by
      change ∑' m : M_P, (dyadicCube m.1.1 m.1.2.1).indicator
        (fun _ ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2)) x = _
      rw [← tsum_subtype_eq_of_support_subset (s := {m : M_P | x ∈ dyadicCube m.1.1 m.1.2.1})
        (fun m hm ↦ by
          by_contra hx
          have hx' : x ∉ dyadicCube m.1.1 m.1.2.1 := hx
          exact hm (indicator_of_notMem hx' _))]
      let e : M_Px ≃ {m : M_P | x ∈ dyadicCube m.1.1 m.1.2.1} :=
        { toFun := fun m ↦ ⟨⟨m.1, m.2.1⟩, m.2.2⟩
          invFun := fun m ↦ ⟨m.1.1, m.1.2, m.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.tsum_eq e]
      exact tsum_congr fun m ↦ indicator_of_mem m.2.2 _
    have hLB_eq : LB x = ∑' m : M_Bx, volume (parabolicTimeInterval h_base m.1.1 m.1.2.2) := by
      change ∑' m : M_B, (dyadicCube m.1.1 m.1.2.1).indicator
        (fun _ ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2)) x = _
      rw [← tsum_subtype_eq_of_support_subset (s := {m : M_B | x ∈ dyadicCube m.1.1 m.1.2.1})
        (fun m hm ↦ by
          by_contra hx
          have hx' : x ∉ dyadicCube m.1.1 m.1.2.1 := hx
          exact hm (indicator_of_notMem hx' _))]
      let e : M_Bx ≃ {m : M_B | x ∈ dyadicCube m.1.1 m.1.2.1} :=
        { toFun := fun m ↦ ⟨⟨m.1, m.2.1⟩, m.2.2⟩
          invFun := fun m ↦ ⟨m.1.1, m.1.2, m.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.tsum_eq e]
      exact tsum_congr fun m ↦ indicator_of_mem m.2.2 _
    -- For each `m ∈ M_Px`, its shifted twin `(m.1, m.2.1, m.2.2 + 1)` belongs to `B ⊆ U`,
    -- hence lies inside some `f m ∈ M_x`.
    have hshift_B : ∀ m : M_Px, (m.1.1, m.1.2.1, m.1.2.2 + 1) ∈ B := by
      intro m
      have hmP : m.1 ∈ P := (hM_sub m.2.1.1).resolve_right m.2.1.2
      rcases hmP with ⟨q, hq, hqm⟩
      refine ⟨q, hq, ?_⟩
      rw [← hqm]
      rfl
    have hf_ex : ∀ m : M_Px, ∃ m' ∈ M,
        parabolicBox h_base (m.1.1, m.1.2.1, m.1.2.2 + 1) ⊆ parabolicBox h_base m' :=
      fun m ↦ hM_cov _ (Or.inr (hshift_B m))
    choose f hfM hfsub using hf_ex
    have hfx : ∀ m : M_Px, f m ∈ M_x := by
      intro m
      obtain ⟨t, ht⟩ := parabolicTimeInterval_nonempty hh m.1.1 (m.1.2.2 + 1)
      have hmem : (x, t) ∈ parabolicBox h_base (m.1.1, m.1.2.1, m.1.2.2 + 1) := ⟨m.2.2, ht⟩
      exact ⟨hfM m, (hfsub m hmem).1⟩
    have hf_ne : ∀ m : M_Px, f m ≠ m.1 := by
      intro m heq
      obtain ⟨t, ht⟩ := parabolicTimeInterval_nonempty hh m.1.1 (m.1.2.2 + 1)
      have hmem : (x, t) ∈ parabolicBox h_base m.1 :=
        heq ▸ hfsub m (show (x, t) ∈ parabolicBox h_base (m.1.1, m.1.2.1, m.1.2.2 + 1) from
          ⟨m.2.2, ht⟩)
      have hd : Disjoint (parabolicBox h_base (m.1.1, m.1.2.1, m.1.2.2 + 1))
          (parabolicBox h_base m.1) := by
        refine (disjoint_parabolicBox_of_eq_level hh
          (q₁ := (m.1.1, m.1.2.1, m.1.2.2 + 1)) (q₂ := m.1) rfl).2 fun h ↦ ?_
        have h2 : m.1.2.2 + 1 = m.1.2.2 := congrArg (fun p ↦ p.2.2) h
        omega
      exact Set.disjoint_left.1 hd ⟨m.2.2, ht⟩ hmem
    have hf_time_sub : ∀ m : M_Px,
        parabolicTimeInterval h_base m.1.1 (m.1.2.2 + 1) ⊆
          parabolicTimeInterval h_base (f m).1 (f m).2.2 :=
      fun m t ht ↦ (hfsub m (show (x, t) ∈ parabolicBox h_base (m.1.1, m.1.2.1, m.1.2.2 + 1) from
        ⟨m.2.2, ht⟩)).2
    have hf_end : ∀ m : M_Px,
        ((m.1.2.2 : ℝ) + 1) * parabolicStep h_base m.1.1 =
          ((f m).2.2 : ℝ) * parabolicStep h_base (f m).1 := fun m ↦
      right_endpoint_eq_left_endpoint_of_disjoint_shift hh
        (hdisj_x ⟨m.2.1.1, m.2.2⟩ (hfx m) (hf_ne m).symm) (hf_time_sub m)
    have hf_inj : Function.Injective f := by
      intro m₁ m₂ heq
      by_contra hne
      have hne' : m₁.1 ≠ m₂.1 := fun h ↦ hne (Subtype.ext h)
      have hr : ((m₁.1.2.2 : ℝ) + 1) * parabolicStep h_base m₁.1.1 =
          ((m₂.1.2.2 : ℝ) + 1) * parabolicStep h_base m₂.1.1 := by
        rw [hf_end m₁, hf_end m₂, heq]
      exact eq_of_disjoint_same_right_endpoint hh
        (hdisj_x ⟨m₁.2.1.1, m₁.2.2⟩ ⟨m₂.2.1.1, m₂.2.2⟩ hne') hr
    -- Split `M_Px` according to whether `f m ∈ B` or `f m ∉ B`.
    let P1 : Set M_Px := {m | f m ∉ B}
    let P2 : Set M_Px := {m | f m ∈ B}
    have hP1_le : 4 * ∑' m : P1, volume (parabolicTimeInterval h_base m.1.1.1 m.1.1.2.2) ≤
        LP x := by
      rw [hLP_eq, ← ENNReal.tsum_mul_left]
      have hterm : ∀ m : P1,
          4 * volume (parabolicTimeInterval h_base m.1.1.1 m.1.1.2.2) ≤
            volume (parabolicTimeInterval h_base (f m.1).1 (f m.1).2.2) := by
        intro m
        have hlev_le : m.1.1.1 ≤ (f m.1).1 :=
          level_le_of_parabolicBox_subset hh
            (q₁ := (m.1.1.1, m.1.1.2.1, m.1.1.2.2 + 1)) (hfsub m.1)
        have hlev_ne : m.1.1.1 ≠ (f m.1).1 := by
          intro hlev
          have hne_shift : (m.1.1.1, m.1.1.2.1, m.1.1.2.2 + 1) ≠ f m.1 := by
            intro heq
            exact m.2 (heq ▸ hshift_B m.1)
          have hd := (disjoint_parabolicBox_of_eq_level hh
            (q₁ := (m.1.1.1, m.1.1.2.1, m.1.1.2.2 + 1)) (q₂ := f m.1) hlev).2 hne_shift
          exact (parabolicBox_nonempty hh _).ne_empty (hd.eq_bot_of_le (hfsub m.1))
        have hlev_lt : m.1.1.1 + 1 ≤ (f m.1).1 := by omega
        rw [volume_parabolicTimeInterval, volume_parabolicTimeInterval]
        have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
        rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← parabolicStep_add_one]
        exact ENNReal.ofReal_le_ofReal (parabolicStep_mono hh hlev_lt)
      refine (tsum_le_tsum hterm).trans ?_
      let g : P1 → M_Px := fun m ↦ ⟨f m.1, ⟨⟨hfM m.1, m.2⟩, (hfx m.1).2⟩⟩
      have hg_inj : Function.Injective g := fun a b hab ↦
        Subtype.ext (hf_inj (congrArg Subtype.val hab))
      exact tsum_comp_le_tsum_of_injective hg_inj
        (fun m : M_Px ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2))
    have hP2_le : ∑' m : P2, volume (parabolicTimeInterval h_base m.1.1.1 m.1.1.2.2) ≤ LB x := by
      rw [hLB_eq]
      have hterm : ∀ m : P2,
          volume (parabolicTimeInterval h_base m.1.1.1 m.1.1.2.2) ≤
            volume (parabolicTimeInterval h_base (f m.1).1 (f m.1).2.2) := by
        intro m
        rw [volume_parabolicTimeInterval, volume_parabolicTimeInterval]
        exact ENNReal.ofReal_le_ofReal (parabolicStep_mono hh
          (level_le_of_parabolicBox_subset hh
            (q₁ := (m.1.1.1, m.1.1.2.1, m.1.1.2.2 + 1)) (hfsub m.1)))
      refine (tsum_le_tsum hterm).trans ?_
      let g : P2 → M_Bx := fun m ↦ ⟨f m.1, ⟨⟨hfM m.1, m.2⟩, (hfx m.1).2⟩⟩
      have hg_inj : Function.Injective g := fun a b hab ↦
        Subtype.ext (hf_inj (congrArg Subtype.val hab))
      exact tsum_comp_le_tsum_of_injective hg_inj
        (fun m : M_Bx ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2))
    have hsplit : LP x =
        (∑' m : P1, volume (parabolicTimeInterval h_base m.1.1.1 m.1.1.2.2)) +
        (∑' m : P2, volume (parabolicTimeInterval h_base m.1.1.1 m.1.1.2.2)) := by
      rw [hLP_eq]
      have hcompl : P2 = P1ᶜ := by
        ext m
        simp [P1, P2]
      rw [hcompl]
      exact (Summable.tsum_add_tsum_compl
        (f := fun m : M_Px ↦ volume (parabolicTimeInterval h_base m.1.1 m.1.2.2))
        (s := P1) CompleteLattice.summable CompleteLattice.summable).symm
    have h4le : LP x + 3 * LP x ≤ LP x + 4 * LB x := by
      calc LP x + 3 * LP x
          = (1 + 3) * LP x := by rw [add_mul, one_mul]
        _ = 4 * LP x := by norm_num
        _ = 4 * (∑' m : P1, volume (parabolicTimeInterval h_base m.1.1.1 m.1.1.2.2)) +
            4 * (∑' m : P2, volume (parabolicTimeInterval h_base m.1.1.1 m.1.1.2.2)) := by
            rw [hsplit, mul_add]
        _ ≤ LP x + 4 * LB x := by gcongr
    exact (ENNReal.add_le_add_iff_left hx_fin.ne).1 h4le
  have hMP_le_MB : 3 * ∑' m : M_P, volume (parabolicBox h_base m.1) ≤
      4 * ∑' m : M_B, volume (parabolicBox h_base m.1) := by
    rw [← hLP_int, ← hLB_int, ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono_ae (hLP_ae_fin.mono fun x hx ↦ hfiber x hx)
  -- Step 5: Deduce `3 * volume E ≤ 7 * ∑_{M_B} |m|`.
  have hM_split : ∑' m : M, volume (parabolicBox h_base m.1) =
      (∑' m : M_P, volume (parabolicBox h_base m.1)) +
      (∑' m : M_B, volume (parabolicBox h_base m.1)) := by
    let s : Set M := {m : M | m.1 ∉ B}
    have hsum := (Summable.tsum_add_tsum_compl
      (f := fun m : M ↦ volume (parabolicBox h_base m.1))
      (s := s) CompleteLattice.summable CompleteLattice.summable).symm
    let e1 : M_P ≃ s :=
      { toFun := fun m ↦ ⟨⟨m.1, m.2.1⟩, m.2.2⟩
        invFun := fun m ↦ ⟨m.1.1, m.1.2, m.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e2 : M_B ≃ (sᶜ : Set M) :=
      { toFun := fun m ↦ ⟨⟨m.1, m.2.1⟩, not_not.2 m.2.2⟩
        invFun := fun m ↦ ⟨m.1.1, m.1.2, not_not.1 m.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [hsum, ← Equiv.tsum_eq e1, ← Equiv.tsum_eq e2]
    rfl
  have h3E_le : 3 * volume E ≤ 7 * ∑' m : M_B, volume (parabolicBox h_base m.1) := by
    calc 3 * volume E
        ≤ 3 * ∑' m : M, volume (parabolicBox h_base m.1) := by gcongr
      _ = 3 * (∑' m : M_P, volume (parabolicBox h_base m.1)) +
          3 * (∑' m : M_B, volume (parabolicBox h_base m.1)) := by rw [hM_split, mul_add]
      _ ≤ 4 * (∑' m : M_B, volume (parabolicBox h_base m.1)) +
          3 * (∑' m : M_B, volume (parabolicBox h_base m.1)) := by gcongr
      _ = 7 * ∑' m : M_B, volume (parabolicBox h_base m.1) := by rw [← add_mul]; norm_num
  -- Step 6: Each `m ∈ M_B` lies in `F` and is not in `S`, giving `μ |m| ≤ |m \ E|`.
  have hMB_le_diff : ENNReal.ofReal μ * ∑' m : M_B, volume (parabolicBox h_base m.1) ≤
      volume (F \ E) := by
    rw [← ENNReal.tsum_mul_left]
    have hterm : ∀ m : M_B,
        ENNReal.ofReal μ * volume (parabolicBox h_base m.1) ≤
          volume (parabolicBox h_base m.1 \ E) := by
      intro m
      have hnotS : volume (E ∩ parabolicBox h_base m.1) ≤ δ * volume (parabolicBox h_base m.1) :=
        not_lt.1 (hM_not_S m.1 m.2.1)
      have hdecomp : volume (parabolicBox h_base m.1) =
          volume (E ∩ parabolicBox h_base m.1) + volume (parabolicBox h_base m.1 \ E) := by
        rw [inter_comm, measure_inter_add_sdiff (parabolicBox h_base m.1) hE]
      have hsum : δ * volume (parabolicBox h_base m.1) +
          ENNReal.ofReal μ * volume (parabolicBox h_base m.1) ≤
          δ * volume (parabolicBox h_base m.1) + volume (parabolicBox h_base m.1 \ E) := by
        calc δ * volume (parabolicBox h_base m.1) +
              ENNReal.ofReal μ * volume (parabolicBox h_base m.1)
            = volume (parabolicBox h_base m.1) := by rw [← add_mul, hδ_add, one_mul]
          _ = volume (E ∩ parabolicBox h_base m.1) +
              volume (parabolicBox h_base m.1 \ E) := hdecomp
          _ ≤ δ * volume (parabolicBox h_base m.1) +
              volume (parabolicBox h_base m.1 \ E) := by gcongr
      have hfin : δ * volume (parabolicBox h_base m.1) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_parabolicBox_ne_top h_base m.1)
      exact (ENNReal.add_le_add_iff_left hfin).1 hsum
    refine (tsum_le_tsum hterm).trans ?_
    have hMB_disj : M_B.PairwiseDisjoint (fun m ↦ parabolicBox h_base m \ E) :=
      (hM_disj.subset inter_subset_left).mono fun _ ↦ sdiff_subset
    rw [← measure_biUnion (to_countable M_B) hMB_disj
      (fun m _ ↦ (measurableSet_parabolicBox h_base m).diff hE)]
    refine measure_mono (iUnion₂_subset fun m hm ↦ ?_)
    rcases hm.2 with ⟨q, hq, rfl⟩
    exact sdiff_subset_sdiff_left (hspot q (hSmax_sub hq))
  -- Step 7: Combine `3 * μ * |E| ≤ 7 * |F \ E|` with `|E| + |F \ E| = |F|`.
  have h3muE : ENNReal.ofReal (3 * μ) * volume E ≤ 7 * volume (F \ E) := by
    have h3 : ENNReal.ofReal (3 * μ) = 3 * ENNReal.ofReal μ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc ENNReal.ofReal (3 * μ) * volume E
        = ENNReal.ofReal μ * (3 * volume E) := by rw [h3]; ring
      _ ≤ ENNReal.ofReal μ * (7 * ∑' m : M_B, volume (parabolicBox h_base m.1)) := by gcongr
      _ = 7 * (ENNReal.ofReal μ * ∑' m : M_B, volume (parabolicBox h_base m.1)) := by ring
      _ ≤ 7 * volume (F \ E) := by gcongr
  have hFE_add : volume E + volume (F \ E) = volume F := by
    have h := measure_inter_add_sdiff F hE (μ := volume)
    rwa [inter_eq_right.2 hEF] at h
  have hcomb : ENNReal.ofReal (7 + 3 * μ) * volume E ≤ ENNReal.ofReal 7 * volume F := by
    have h7 : ENNReal.ofReal (7 + 3 * μ) = 7 + ENNReal.ofReal (3 * μ) := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_ofNat]
    rw [h7, add_mul, ENNReal.ofReal_ofNat, ← hFE_add, mul_add]
    gcongr
  have hden_pos : (0 : ℝ) < 7 + 3 * μ := by linarith
  have hmul := mul_le_mul_right hcomb (ENNReal.ofReal (1 / (7 + 3 * μ)))
  have hlhs : ENNReal.ofReal (1 / (7 + 3 * μ)) * (ENNReal.ofReal (7 + 3 * μ) * volume E) =
      volume E := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hden_pos.ne',
      ENNReal.ofReal_one, one_mul]
  have hrhs : ENNReal.ofReal (1 / (7 + 3 * μ)) * (ENNReal.ofReal 7 * volume F) =
      ENNReal.ofReal (7 / (7 + 3 * μ)) * volume F := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  rw [← hlhs, ← hrhs]
  simpa only [mul_comm (ENNReal.ofReal (1 / (7 + 3 * μ)))] using hmul

/-! ### Non-vacuity witnesses -/

/-- Positive membership witness: `((0 : Fin 2 → ℝ), (0 : ℝ))` belongs to the unit parabolic dyadic
box `parabolicBox 1 (0, 0, 0)`. -/
theorem zero_mem_parabolicBox_fin2 :
    ((0 : Fin 2 → ℝ), (0 : ℝ)) ∈ parabolicBox 1 (0, 0, 0) := by
  rw [mem_parabolicBox, mem_dyadicCube, mem_parabolicTimeInterval, parabolicStep_eq]
  refine ⟨?_, by norm_num⟩
  ext i
  simp

/-- Negative membership witness: `((0 : Fin 2 → ℝ), (1 : ℝ))` does not belong to the unit
parabolic dyadic box `parabolicBox 1 (0, 0, 0)`. -/
theorem not_mem_parabolicBox_fin2 :
    ((0 : Fin 2 → ℝ), (1 : ℝ)) ∉ parabolicBox 1 (0, 0, 0) := by
  rw [mem_parabolicBox, mem_parabolicTimeInterval, parabolicStep_eq]
  norm_num

end TauCeti.PDE
