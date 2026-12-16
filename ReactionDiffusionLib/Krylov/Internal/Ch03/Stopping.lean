/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.Filtration

/-!
# Krylov, Lemma 3.1.6 (ii) and Corollary 3.2.1: the stopping time `inf{n : g|_n > λ}`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
pp. 75–78.

* `firstExceed μ C g λ`: the stopping time `τ(x) = inf{n : g|_n(x) > λ}` (`inf ∅ = ∞`).
* `IsFiltrationOfPartitionsR.lemma_3_1_6_ii`: Krylov's Lemma 3.1.6 (ii).
* `IsFiltrationOfPartitionsR.cor_3_2_1`: the maximal inequality, Krylov's Corollary 3.2.1.
* `IsFiltrationOfPartitionsR.mul_measure_lt_lMaximal_le`: the maximal inequality for a nonnegative
  `g` whose averages over `C_n(x)` tend to `0` as `n → −∞` (e.g. `g ∈ 𝓛₁`, or `g = |f|` with
  `f ∈ 𝓛_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- **Krylov, Lemma 3.1.6 (ii), (3) (p. 76).** `τ(x) := inf{n : g|_n(x) > λ}` (`inf ∅ := ∞`):
the least `n` with `g|_n(x) > λ`, and `∞` if there is none. (When `{n : g|_n(x) > λ}` is
nonempty but unbounded below, which does not happen for `g ∈ 𝓛₁`, the value is `∞` as well.) -/
noncomputable def firstExceed (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (g : Ω → ℝ≥0∞)
    (lam : ℝ≥0∞) (x : Ω) : WithTop ℤ :=
  if hx : ∃ n : ℤ, lam < cellLAvg μ C g n x ∧ ∀ m < n, cellLAvg μ C g m x ≤ lam then
    (hx.choose : WithTop ℤ)
  else ⊤

/-- The maximal function of a nonnegative `g`: `sup_n g|_n(x)`. -/
noncomputable def lMaximal (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (g : Ω → ℝ≥0∞) (x : Ω) :
    ℝ≥0∞ :=
  ⨆ n : ℤ, cellLAvg μ C g n x

theorem dyadicMaximal_eq_lMaximal (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℝ) :
    dyadicMaximalR μ C f = lMaximal μ C (fun y => ‖f y‖ₑ) := rfl

variable {μ : Measure Ω} {C : ℤ → Set (Set Ω)} {g : Ω → ℝ≥0∞} {lam : ℝ≥0∞} {x : Ω}

theorem firstExceed_eq_coe_iff {n : ℤ} :
    firstExceed μ C g lam x = n ↔
      lam < cellLAvg μ C g n x ∧ ∀ m < n, cellLAvg μ C g m x ≤ lam := by
  unfold firstExceed
  split_ifs with hx
  · constructor
    · intro hn
      rw [← WithTop.coe_injective hn]
      exact hx.choose_spec
    · intro hn
      congr 1
      obtain ⟨h1, h2⟩ := hx.choose_spec
      rcases lt_trichotomy hx.choose n with hlt | heq | hgt
      · exact absurd h1 (not_lt.2 (hn.2 _ hlt))
      · exact heq
      · exact absurd hn.1 (not_lt.2 (h2 _ hgt))
  · simp only [WithTop.top_ne_coe, false_iff]
    exact fun hn => hx ⟨n, hn⟩

theorem cellLAvgAt_eq_of_firstExceed_eq {n : ℤ} (hn : firstExceed μ C g lam x = n) :
    cellLAvgAt μ C g (firstExceed μ C g lam x) x = cellLAvg μ C g n x := by
  simp [cellLAvgAt, hn]

theorem firstExceed_ne_top_iff (hbdd : ∃ N : ℤ, ∀ m ≤ N, cellLAvg μ C g m x ≤ lam) :
    firstExceed μ C g lam x ≠ ⊤ ↔ ∃ n, lam < cellLAvg μ C g n x := by
  constructor
  · intro hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
    exact ⟨n, (firstExceed_eq_coe_iff.1 hn.symm).1⟩
  · intro hex
    obtain ⟨N, hN⟩ := hbdd
    obtain ⟨lb, hlb, hmin⟩ := Int.exists_least_of_bdd (P := fun n => lam < cellLAvg μ C g n x)
      ⟨N, fun z hz => le_of_lt (lt_of_not_ge fun hzN => (hN z hzN).not_gt hz)⟩ hex
    rw [firstExceed_eq_coe_iff.2 ⟨hlb, fun m hm => le_of_not_gt fun h' => (hmin m h').not_gt hm⟩]
    exact WithTop.coe_ne_top

theorem lt_lMaximal_iff : lam < lMaximal μ C g x ↔ ∃ n, lam < cellLAvg μ C g n x :=
  lt_iSup_iff

/-- The measurable set `{τ < ∞}` of a stopping time. -/
theorem measurableSet_ne_top_of_isStoppingTime {L : Set (Ω → ℝ)} {N₀ : ℝ≥0}
    (h : IsFiltrationOfPartitionsR μ L C N₀) {τ : Ω → WithTop ℤ} (hτ : IsStoppingTime C τ) :
    MeasurableSet {x | τ x ≠ ⊤} := by
  have hU : {x | τ x ≠ ⊤} = ⋃ n : ℤ, {x | τ x = n} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hx => ⟨(τ x).untop hx, (WithTop.coe_untop _ hx).symm⟩,
      fun ⟨n, hn⟩ => hn ▸ WithTop.coe_ne_top⟩
  rw [hU]
  refine MeasurableSet.iUnion fun n => ?_
  obtain ⟨S, hSC, hSeq⟩ := hτ n
  rw [hSeq]
  exact MeasurableSet.sUnion ((h.countable n).mono hSC) fun A hA => h.measurableSet n A (hSC hA)

theorem enorm_condAvg_le (f : Ω → ℝ) (n : ℤ) (x : Ω) :
    ‖condAvgR μ C f n x‖ₑ ≤ cellLAvg μ C (fun y => ‖f y‖ₑ) n x :=
  enorm_setAverage_le' μ _ f

theorem exists_bdd_of_tendsto (hsmall : Tendsto (fun n => cellLAvg μ C g n x) atBot (𝓝 0))
    (hlam : lam ≠ 0) : ∃ N : ℤ, ∀ m ≤ N, cellLAvg μ C g m x ≤ lam :=
  (eventually_atBot.1 ((tendsto_order.1 hsmall).2 lam (pos_iff_ne_zero.2 hlam))).imp
    fun _ hN m hm => (hN m hm).le

namespace IsFiltrationOfPartitionsR

variable {L : Set (Ω → ℝ)} {N₀ : ℝ≥0} (h : IsFiltrationOfPartitionsR μ L C N₀)
include h

/-- `N₀ ≥ 1` (Krylov, p. 74: "we have `N₀ > 1`"). -/
theorem one_le (x : Ω) : 1 ≤ N₀ := by
  obtain ⟨n, hn⟩ := ((h.tendsto_measure_partCell x).eventually
    (eventually_gt_nhds ENNReal.zero_lt_top)).exists
  have key : 1 * μ (partCell C n x) ≤ (N₀ : ℝ≥0∞) * μ (partCell C n x) := by
    rw [one_mul]
    exact (measure_mono (h.partCell_subset_sub_one n x)).trans (h.measure_partCell_sub_one_le n x)
  exact ENNReal.one_le_coe_iff.1
    ((ENNReal.mul_le_mul_iff_left hn.ne' (h.measure_partCell_ne_top n x)).1 key)

/-- The averages of `g ∈ 𝓛₁`, `g ≥ 0`, over `C_n(x)` tend to `0` as `n → −∞` (p. 76). -/
theorem tendsto_cellLAvg_of_lintegral_ne_top (hg : ∫⁻ y, g y ∂μ ≠ ∞) (x : Ω) :
    Tendsto (fun n => cellLAvg μ C g n x) atBot (𝓝 0) := by
  have hlim : Tendsto (fun m => (∫⁻ y, g y ∂μ) / μ (partCell C m x)) atBot (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div (h.tendsto_measure_partCell x) (Or.inr hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun m => ?_
  rw [cellLAvg, setLAverage_eq]
  exact ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _

theorem isStoppingTime_firstExceed (g : Ω → ℝ≥0∞) (lam : ℝ≥0∞) :
    IsStoppingTime C (firstExceed μ C g lam) := by
  intro n
  refine ⟨{A | A ∈ C n ∧ A ⊆ {x | firstExceed μ C g lam x = n}}, fun A hA => hA.1, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨partCell C n x, ⟨h.partCell_mem n x, fun y hy => ?_⟩, h.mem_partCell n x⟩
    have key : ∀ m ≤ n, cellLAvg μ C g m y = cellLAvg μ C g m x := fun m hm => by
      simp only [cellLAvg, h.partCell_eq_of_le hm hy]
    obtain ⟨h1, h2⟩ := firstExceed_eq_coe_iff.1 hx
    refine firstExceed_eq_coe_iff.2 ⟨by rw [key n le_rfl]; exact h1, fun m hm => ?_⟩
    rw [key m hm.le]
    exact h2 m hm
  · rintro ⟨A, ⟨_, hA⟩, hxA⟩
    exact hA hxA

theorem cellLAvgAt_firstExceed_le (hx : firstExceed μ C g lam x ≠ ⊤) :
    cellLAvgAt μ C g (firstExceed μ C g lam x) x ≤ N₀ * lam := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hx
  rw [cellLAvgAt_eq_of_firstExceed_eq hn.symm]
  obtain ⟨h1, h2⟩ := firstExceed_eq_coe_iff.1 hn.symm
  have hprev := h2 (n - 1) (by omega)
  set A := partCell C n x
  have hAtop := h.measure_partCell_ne_top n x
  have hA0 : μ A ≠ 0 := by
    intro h0
    have h0' : cellLAvg μ C g n x = 0 := by
      rw [cellLAvg, setLAverage_eq, setLIntegral_measure_zero _ _ h0, ENNReal.zero_div]
    rw [h0'] at h1
    exact ENNReal.not_lt_zero h1
  have key : cellLAvg μ C g n x * μ A ≤ (N₀ * lam) * μ A := by
    calc cellLAvg μ C g n x * μ A = ∫⁻ y in A, g y ∂μ := by
          rw [mul_comm]; exact measure_mul_setLAverage _ hAtop
      _ ≤ ∫⁻ y in partCell C (n - 1) x, g y ∂μ :=
          lintegral_mono_set (h.partCell_subset_sub_one n x)
      _ = μ (partCell C (n - 1) x) * cellLAvg μ C g (n - 1) x :=
          (measure_mul_setLAverage _ (h.measure_partCell_ne_top _ x)).symm
      _ ≤ (N₀ * μ A) * lam := mul_le_mul' (h.measure_partCell_sub_one_le n x) hprev
      _ = (N₀ * lam) * μ A := by ring
  exact (ENNReal.mul_le_mul_iff_left hA0 hAtop).1 key

theorem mul_measure_firstExceed_le (g : Ω → ℝ≥0∞) (lam : ℝ≥0∞) :
    lam * μ {x | firstExceed μ C g lam x ≠ ⊤} ≤
      ∫⁻ x in {x | firstExceed μ C g lam x ≠ ⊤}, g x ∂μ := by
  have hτ := h.isStoppingTime_firstExceed g lam
  rw [← h.setLIntegral_cellLAvgAt hτ g, ← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_ne_top_of_isStoppingTime h hτ) fun x hx => ?_
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hx
  rw [cellLAvgAt_eq_of_firstExceed_eq hn.symm]
  exact (firstExceed_eq_coe_iff.1 hn.symm).1.le

/-- **Krylov, Lemma 3.1.6 (i), (2) (p. 75)**, for nonnegative functions with values in `ℝ≥0∞`:
`∫_Ω g|_τ μ(dx) = ∫_Ω g μ(dx)`. -/
theorem lintegral_cellLAvgAt {τ : Ω → WithTop ℤ} (hτ : IsStoppingTime C τ) (g : Ω → ℝ≥0∞) :
    ∫⁻ x, cellLAvgAt μ C g (τ x) x ∂μ = ∫⁻ x, g x ∂μ := by
  have hm := measurableSet_ne_top_of_isStoppingTime h hτ
  rw [← lintegral_add_compl _ hm, ← lintegral_add_compl (fun x => g x) hm,
    h.setLIntegral_cellLAvgAt hτ g]
  congr 1
  refine setLIntegral_congr_fun hm.compl fun x hx => ?_
  have hx' : τ x = ⊤ := by simpa using hx
  simp [cellLAvgAt, hx']

/-- For `f ≥ 0` integrable on the cells, `f|_n` is the real form of the lower average. -/
theorem ofReal_condAvg {f : Ω → ℝ}
    (hf : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) (hf0 : 0 ≤ f) (n : ℤ) (x : Ω) :
    ENNReal.ofReal (condAvgR μ C f n x) = cellLAvg μ C (fun y => ENNReal.ofReal (f y)) n x := by
  rw [condAvgR, cellLAvg, setLAverage_eq, ofReal_setAverage
    (hf _ (h.measurableSet_partCell n x) (h.measure_lt_top n _ (h.partCell_mem n x)))
    (ae_of_all _ hf0)]

/-- For `f ≥ 0` integrable on the cells, `f|_τ` is the real form of `cellLAvgAt`. -/
theorem ofReal_stopAvg {f : Ω → ℝ}
    (hf : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) (hf0 : 0 ≤ f)
    (τ : Ω → WithTop ℤ) (x : Ω) :
    ENNReal.ofReal (stopAvgR μ C f τ x) =
      cellLAvgAt μ C (fun y => ENNReal.ofReal (f y)) (τ x) x := by
  unfold stopAvgR cellLAvgAt
  split_ifs with hx
  · rfl
  · exact h.ofReal_condAvg hf hf0 _ x

/-- **Krylov, Lemma 3.1.6 (i) (p. 75).** "Let `f ∈ 𝓛_{1,loc}(Ω)`, `f ≥ 0`, and let `τ` be a
stopping time. Then `∫_Ω f|_τ(x) I_{τ<∞} μ(dx) = ∫_Ω f(x) I_{τ<∞} μ(dx)`, (1)
`∫_Ω f|_τ(x) μ(dx) = ∫_Ω f(x) μ(dx)`. (2)"

Encoding: `f ∈ 𝓛_{1,loc}(Ω)` means `f I_A ∈ 𝓛₁(Ω)` for every `A ∈ 𝓕⁰` (p. 73); the integrals
of the nonnegative functions are taken in `[0, ∞]` (lower integrals of `ENNReal.ofReal`), and
`∫_Ω F I_{τ<∞} dμ` is the integral of `F` over `{τ < ∞}`. -/
theorem lemma_3_1_6_i {τ : Ω → WithTop ℤ} (hτ : IsStoppingTime C τ) {f : Ω → ℝ}
    (hf : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) (hf0 : 0 ≤ f) :
    ∫⁻ x in {x | τ x ≠ ⊤}, ENNReal.ofReal (stopAvgR μ C f τ x) ∂μ =
        ∫⁻ x in {x | τ x ≠ ⊤}, ENNReal.ofReal (f x) ∂μ ∧
      ∫⁻ x, ENNReal.ofReal (stopAvgR μ C f τ x) ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  simp_rw [h.ofReal_stopAvg hf hf0 τ]
  exact ⟨h.setLIntegral_cellLAvgAt hτ _, h.lintegral_cellLAvgAt hτ _⟩

omit h in
theorem setOf_lt_lMaximal_eq (hsmall : ∀ x, Tendsto (fun n => cellLAvg μ C g n x) atBot (𝓝 0))
    (hlam : lam ≠ 0) :
    {x | lam < lMaximal μ C g x} = {x | firstExceed μ C g lam x ≠ ⊤} := by
  ext x
  simp only [mem_ofPred_eq, lt_lMaximal_iff]
  exact (firstExceed_ne_top_iff (exists_bdd_of_tendsto (hsmall x) hlam)).symm

/-- The maximal inequality `λ |{𝓜g > λ}| ≤ ∫_{𝓜g > λ} g` for `g ≥ 0` whose averages over
`C_n(x)` tend to `0` as `n → −∞`. -/
theorem mul_measure_lt_lMaximal_le
    (hsmall : ∀ x, Tendsto (fun n => cellLAvg μ C g n x) atBot (𝓝 0)) (hlam : lam ≠ 0) :
    lam * μ {x | lam < lMaximal μ C g x} ≤ ∫⁻ x in {x | lam < lMaximal μ C g x}, g x ∂μ := by
  rw [setOf_lt_lMaximal_eq hsmall hlam]
  exact h.mul_measure_firstExceed_le g lam

/-- **Krylov, Lemma 3.1.6 (ii) (p. 76).** "Let `g ∈ 𝓛₁(Ω)`, `g ≥ 0`, and let `λ > 0` be a
constant. Then `τ(x) := inf{n : g|_n(x) > λ}` (`inf ∅ := ∞`) is a stopping time. Furthermore,
`0 ≤ g|_τ(x) I_{τ<∞} ≤ N₀λ`, `|{x : τ(x) < ∞}| ≤ λ⁻¹ ∫_Ω g(x) I_{τ<∞} μ(dx)`." (4)

Encoding: `g : Ω → ℝ≥0∞`, `λ ∈ (0, ∞)`. The hypothesis `g ∈ 𝓛₁` is not needed for these
three assertions. `firstExceed μ C g λ x` is the least `n` with `g|_n(x) > λ` and `∞` if there
is none (`firstExceed_eq_coe_iff`); it coincides with Krylov's `inf{n : g|_n(x) > λ}`
(`inf ∅ = ∞`) whenever `g|_m(x) ≤ λ` for all `m ≪ 0` (`firstExceed_ne_top_iff`), which holds for
`g ∈ 𝓛₁` (`tendsto_cellLAvg_of_lintegral_ne_top`, `exists_bdd_of_tendsto`). -/
theorem lemma_3_1_6_ii (hlam : lam ≠ 0) (hlam' : lam ≠ ∞) :
    IsStoppingTime C (firstExceed μ C g lam) ∧
      (∀ x, firstExceed μ C g lam x ≠ ⊤ →
        cellLAvgAt μ C g (firstExceed μ C g lam x) x ≤ N₀ * lam) ∧
      μ {x | firstExceed μ C g lam x ≠ ⊤} ≤
        lam⁻¹ * ∫⁻ x in {x | firstExceed μ C g lam x ≠ ⊤}, g x ∂μ := by
  refine ⟨h.isStoppingTime_firstExceed g lam, fun x hx => h.cellLAvgAt_firstExceed_le hx, ?_⟩
  calc μ {x | firstExceed μ C g lam x ≠ ⊤}
      = lam⁻¹ * (lam * μ {x | firstExceed μ C g lam x ≠ ⊤}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam hlam', one_mul]
    _ ≤ _ := by gcongr; exact h.mul_measure_firstExceed_le g lam

/-- **Krylov, Corollary 3.2.1 (p. 78)** (maximal inequality). "For `λ > 0` and nonnegative
`g ∈ 𝓛₁(Ω)`, the maximal inequality holds: `|{x : 𝓜g(x) > λ}| ≤ λ⁻¹ ∫_Ω g(x) I_{𝓜g>λ} μ(dx)`."

The sign condition `g ≥ 0` is not needed (`𝓜g = 𝓜|g|`); the integrand is `|g|`. -/
theorem cor_3_2_1 {g : Ω → ℝ} (hg : Integrable g μ) {lam : ℝ} (hlam : 0 < lam) :
    μ {x | ENNReal.ofReal lam < dyadicMaximalR μ C g x} ≤
      (ENNReal.ofReal lam)⁻¹ *
        ∫⁻ x in {x | ENNReal.ofReal lam < dyadicMaximalR μ C g x}, ‖g x‖ₑ ∂μ := by
  have hl0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have hsmall := h.tendsto_cellLAvg_of_lintegral_ne_top hg.2.ne
  rw [dyadicMaximal_eq_lMaximal]
  calc μ {x | ENNReal.ofReal lam < lMaximal μ C (fun y => ‖g y‖ₑ) x}
      = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam *
          μ {x | ENNReal.ofReal lam < lMaximal μ C (fun y => ‖g y‖ₑ) x}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hl0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr; exact h.mul_measure_lt_lMaximal_le hsmall hl0

end IsFiltrationOfPartitionsR

end ReactionDiffusionLib.Krylov

end
