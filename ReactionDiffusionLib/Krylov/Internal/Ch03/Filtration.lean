/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.PartCell
public import ReactionDiffusionLib.Krylov.Ch03_Filtrations.IsStoppingTime

/-!
# Krylov, Chapter 3, §1–§2: filtrations of partitions, stopping times, maximal and sharp functions

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 3 (pp. 73–80). The measure space `(Ω, 𝓕, μ)` is arbitrary here; the standing
assumption "`𝕃` a fixed dense subset of `𝓛₁(Ω)`" (p. 73) is part of
`IsFiltrationOfPartitionsR`; the other standing assumptions (completeness, σ-finiteness,
`μ(Ω) = ∞`) are added as hypotheses where a proof uses them (only σ-finiteness is used).

* `partCell C n x`: `C_n(x)`, the element of `ℂ_n` containing `x` (p. 73; public).
* `IsFiltrationOfPartitionsR`: Definition 3.1.1 (pp. 73–74).
* `IsStoppingTime` (public), `condAvgR` (`f|_n`), `stopAvgR` (`f|_τ`): Definition 3.1.4 (p. 75).
* `dyadicMaximalR` (`𝓜f`, p. 78) and `dyadicSharpR` (`f^#`, p. 80, (3)).
* `enorm_setAverage_le'`: `|⨍_s f| ≤ ⨍_s |f|`.
* Cell lemmas: nestedness, measurability of cell-constant functions, and the identity
  `∫_Γ f|_n = ∫_Γ f` for unions `Γ` of elements of `ℂ_n` (p. 76).

Averages of nonnegative functions are lower averages `⨍⁻` in `ℝ≥0∞`; for `f ∈ 𝓛_{1,loc}` the
average `|f|_{|n}` of Krylov is the real number whose `ENNReal.ofReal` is the lower average of
`‖f‖ₑ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Krylov, Definition 3.1.1 (pp. 73–74).** "Let `(ℂ_n, n ∈ ℤ)` be a sequence of partitions
of `Ω` each consisting of countably many disjoint sets `C ∈ ℂ_n` and such that `ℂ_n ⊂ 𝓕⁰` for
each `n`. [...] We call the sequence `(ℂ_n, n ∈ ℤ)` a *filtration of partitions* if
(i) `inf_{C ∈ ℂ_n} |C| → ∞` as `n → −∞`, `lim_{n→∞} f_{C_n(x)} = f(x)` (a.e.) `∀ f ∈ 𝕃`;
(ii) for each `n` and `C ∈ ℂ_n` there is a (unique) `C' ∈ ℂ_{n−1}` such that `C ⊂ C'`;
(iii) `|C'| ≤ N₀|C|` for any `n`, `C`, `C'` as in (ii)."
Here `𝓕⁰ = {A ∈ 𝓕 : μ(A) < ∞}`, and `𝕃` (the set `L`) is, by the standing assumption of the
chapter (p. 73), "a fixed dense subset of `𝓛₁(Ω)`": the fields `integrable_of_mem` and `dense`
(density for the seminorm `∫_Ω |f − g| dμ`).

Conditions (ii) and (iii) are imposed on nonempty cells `C` only (for `C = ∅` the element
`C'` would not be unique, so a partition here may contain `∅` without affecting (ii)–(iii)). -/
structure IsFiltrationOfPartitionsR (μ : Measure Ω) (L : Set (Ω → ℝ)) (C : ℤ → Set (Set Ω))
    (N₀ : ℝ≥0) : Prop where
  countable : ∀ n, (C n).Countable
  pairwiseDisjoint : ∀ n, (C n).PairwiseDisjoint id
  exists_mem : ∀ n x, ∃ A ∈ C n, x ∈ A
  measurableSet : ∀ n, ∀ A ∈ C n, MeasurableSet A
  measure_lt_top : ∀ n, ∀ A ∈ C n, μ A < ∞
  integrable_of_mem : ∀ f ∈ L, Integrable f μ
  dense : ∀ f : Ω → ℝ, Integrable f μ → ∀ δ : ℝ≥0∞, δ ≠ 0 →
    ∃ g ∈ L, ∫⁻ x, ‖f x - g x‖ₑ ∂μ < δ
  tendsto_iInf : Tendsto (fun n => ⨅ A ∈ C n, μ A) atBot (𝓝 ∞)
  ae_tendsto : ∀ f ∈ L, ∀ᵐ x ∂μ,
    Tendsto (fun n => ⨍ y in partCell C n x, f y ∂μ) atTop (𝓝 (f x))
  exists_superset : ∀ n, ∀ A ∈ C n, A.Nonempty → ∃ A' ∈ C (n - 1), A ⊆ A'
  measure_le : ∀ n, ∀ A ∈ C n, A.Nonempty → ∀ A' ∈ C (n - 1), A ⊆ A' → μ A' ≤ N₀ * μ A

/-- **Krylov, Definition 3.1.4 (ii) (p. 75).** `f|_n(x) = ⨍_{C_n(x)} f(y) μ(dy)`. -/
noncomputable def condAvgR (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℝ) (n : ℤ) (x : Ω) :
    ℝ :=
  ⨍ y in partCell C n x, f y ∂μ

/-- **Krylov, Definition 3.1.4 (ii) (p. 75).** `f|_τ(x) = f|_{τ(x)}(x)` where `τ(x) < ∞` and
`f|_τ(x) = f(x)` otherwise. -/
noncomputable def stopAvgR (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℝ)
    (τ : Ω → WithTop ℤ) (x : Ω) : ℝ :=
  if h : τ x = ⊤ then f x else condAvgR μ C f ((τ x).untop h) x

/-- The lower average of a nonnegative `g` over `C_n(x)`: `g|_n(x)` for `g ≥ 0`. -/
noncomputable def cellLAvg (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (g : Ω → ℝ≥0∞) (n : ℤ)
    (x : Ω) : ℝ≥0∞ :=
  ⨍⁻ y in partCell C n x, g y ∂μ

/-- The lower average `g|_τ(x)` of a nonnegative `g` at a stopping index `k = τ(x)`. -/
noncomputable def cellLAvgAt (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (g : Ω → ℝ≥0∞)
    (k : WithTop ℤ) (x : Ω) : ℝ≥0∞ :=
  if h : k = ⊤ then g x else cellLAvg μ C g (k.untop h) x

/-- **Krylov, §3.2:1 (p. 78).** The maximal function `𝓜f(x) = sup_{n<∞} |f|_{|n}(x)`. -/
noncomputable def dyadicMaximalR (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℝ) (x : Ω) :
    ℝ≥0∞ :=
  ⨆ n : ℤ, ⨍⁻ y in partCell C n x, ‖f y‖ₑ ∂μ

/-- **Krylov, §3.2, (3) (p. 80).** The sharp function
`f^#(x) = sup_{n<∞} ⨍_{C_n(x)} |f(y) − f|_n(y)| μ(dy)`. -/
noncomputable def dyadicSharpR (μ : Measure Ω) (C : ℤ → Set (Set Ω)) (f : Ω → ℝ) (x : Ω) :
    ℝ≥0∞ :=
  ⨆ n : ℤ, ⨍⁻ y in partCell C n x, ‖f y - condAvgR μ C f n y‖ₑ ∂μ

/-- `|⨍_s f| ≤ ⨍_s |f|`. -/
theorem enorm_setAverage_le' (μ : Measure Ω) (s : Set Ω) (f : Ω → ℝ) :
    ‖⨍ y in s, f y ∂μ‖ₑ ≤ ⨍⁻ y in s, ‖f y‖ₑ ∂μ := by
  have hinv : ‖(μ.real s)⁻¹‖ₑ ≤ (μ s)⁻¹ := by
    rcases eq_or_ne (μ s) ∞ with htop | htop
    · simp [Measure.real, htop]
    rcases eq_or_ne (μ s) 0 with h0 | h0
    · simp [Measure.real, h0]
    rw [Real.eNorm_of_nonneg (inv_nonneg.2 measureReal_nonneg), measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]
  rw [setAverage_eq, setLAverage_eq, eNorm_smul, ENNReal.div_eq_inv_mul]
  exact mul_le_mul' hinv (eNorm_integral_le_lintegral_eNorm _)

namespace IsFiltrationOfPartitionsR

variable {μ : Measure Ω} {L : Set (Ω → ℝ)} {C : ℤ → Set (Set Ω)} {N₀ : ℝ≥0}
  (h : IsFiltrationOfPartitionsR μ L C N₀)
include h

theorem partCell_eq_of_mem {n : ℤ} {A : Set Ω} {x : Ω} (hA : A ∈ C n) (hx : x ∈ A) :
    partCell C n x = A := by
  refine subset_antisymm ?_ fun y hy => ⟨A, ⟨hA, hx⟩, hy⟩
  rintro y ⟨B, ⟨hB, hxB⟩, hyB⟩
  by_cases hBA : B = A
  · exact hBA ▸ hyB
  · exact absurd (h.pairwiseDisjoint n hB hA hBA) (not_disjoint_iff.2 ⟨x, hxB, hx⟩)

theorem partCell_mem (n : ℤ) (x : Ω) : partCell C n x ∈ C n := by
  obtain ⟨A, hA, hx⟩ := h.exists_mem n x
  rw [h.partCell_eq_of_mem hA hx]
  exact hA

theorem mem_partCell (n : ℤ) (x : Ω) : x ∈ partCell C n x := by
  obtain ⟨A, hA, hx⟩ := h.exists_mem n x
  rw [h.partCell_eq_of_mem hA hx]
  exact hx

theorem partCell_eq_of_mem_partCell {n : ℤ} {x y : Ω} (hy : y ∈ partCell C n x) :
    partCell C n y = partCell C n x :=
  h.partCell_eq_of_mem (h.partCell_mem n x) hy

theorem measurableSet_partCell (n : ℤ) (x : Ω) : MeasurableSet (partCell C n x) :=
  h.measurableSet n _ (h.partCell_mem n x)

theorem measure_partCell_ne_top (n : ℤ) (x : Ω) : μ (partCell C n x) ≠ ∞ :=
  (h.measure_lt_top n _ (h.partCell_mem n x)).ne

theorem partCell_subset_sub_one (n : ℤ) (x : Ω) : partCell C n x ⊆ partCell C (n - 1) x := by
  obtain ⟨A', hA', hsub⟩ := h.exists_superset n _ (h.partCell_mem n x) ⟨x, h.mem_partCell n x⟩
  rw [h.partCell_eq_of_mem hA' (hsub (h.mem_partCell n x))]
  exact hsub

theorem measure_partCell_sub_one_le (n : ℤ) (x : Ω) :
    μ (partCell C (n - 1) x) ≤ N₀ * μ (partCell C n x) :=
  h.measure_le n _ (h.partCell_mem n x) ⟨x, h.mem_partCell n x⟩ _ (h.partCell_mem (n - 1) x)
    (h.partCell_subset_sub_one n x)

/-- The partitions are nested: `C_n(x) ⊂ C_m(x)` for `m ≤ n` (p. 76). -/
theorem partCell_subset_of_le {m n : ℤ} (hmn : m ≤ n) (x : Ω) :
    partCell C n x ⊆ partCell C m x := by
  induction n, hmn using Int.leInduction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine Subset.trans ?_ ih
    simpa using h.partCell_subset_sub_one (k + 1) x

/-- If `y ∈ C_n(x)` then `C_m(y) = C_m(x)` for all `m ≤ n` (p. 76). -/
theorem partCell_eq_of_le {m n : ℤ} (hmn : m ≤ n) {x y : Ω} (hy : y ∈ partCell C n x) :
    partCell C m y = partCell C m x :=
  h.partCell_eq_of_mem_partCell (h.partCell_subset_of_le hmn x hy)

theorem tendsto_measure_partCell (x : Ω) :
    Tendsto (fun n => μ (partCell C n x)) atBot (𝓝 ∞) :=
  tendsto_nhds_top_mono h.tendsto_iInf
    (Eventually.of_forall fun n => iInf₂_le _ (h.partCell_mem n x))

/-- A function which is constant on the elements of `ℂ_n` is measurable. -/
theorem measurable_of_partCell {β : Type*} [MeasurableSpace β] {F : Ω → β} (n : ℤ)
    (hF : ∀ x y, y ∈ partCell C n x → F y = F x) : Measurable F := by
  intro S hS
  have hpre : F ⁻¹' S = ⋃₀ {A | A ∈ C n ∧ ∃ x ∈ A, F x ∈ S} := by
    ext y
    refine ⟨fun hy => ⟨partCell C n y, ⟨h.partCell_mem n y, y, h.mem_partCell n y, hy⟩,
      h.mem_partCell n y⟩, ?_⟩
    rintro ⟨A, ⟨hA, x, hxA, hxS⟩, hyA⟩
    have hxy := hF x y (by rw [h.partCell_eq_of_mem hA hxA]; exact hyA)
    simpa [mem_preimage, hxy] using hxS
  rw [hpre]
  exact MeasurableSet.sUnion ((h.countable n).mono fun A hA => hA.1)
    fun A hA => h.measurableSet n A hA.1

theorem measurable_cellLAvg (g : Ω → ℝ≥0∞) (n : ℤ) : Measurable (cellLAvg μ C g n) :=
  h.measurable_of_partCell n fun x y hy => by
    simp only [cellLAvg, h.partCell_eq_of_mem_partCell hy]

theorem measurable_condAvg (f : Ω → ℝ) (n : ℤ) : Measurable (condAvgR μ C f n) :=
  h.measurable_of_partCell n fun x y hy => by
    simp only [condAvgR, h.partCell_eq_of_mem_partCell hy]

theorem measurable_dyadicMaximal (f : Ω → ℝ) : Measurable (dyadicMaximalR μ C f) :=
  Measurable.iSup fun n => h.measurable_cellLAvg (fun y => ‖f y‖ₑ) n

theorem measurable_dyadicSharp (f : Ω → ℝ) : Measurable (dyadicSharpR μ C f) := by
  refine Measurable.iSup fun n => h.measurable_of_partCell n fun x y hy => ?_
  simp only [h.partCell_eq_of_mem_partCell hy]

/-- For `Γ` a union of elements of `ℂ_n`: `∫_Γ g|_n dμ = ∫_Γ g dμ` (p. 76, for `g ≥ 0`). -/
theorem setLIntegral_cellLAvg (g : Ω → ℝ≥0∞) {n : ℤ} {S : Set (Set Ω)} (hS : S ⊆ C n) :
    ∫⁻ x in ⋃₀ S, cellLAvg μ C g n x ∂μ = ∫⁻ x in ⋃₀ S, g x ∂μ := by
  have hc : S.Countable := (h.countable n).mono hS
  have hm : ∀ A ∈ S, MeasurableSet A := fun A hA => h.measurableSet n A (hS hA)
  have hd : S.PairwiseDisjoint id := (h.pairwiseDisjoint n).subset hS
  rw [sUnion_eq_biUnion, lintegral_biUnion hc hm hd, lintegral_biUnion hc hm hd]
  refine tsum_congr fun A => ?_
  have hA : (A : Set Ω) ∈ C n := hS A.2
  rw [setLIntegral_congr_fun (hm A A.2) (g := fun _ => ⨍⁻ y in (A : Set Ω), g y ∂μ)
    fun x hx => by simp only [cellLAvg, h.partCell_eq_of_mem hA hx]]
  rw [setLIntegral_const, mul_comm, measure_mul_setLAverage _ (h.measure_lt_top n _ hA).ne]

/-- **Krylov, Lemma 3.1.6 (i) (p. 75)**, for nonnegative functions with values in `ℝ≥0∞`:
`∫_Ω g|_τ I_{τ<∞} μ(dx) = ∫_Ω g I_{τ<∞} μ(dx)`. -/
theorem setLIntegral_cellLAvgAt {τ : Ω → WithTop ℤ} (hτ : IsStoppingTime C τ)
    (g : Ω → ℝ≥0∞) :
    ∫⁻ x in {x | τ x ≠ ⊤}, cellLAvgAt μ C g (τ x) x ∂μ = ∫⁻ x in {x | τ x ≠ ⊤}, g x ∂μ := by
  choose S hSC hSeq using hτ
  have hU : {x | τ x ≠ ⊤} = ⋃ n : ℤ, {x | τ x = n} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hx => ⟨(τ x).untop hx, (WithTop.coe_untop _ hx).symm⟩,
      fun ⟨n, hn⟩ => hn ▸ WithTop.coe_ne_top⟩
  have hmeas : ∀ n : ℤ, MeasurableSet {x | τ x = n} := fun n => by
    rw [hSeq n]
    exact MeasurableSet.sUnion ((h.countable n).mono (hSC n))
      fun A hA => h.measurableSet n A (hSC n hA)
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ => {x | τ x = n}) := fun m n hmn =>
    disjoint_left.2 fun x (hm : τ x = m) (hn : τ x = n) =>
      hmn (WithTop.coe_injective (hm.symm.trans hn))
  rw [hU, lintegral_iUnion hmeas hdisj, lintegral_iUnion hmeas hdisj]
  refine tsum_congr fun n => ?_
  rw [setLIntegral_congr_fun (hmeas n) (g := cellLAvg μ C g n) fun x (hx : τ x = n) => by
    simp [cellLAvgAt, hx]]
  rw [hSeq n]
  exact h.setLIntegral_cellLAvg g (hSC n)

end IsFiltrationOfPartitionsR

end ReactionDiffusionLib.Krylov

end
