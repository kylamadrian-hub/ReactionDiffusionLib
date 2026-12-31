/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSHarnack

/-!
# Summing cell estimates over a lattice of parabolic cells (internal)

* `lintegral_le_of_partition`: if a countable family of pairwise disjoint measurable cells
  covers `S`, each cell meeting `S` lies in `S'` and carries `∫_{S ∩ cell} f ≤ M |cell|`, then
  `∫_S f ≤ M |S'|`.
* `pcell`: the lattice cells `(x_L + ρ(κ + [0, 1)ⁿ)) × (τ_L + h₀ρ²[j, j + 1))`, `κ ∈ ℤⁿ`,
  `j ∈ ℤ`; they are measurable, pairwise disjoint and cover space-time; in the rescaled
  coordinates of their corner they are the unit cell `[0, 1)ⁿ × [0, h₀)` (`pcell_preimage`), and
  `|pcell| = h₀ ρ^{n+2}` (`volume_pcell`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.lintegral_le_of_partition`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.volume_pcell`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology

/-- **Summing cell estimates.** -/
theorem lintegral_le_of_partition {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {S S' : Set α} {c : ι → Set α} (hc : ∀ i, MeasurableSet (c i))
    (hdisj : Pairwise (Function.onFun Disjoint c)) (hcover : S ⊆ ⋃ i, c i)
    (hS : MeasurableSet S) (hS' : MeasurableSet S') {f : α → ℝ≥0∞} {M : ℝ≥0∞}
    (hcell : ∀ i, (S ∩ c i).Nonempty → ∫⁻ x in S ∩ c i, f x ∂μ ≤ M * μ (c i))
    (hsub : ∀ i, (S ∩ c i).Nonempty → c i ⊆ S') :
    ∫⁻ x in S, f x ∂μ ≤ M * μ S' := by
  have hSU : S = ⋃ i, S ∩ c i := by
    rw [← inter_iUnion]; exact (inter_eq_left.2 hcover).symm
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => S ∩ c i) := fun i j hij =>
    (hdisj hij).mono inter_subset_right inter_subset_right
  have hdisj'' : Pairwise (Function.onFun Disjoint fun i => c i ∩ S') := fun i j hij =>
    (hdisj hij).mono inter_subset_left inter_subset_left
  have hle : ∀ i, ∫⁻ x in S ∩ c i, f x ∂μ ≤ M * μ (c i ∩ S') := by
    intro i
    rcases (S ∩ c i).eq_empty_or_nonempty with h | h
    · rw [h, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
    · rw [inter_eq_left.2 (hsub i h)]; exact hcell i h
  calc ∫⁻ x in S, f x ∂μ = ∫⁻ x in ⋃ i, S ∩ c i, f x ∂μ := by rw [← hSU]
    _ = ∑' i, ∫⁻ x in S ∩ c i, f x ∂μ :=
        lintegral_iUnion (fun i => hS.inter (hc i)) hdisj' f
    _ ≤ ∑' i, M * μ (c i ∩ S') := tsum_le_tsum hle
    _ = M * μ (⋃ i, c i ∩ S') := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj'' fun i => (hc i).inter hS']
    _ ≤ M * μ S' := by
        gcongr
        exact iUnion_subset fun i => inter_subset_right

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The lattice cell of index `(κ, j)`. -/
@[expose] def pcell (xL : 𝔼) (τL ρ h₀ : ℝ) (ij : (Fin n → ℤ) × ℤ) : Set (𝔼 × ℝ) :=
  {X | (∀ i, (X.1 - xL) i ∈ Ico (ρ * ij.1 i) (ρ * (ij.1 i + 1))) ∧
    X.2 - τL ∈ Ico (h₀ * ρ ^ 2 * ij.2) (h₀ * ρ ^ 2 * (ij.2 + 1))}

/-- The corner of a lattice cell. -/
@[expose] def pcellCorner (xL : 𝔼) (τL ρ h₀ : ℝ) (ij : (Fin n → ℤ) × ℤ) : 𝔼 × ℝ :=
  (xL + ρ • WithLp.toLp 2 (fun i => (ij.1 i : ℝ)), τL + ρ ^ 2 * (h₀ * ij.2))

theorem measurableSet_pcell (xL : 𝔼) (τL ρ h₀ : ℝ) (ij : (Fin n → ℤ) × ℤ) :
    MeasurableSet (pcell xL τL ρ h₀ ij) := by
  have h1 : MeasurableSet
      {X : 𝔼 × ℝ | ∀ i, (X.1 - xL) i ∈ Ico (ρ * ij.1 i) (ρ * (ij.1 i + 1))} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_Ico.preimage (by fun_prop)
  have h2 : MeasurableSet {X : 𝔼 × ℝ |
      X.2 - τL ∈ Ico (h₀ * ρ ^ 2 * ij.2) (h₀ * ρ ^ 2 * (ij.2 + 1))} :=
    measurableSet_Ico.preimage (by fun_prop)
  exact h1.inter h2

theorem floor_eq_of_mem_Ico {a ρ : ℝ} (hρ : 0 < ρ) {k : ℤ} (h : a ∈ Ico (ρ * k) (ρ * (k + 1))) :
    ⌊a / ρ⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hρ]; linarith [h.1]
  · rw [div_lt_iff₀ hρ]; linarith [h.2]

theorem pcell_pairwise_disjoint (xL : 𝔼) (τL : ℝ) {ρ h₀ : ℝ} (hρ : 0 < ρ) (hh₀ : 0 < h₀) :
    Pairwise (Function.onFun Disjoint (pcell xL τL ρ h₀)) := by
  intro ij kl hne
  rw [Function.onFun, Set.disjoint_left]
  intro X hX hX'
  apply hne
  have hq : 0 < h₀ * ρ ^ 2 := by positivity
  refine Prod.ext (funext fun i => ?_) ?_
  · have := floor_eq_of_mem_Ico hρ (hX.1 i)
    rw [floor_eq_of_mem_Ico hρ (hX'.1 i)] at this
    exact this.symm
  · have := floor_eq_of_mem_Ico hq hX.2
    rw [floor_eq_of_mem_Ico hq hX'.2] at this
    exact this.symm

theorem mem_Ico_floor {a ρ : ℝ} (hρ : 0 < ρ) :
    a ∈ Ico (ρ * (⌊a / ρ⌋ : ℝ)) (ρ * ((⌊a / ρ⌋ : ℝ) + 1)) := by
  constructor
  · have := Int.floor_le (a / ρ)
    rw [le_div_iff₀ hρ] at this; linarith
  · have := Int.lt_floor_add_one (a / ρ)
    rw [div_lt_iff₀ hρ] at this; linarith

theorem pcell_cover (xL : 𝔼) (τL : ℝ) {ρ h₀ : ℝ} (hρ : 0 < ρ) (hh₀ : 0 < h₀) :
    (univ : Set (𝔼 × ℝ)) ⊆ ⋃ ij, pcell xL τL ρ h₀ ij := by
  intro X _
  have hq : 0 < h₀ * ρ ^ 2 := by positivity
  refine mem_iUnion.2 ⟨(fun i => ⌊(X.1 - xL) i / ρ⌋, ⌊(X.2 - τL) / (h₀ * ρ ^ 2)⌋),
    fun i => mem_Ico_floor hρ, mem_Ico_floor hq⟩

/-- In the rescaled coordinates of its corner, a lattice cell is `[0, 1)ⁿ × [0, h₀)`. -/
theorem pcell_preimage (xL : 𝔼) (τL : ℝ) {ρ h₀ : ℝ} (hρ : 0 < ρ)
    (ij : (Fin n → ℤ) × ℤ) :
    (fun z => pscale (pcellCorner xL τL ρ h₀ ij).1 (pcellCorner xL τL ρ h₀ ij).2 ρ (toE z)) ⁻¹'
      pcell xL τL ρ h₀ ij = dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ := by
  ext z
  simp only [mem_preimage, pcell, pcellCorner, pscale, toE, mem_ofPred_eq, mem_prod,
    dyadicCube_eq_pi, mem_univ_pi, mem_Ico]
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have key : ∀ i, ((xL + ρ • WithLp.toLp 2 fun i => (ij.1 i : ℝ)) + ρ • WithLp.toLp 2 z.1 -
      xL).ofLp i = ρ * ij.1 i + ρ * z.1 i := by
    intro i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  simp only [key, Pi.zero_apply, Int.cast_zero, zpow_zero, mul_one, zero_add]
  constructor
  · rintro ⟨h1, h2a, h2b⟩
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith [(h1 i).1]
    · nlinarith [(h1 i).2]
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h2a, h2b⟩
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith [(h1 i).1]
    · nlinarith [(h1 i).2]
    · nlinarith
    · nlinarith

/-- **The volume of a lattice cell**: `h₀ ρ^{n+2}`. -/
theorem volume_pcell (xL : 𝔼) (τL : ℝ) {ρ : ℝ} (h₀ : ℝ) (hρ : 0 < ρ)
    (ij : (Fin n → ℤ) × ℤ) :
    volume (pcell xL τL ρ h₀ ij) = ENNReal.ofReal (h₀ * ρ ^ (n + 2)) := by
  have h := lintegral_pscale (pcellCorner xL τL ρ h₀ ij).1 (pcellCorner xL τL ρ h₀ ij).2 hρ
    (fun _ => 1) (measurableSet_pcell xL τL ρ h₀ ij)
  rw [pcell_preimage xL τL hρ ij] at h
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero]
  have hcube : (volume : Measure (Fin n → ℝ)) (dyadicCube (0 : ℤ) (0 : Fin n → ℤ)) = 1 := by
    rw [dyadicCube_eq_pi, volume_pi_pi]
    simp
  rw [hcube, one_mul, ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
