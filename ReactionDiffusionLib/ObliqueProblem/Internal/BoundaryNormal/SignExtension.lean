/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.NormalContinuity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Lower bounds and a smooth sign function for oblique boundary data

Let `Ω` be a `C^{2,α}` domain with inward unit normal `ν = TauCeti.PDE.inwardUnitNormal Ω`, and let
`β` be continuous on `∂Ω` with `⟪β, -ν⟫ ≠ 0` on `∂Ω`. Since `∂Ω` is compact and `ν` is continuous
on `∂Ω`:

* `|⟪β, -ν⟫|` is bounded below by some `κ > 0` on `∂Ω`; if moreover `γ ⟪β, -ν⟫ > 0` on `∂Ω` and
  `γ` is continuous on `∂Ω`, then `|γ| ≥ γ₀ > 0` on `∂Ω`;
* the sign of `⟪β, -ν⟫` is the restriction to `∂Ω` of a smooth function `σ : ℝⁿ → [-1, 1]` with
  globally Lipschitz `σ` and `Dσ`, bounded `Dσ`, and `Dσ = 0` near `∂Ω`; in particular `Dσ ≠ 0`
  only at points of `Ω̄` whose `δ`-ball lies in `Ω`, for a fixed `δ > 0`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_pos_le_abs_of_continuousOn`.
* `ReactionDiffusionLib.ObliqueProblem.exists_pos_le_abs_inner_inwardUnitNormal`.
* `ReactionDiffusionLib.ObliqueProblem.exists_pos_le_abs_of_mul_inner_pos`.
* `ReactionDiffusionLib.ObliqueProblem.exists_contDiff_sign_of_isClosed`.
* `ReactionDiffusionLib.ObliqueProblem.exists_contDiff_sign_inner_inwardUnitNormal`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal ContDiff Manifold

variable {n : ℕ}

/-- A continuous real function without zeros on a compact set is bounded away from zero there. -/
theorem exists_pos_le_abs_of_continuousOn {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {g : X → ℝ} (hg : ContinuousOn g K) (h0 : ∀ z ∈ K, g z ≠ 0) :
    ∃ c > 0, ∀ z ∈ K, c ≤ |g z| := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hg.abs
  exact ⟨|g z₀|, abs_pos.2 (h0 z₀ hz₀), fun z hz ↦ hmin hz⟩

/-- A vector field continuous on `closure Ω` through an extension agreeing with it on `∂Ω` is
continuous on `∂Ω`. -/
theorem continuousOn_frontier_of_extension {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {Ω : Set X} {g g' : X → Y} (hEq : EqOn g' g (frontier Ω))
    (hc : ContinuousOn g' (closure Ω)) : ContinuousOn g (frontier Ω) :=
  (hc.mono frontier_subset_closure).congr hEq.symm

/-- `z ↦ ⟪β z, -ν z⟫` is continuous on `∂Ω` when `β` is. -/
theorem continuousOn_inner_inwardUnitNormal {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hβ : ContinuousOn β (frontier Ω)) :
    ContinuousOn (fun z ↦ ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) (frontier Ω) :=
  hβ.inner (continuousOn_inwardUnitNormal hΩ).neg

/-- **Uniform obliqueness.** If `⟪β, -ν⟫ ≠ 0` on `∂Ω`, then `|⟪β, -ν⟫| ≥ κ > 0` on `∂Ω`. -/
theorem exists_pos_le_abs_inner_inwardUnitNormal {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hβ : ContinuousOn β (frontier Ω))
    (hobl : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0) :
    ∃ κ > 0, ∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ| :=
  exists_pos_le_abs_of_continuousOn (isCompact_frontier_of_isC2AlphaDomain hΩ)
    (continuousOn_inner_inwardUnitNormal hΩ hβ) hobl

/-- If `γ ⟪β, -ν⟫ > 0` on `∂Ω` with `γ` continuous on `∂Ω`, then `|γ| ≥ γ₀ > 0` on `∂Ω`. -/
theorem exists_pos_le_abs_of_mul_inner_pos {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : EuclideanSpace ℝ (Fin n) → ℝ} (hγ : ContinuousOn γ (frontier Ω))
    (hobl : ∀ z ∈ frontier Ω, 0 < γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) :
    ∃ γ₀ > 0, ∀ z ∈ frontier Ω, γ₀ ≤ |γ z| :=
  exists_pos_le_abs_of_continuousOn (isCompact_frontier_of_isC2AlphaDomain hΩ) hγ
    fun z hz h ↦ by simpa [h] using hobl z hz

/-- **Smooth sign function.** For disjoint closed sets `A`, `B` with `A` bounded there is a smooth
`σ : E → [-1, 1]`, equal to `1` on `A` and to `-1` on `B`, with `Dσ = 0` on an open set
`W ⊇ A ∪ B`, and with `σ`, `Dσ` globally Lipschitz and `Dσ` bounded (by one constant `C`). -/
theorem exists_contDiff_sign_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hAb : Bornology.IsBounded A) :
    ∃ (σ : E → ℝ) (W : Set E) (C : ℝ≥0), ContDiff ℝ ∞ σ ∧ (∀ x, |σ x| ≤ 1) ∧
      (∀ x ∈ A, σ x = 1) ∧ (∀ x ∈ B, σ x = -1) ∧ IsOpen W ∧ A ∪ B ⊆ W ∧
      (∀ x ∈ W, fderiv ℝ σ x = 0) ∧ LipschitzWith C σ ∧ LipschitzWith C (fderiv ℝ σ) ∧
      ∀ x, ‖fderiv ℝ σ x‖ ≤ C := by
  obtain ⟨R, hR⟩ := hAb.subset_ball 0
  set S : Set E := B ∪ (ball 0 R)ᶜ
  have hS : IsClosed S := hB.union isOpen_ball.isClosed_compl
  have hSA : Disjoint S A := by
    refine disjoint_union_left.2 ⟨hAB.symm, ?_⟩
    exact disjoint_compl_left_iff_subset.2 hR
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤) hS hA hSA
  obtain ⟨W₀, hW₀, hSW₀, hW₀f⟩ := eventually_nhdsSet_iff_exists.1 hf0
  obtain ⟨W₁, hW₁, hAW₁, hW₁f⟩ := eventually_nhdsSet_iff_exists.1 hf1
  have hfc : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 f.contMDiff
  set σ : E → ℝ := fun x ↦ 2 * f x - 1
  have hσ : ContDiff ℝ ∞ σ := (contDiff_const.mul hfc).sub contDiff_const
  have hDσ0 : ∀ x ∈ W₀ ∪ W₁, fderiv ℝ σ x = 0 := by
    rintro x (hx | hx)
    · have : σ =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [hW₀.mem_nhds hx] with y hy
        simp [σ, hW₀f y hy]
      rw [this.fderiv_eq, fderiv_const_apply]
    · have : σ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hW₁.mem_nhds hx] with y hy
        simp [σ, hW₁f y hy]
        norm_num
      rw [this.fderiv_eq, fderiv_const_apply]
  have hcs1 : HasCompactSupport (fderiv ℝ σ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx ↦ ?_
    refine hDσ0 x (Or.inl (hSW₀ (Or.inr fun hxb ↦ hx (ball_subset_closedBall hxb))))
  have hcs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ σ)) := hcs1.fderiv (𝕜 := ℝ)
  have hσ1 : ContDiff ℝ 1 (fderiv ℝ σ) := hσ.fderiv_right (by simp)
  obtain ⟨C₁, hC₁⟩ := (hσ.continuous_fderiv (by simp)).bounded_above_of_compact_support hcs1
  obtain ⟨C₂, hC₂⟩ := (hσ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support hcs2
  set C : ℝ≥0 := (max C₁ C₂).toNNReal
  have hC₁C : ∀ x, ‖fderiv ℝ σ x‖ ≤ C := fun x ↦
    ((hC₁ x).trans (le_max_left _ _)).trans (Real.le_coe_toNNReal _)
  have hC₂C : ∀ x, ‖fderiv ℝ (fderiv ℝ σ) x‖₊ ≤ C := fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact ((hC₂ x).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _)
  refine ⟨σ, W₀ ∪ W₁, C, hσ, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, hW₀.union hW₁,
    fun x hx ↦ ?_, hDσ0, ?_, ?_, hC₁C⟩
  · obtain ⟨h0, h1⟩ := hf01 x
    rw [abs_le]
    constructor <;> simp only [σ] <;> linarith
  · simp [σ, hW₁f x (hAW₁ hx)]
    norm_num
  · simp [σ, hW₀f x (hSW₀ (Or.inl hx))]
  · rcases hx with hx | hx
    · exact Or.inr (hAW₁ hx)
    · exact Or.inl (hSW₀ (Or.inl hx))
  · refine lipschitzWith_of_nnNorm_fderiv_le (hσ.differentiable (by simp)) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hC₁C x
  · exact lipschitzWith_of_nnNorm_fderiv_le (hσ1.differentiable one_ne_zero) hC₂C

/-- **Smooth extension of the sign of `⟪β, -ν⟫`.** Let `Ω` be a `C^{2,α}` domain and `β`
continuous on `∂Ω` with `⟪β, -ν⟫ ≠ 0` on `∂Ω`. There is a smooth `σ : ℝⁿ → [-1, 1]` with
`σ = ±1` and `σ ⟪β, -ν⟫ > 0` on `∂Ω`, with `σ` and `Dσ` globally `C`-Lipschitz and `‖Dσ‖ ≤ C`,
and a `δ > 0` such that `Dσ x ≠ 0` at `x ∈ Ω̄` forces `B_δ(x) ⊆ Ω`. -/
theorem exists_contDiff_sign_inner_inwardUnitNormal {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hβ : ContinuousOn β (frontier Ω))
    (hobl : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0) :
    ∃ (σ : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ≥0) (δ : ℝ), ContDiff ℝ ∞ σ ∧
      (∀ x, |σ x| ≤ 1) ∧
      (∀ z ∈ frontier Ω, (σ z = 1 ∨ σ z = -1) ∧ 0 < σ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) ∧
      LipschitzWith C σ ∧ LipschitzWith C (fderiv ℝ σ) ∧ (∀ x, ‖fderiv ℝ σ x‖ ≤ C) ∧
      0 < δ ∧ ∀ x ∈ closure Ω, fderiv ℝ σ x ≠ 0 → ball x δ ⊆ Ω := by
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪β z, -inwardUnitNormal Ω z⟫_ℝ
  have hg : ContinuousOn g (frontier Ω) := continuousOn_inner_inwardUnitNormal hΩ hβ
  set A := frontier Ω ∩ g ⁻¹' Ici 0
  set B := frontier Ω ∩ g ⁻¹' Iic 0
  have hA : IsClosed A := hg.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Ici
  have hB : IsClosed B := hg.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Iic
  have hAB : Disjoint A B := by
    refine disjoint_left.2 fun x hxA hxB ↦ hobl x hxA.1 ?_
    exact le_antisymm hxB.2 hxA.2
  have hAb : Bornology.IsBounded A :=
    (isCompact_frontier_of_isC2AlphaDomain hΩ).isBounded.subset inter_subset_left
  obtain ⟨σ, W, C, hσ, hσ1, hσA, hσB, hW, hABW, hW0, hL, hDL, hDb⟩ :=
    exists_contDiff_sign_of_isClosed hA hB hAB hAb
  have hfrW : frontier Ω ⊆ W := fun z hz ↦ by
    rcases le_total 0 (g z) with h | h
    · exact hABW (Or.inl ⟨hz, h⟩)
    · exact hABW (Or.inr ⟨hz, h⟩)
  have hKc : IsCompact (closure Ω ∩ Wᶜ) := hΩ.isCompact_closure.inter_right hW.isClosed_compl
  have hKcΩ : closure Ω ∩ Wᶜ ⊆ Ω := by
    rintro x ⟨hxc, hxW⟩
    by_contra hxΩ
    refine hxW (hfrW ⟨hxc, ?_⟩)
    rwa [hΩ.isOpen.interior_eq]
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open hΩ.isOpen hKcΩ
  refine ⟨σ, C, δ, hσ, hσ1, fun z hz ↦ ?_, hL, hDL, hDb, hδ, fun x hx hDx ↦ ?_⟩
  · rcases lt_or_gt_of_ne (hobl z hz) with h | h
    · have hzB : z ∈ B := ⟨hz, h.le⟩
      rw [hσB z hzB]
      exact ⟨Or.inr rfl, by simpa [g] using h⟩
    · have hzA : z ∈ A := ⟨hz, h.le⟩
      rw [hσA z hzA]
      exact ⟨Or.inl rfl, by simpa [g] using h⟩
  · have hxK : x ∈ closure Ω ∩ Wᶜ := ⟨hx, fun hxW ↦ hDx (hW0 x hxW)⟩
    exact ball_subset_closedBall.trans ((closedBall_subset_cthickening hxK δ).trans hδΩ)

end ReactionDiffusionLib.ObliqueProblem
