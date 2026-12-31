/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.SpaceChangeJ
public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Chart
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Folding onto the half-space `{x₀ ≥ 0}` (internal)

`fold x = x + (|x₀| − x₀) e₀` is `x` on `{x₀ ≥ 0}` and the reflection `σ x` on `{x₀ < 0}`; it is
continuous and norm preserving. An even extension across `{x₀ = 0}` is a composition with `fold`.
The sign `sg k x` is `−1` for `k = 0` on `{x₀ < 0}` and `1` otherwise: odd derivatives of even
functions carry it. For a function `g` on `ℝⁿ × ℝ` that is even in `x₀`, the `L^p` norm on
`B_ρ × J` is at most `2^{1/p}` times the norm on the upper half (`eLpNorm_le_of_even`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.fold`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.eLpNorm_le_of_even`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `fold x = x + (|x₀| − x₀) e₀`. -/
def fold (hn : 0 < n) (x : 𝔼) : 𝔼 := x + (|x ⟨0, hn⟩| - x ⟨0, hn⟩) • e0 hn

/-- The sign carried by odd derivatives: `−1` for `k = 0` on `{x₀ < 0}`, `1` otherwise. -/
def sg (hn : 0 < n) (k : Fin n) (x : 𝔼) : ℝ := if k = ⟨0, hn⟩ ∧ x ⟨0, hn⟩ < 0 then -1 else 1

theorem continuous_fold (hn : 0 < n) : Continuous (fold hn) := by unfold fold; fun_prop

theorem fold_of_nonneg (hn : 0 < n) {x : 𝔼} (hx : 0 ≤ x ⟨0, hn⟩) : fold hn x = x := by
  simp [fold, abs_of_nonneg hx]

theorem fold_of_neg (hn : 0 < n) {x : 𝔼} (hx : x ⟨0, hn⟩ < 0) : fold hn x = refl0 hn x := by
  ext k
  simp only [fold, abs_of_neg hx, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul, refl0_apply, sgn0]
  split_ifs with h
  · subst h; ring
  · ring

theorem fold_apply_zero (hn : 0 < n) (x : 𝔼) : fold hn x ⟨0, hn⟩ = |x ⟨0, hn⟩| := by
  simp [fold]

theorem fold_refl0 (hn : 0 < n) (x : 𝔼) : fold hn (refl0 hn x) = fold hn x := by
  rcases lt_trichotomy (x ⟨0, hn⟩) 0 with h | h | h
  · rw [fold_of_nonneg hn (by rw [refl0_zero_coord]; linarith), fold_of_neg hn h]
  · have hx : refl0 hn x = x := by
      ext k; rw [refl0_apply]; simp only [sgn0]; split_ifs with hk
      · subst hk; rw [h]; ring
      · ring
    rw [hx]
  · rw [fold_of_neg hn (by rw [refl0_zero_coord]; linarith), refl0_refl0,
      fold_of_nonneg hn h.le]

theorem norm_refl0 (hn : 0 < n) (x : 𝔼) : ‖refl0 hn x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [refl0_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  simp only [sgn0]; split_ifs <;> simp

theorem norm_fold (hn : 0 < n) (x : 𝔼) : ‖fold hn x‖ = ‖x‖ := by
  rcases le_or_gt 0 (x ⟨0, hn⟩) with h | h
  · rw [fold_of_nonneg hn h]
  · rw [fold_of_neg hn h, norm_refl0]

theorem sg_of_nonneg (hn : 0 < n) (k : Fin n) {x : 𝔼} (hx : 0 ≤ x ⟨0, hn⟩) : sg hn k x = 1 := by
  simp [sg, not_lt.2 hx]

theorem sg_of_neg (hn : 0 < n) (k : Fin n) {x : 𝔼} (hx : x ⟨0, hn⟩ < 0) :
    sg hn k x = sgn0 hn k := by
  simp [sg, sgn0, hx]

theorem sg_mul_self (hn : 0 < n) (k : Fin n) (x : 𝔼) : sg hn k x * sg hn k x = 1 := by
  simp only [sg]; split_ifs <;> norm_num

theorem abs_sg (hn : 0 < n) (k : Fin n) (x : 𝔼) : |sg hn k x| = 1 := by
  simp only [sg]; split_ifs <;> norm_num

theorem sg_of_ne (hn : 0 < n) {k : Fin n} (hk : k ≠ ⟨0, hn⟩) (x : 𝔼) : sg hn k x = 1 := by
  simp [sg, hk]

theorem measurable_sg (hn : 0 < n) (k : Fin n) : Measurable (sg hn k) := by
  unfold sg
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter
    (measurableSet_lt (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ).continuous.measurable
      measurable_const)

/-- The reflection `(x, t) ↦ (σ x, t)` preserves Lebesgue measure. -/
theorem measurePreserving_refl0X (hn : 0 < n) :
    MeasurePreserving (fun z : 𝕏 => (refl0 hn z.1, z.2)) volume volume := by
  have h1 : MeasurePreserving (refl0 hn) (volume : Measure 𝔼) volume := by
    have hiso : ∀ x, ‖refl0 hn x‖ = ‖x‖ := norm_refl0 hn
    let e : 𝔼 ≃ₗᵢ[ℝ] 𝔼 :=
      { toLinearEquiv := LinearEquiv.ofInvolutive (refl0 hn : 𝔼 →ₗ[ℝ] 𝔼) (refl0_refl0 hn)
        norm_map' := hiso }
    exact e.measurePreserving
  rw [Measure.volume_eq_prod]
  exact h1.prod (MeasurePreserving.id volume)

/-- The hyperplane `{x₀ = 0}` in `ℝⁿ × ℝ` is a null set. -/
theorem volume_hyp0 (hn : 0 < n) : volume {z : 𝕏 | z.1 ⟨0, hn⟩ = 0} = 0 := by
  rw [Measure.volume_eq_prod]
  have : {z : 𝕏 | z.1 ⟨0, hn⟩ = 0} = {x : 𝔼 | x ⟨0, hn⟩ = 0} ×ˢ (univ : Set ℝ) := by
    ext z; simp
  rw [this, Measure.prod_prod]
  have h0 : (volume : Measure 𝔼) {x : 𝔼 | x ⟨0, hn⟩ = 0} = 0 := by
    have hsub : {x : 𝔼 | x ⟨0, hn⟩ = 0} =
        ((LinearMap.ker (EuclideanSpace.projₗ (⟨0, hn⟩ : Fin n) : 𝔼 →ₗ[ℝ] ℝ)) : Set 𝔼) := by
      ext x; simp [EuclideanSpace.projₗ]
    rw [hsub]
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.projₗ (⟨0, hn⟩ : Fin n) : 𝔼 →ₗ[ℝ] ℝ) := by
      rw [htop]; trivial
    simp at this
  rw [h0, zero_mul]

/-- `B_ρ × J` is, up to a null set, the union of its two halves. -/
theorem restrict_le_add_halves (hn : 0 < n) (ρ : ℝ) (J : Set ℝ) :
    volume.restrict (ball (0 : 𝔼) ρ ×ˢ J) ≤
      volume.restrict ((ball 0 ρ ∩ {x | 0 < x ⟨0, hn⟩}) ×ˢ J) +
        volume.restrict ((ball 0 ρ ∩ {x | x ⟨0, hn⟩ < 0}) ×ˢ J) := by
  have hsub : ball (0 : 𝔼) ρ ×ˢ J ⊆ ((ball 0 ρ ∩ {x | 0 < x ⟨0, hn⟩}) ×ˢ J ∪
      (ball 0 ρ ∩ {x | x ⟨0, hn⟩ < 0}) ×ˢ J) ∪ {z : 𝕏 | z.1 ⟨0, hn⟩ = 0} := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rcases lt_trichotomy (x ⟨0, hn⟩) 0 with h | h | h
    · exact Or.inl (Or.inr ⟨⟨hx, h⟩, ht⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨⟨hx, h⟩, ht⟩)
  calc volume.restrict (ball (0 : 𝔼) ρ ×ˢ J)
      ≤ volume.restrict (((ball 0 ρ ∩ {x | 0 < x ⟨0, hn⟩}) ×ˢ J ∪
          (ball 0 ρ ∩ {x | x ⟨0, hn⟩ < 0}) ×ˢ J) ∪ {z : 𝕏 | z.1 ⟨0, hn⟩ = 0}) :=
        Measure.restrict_mono hsub le_rfl
    _ ≤ volume.restrict ((ball 0 ρ ∩ {x | 0 < x ⟨0, hn⟩}) ×ˢ J ∪
          (ball 0 ρ ∩ {x | x ⟨0, hn⟩ < 0}) ×ˢ J) +
          volume.restrict {z : 𝕏 | z.1 ⟨0, hn⟩ = 0} := Measure.restrict_union_le _ _
    _ ≤ _ := by
        rw [Measure.restrict_eq_zero.2 (volume_hyp0 hn), add_zero]
        exact Measure.restrict_union_le _ _

/-- The reflection `(x, t) ↦ (σ x, t)` is a measurable embedding. -/
theorem measurableEmbedding_refl0X (hn : 0 < n) :
    MeasurableEmbedding (fun z : 𝕏 => (refl0 hn z.1, z.2)) := by
  have hc : Continuous (fun z : 𝕏 => (refl0 hn z.1, z.2)) := by fun_prop
  let e : 𝕏 ≃ᵐ 𝕏 :=
    { toFun := fun z => (refl0 hn z.1, z.2)
      invFun := fun z => (refl0 hn z.1, z.2)
      left_inv := fun z => by simp [refl0_refl0]
      right_inv := fun z => by simp [refl0_refl0]
      measurable_toFun := hc.measurable
      measurable_invFun := hc.measurable }
  exact e.measurableEmbedding

/-- **`L^p` norm of an even function** on `B_ρ × J` is at most `2^{1/p}` times the norm on the
upper half `(B_ρ ∩ {x₀ > 0}) × J`. -/
theorem eLpNorm_le_of_even (hn : 0 < n) {ρ : ℝ} {J : Set ℝ} (hJ : MeasurableSet J) {p : ℝ}
    (hp : 0 < p) {g : 𝕏 → ℝ} (hg : ∀ z : 𝕏, g (refl0 hn z.1, z.2) = g z)
    (hgm : AEStronglyMeasurable g (volume.restrict (ball 0 ρ ×ˢ J))) :
    eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 ρ ×ˢ J)) ≤
      2 ^ (1 / p) * eLpNorm g (ENNReal.ofReal p)
        (volume.restrict ((ball 0 ρ ∩ {x | 0 < x ⟨0, hn⟩}) ×ˢ J)) := by
  set Sp : Set 𝕏 := (ball 0 ρ ∩ {x | 0 < x ⟨0, hn⟩}) ×ˢ J with hSp
  set Sm : Set 𝕏 := (ball 0 ρ ∩ {x | x ⟨0, hn⟩ < 0}) ×ˢ J with hSm
  have hpq : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc0 : Continuous fun x : 𝔼 => x ⟨0, hn⟩ :=
    (EuclideanSpace.proj (⟨0, hn⟩ : Fin n) : 𝔼 →L[ℝ] ℝ).continuous
  have hSpm : MeasurableSet Sp :=
    (measurableSet_ball.inter (measurableSet_lt measurable_const hc0.measurable)).prod hJ
  have hsym : ∫⁻ z in Sm, ‖g z‖ₑ ^ p = ∫⁻ z in Sp, ‖g z‖ₑ ^ p := by
    have hmp := measurePreserving_refl0X hn (n := n)
    have hpre : (fun z : 𝕏 => (refl0 hn z.1, z.2)) ⁻¹' Sp = Sm := by
      ext ⟨x, t⟩
      simp only [hSp, hSm, mem_preimage, mem_prod, mem_inter_iff, mem_ball, dist_zero_right,
        norm_refl0, mem_ofPred_eq, refl0_zero_coord, Left.neg_pos_iff]
    have := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_refl0X hn)
      (fun z => ‖g z‖ₑ ^ p) Sp
    rw [hpre] at this
    simpa only [hg] using this
  have hlint : ∫⁻ z in ball 0 ρ ×ˢ J, ‖g z‖ₑ ^ p ≤ 2 * ∫⁻ z in Sp, ‖g z‖ₑ ^ p := by
    calc ∫⁻ z in ball 0 ρ ×ˢ J, ‖g z‖ₑ ^ p
        ≤ ∫⁻ z, ‖g z‖ₑ ^ p ∂(volume.restrict Sp + volume.restrict Sm) :=
          lintegral_mono' (restrict_le_add_halves hn ρ J) le_rfl
      _ = 2 * ∫⁻ z in Sp, ‖g z‖ₑ ^ p := by rw [lintegral_add_measure, hsym, two_mul]
  have hsub : Sp ⊆ ball 0 ρ ×ˢ J := fun z hz => ⟨hz.1.1, hz.2⟩
  rw [eLpNorm_eq_eLpNorm' hpq hpt hgm, eLpNorm_eq_eLpNorm' hpq hpt
    (hgm.mono_measure (Measure.restrict_mono hsub le_rfl)), eLpNorm'_eq_lintegral_eNorm,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  calc (∫⁻ z in ball 0 ρ ×ˢ J, ‖g z‖ₑ ^ p) ^ (1 / p)
      ≤ (2 * ∫⁻ z in Sp, ‖g z‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = 2 ^ (1 / p) * (∫⁻ z in Sp, ‖g z‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
