/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.RfStrong
public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.LMPMeas
public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.ChartExists
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Local maximum principle near a boundary point and near an interior point (internal)

Lam–Lou, Corollary 1.2.8, locally. For a boundary point `x₀` (`boundary_local`): a Neumann
chart `F` (`exists_isNeumannChart`), the even reflection `rfU` of `u ∘ F`, a strong subsolution
of an equation with bounded measurable coefficients on `B_{ρ₁} × (0, T)` (`rf_strongSub`), the
local maximum principle `lmp_meas` on cylinders of a fixed radius `R` with tops at the rational
times of `(t₀, T)`, and the change of variables back to `x` (`eLpNorm_comp_fold_le` for the
norms; images of null sets under `F` are null). For an interior point (`interior_local`):
`lmp_meas` directly on `Ω × (0, T)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.boundary_local`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.interior_local`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace Metric TauCeti.PDE
open ReactionDiffusionLib.ParabolicEmbedding ReactionDiffusionLib.ParabolicEmbedding.Bounded
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Cylinders with tops at the rational times of `(t₀, T)` cover `S × (t₀, T)`. -/
theorem ae_of_rat_tops {S : Set 𝔼} (hS : MeasurableSet S) {t₀ T r : ℝ} (hr : 0 < r)
    {P : 𝕏 → Prop}
    (h : ∀ τ : ℚ, (τ : ℝ) ∈ Ioo t₀ T →
      ∀ᵐ Z ∂(volume.restrict (S ×ˢ Ioc ((τ : ℝ) - r) τ)), P Z) :
    ∀ᵐ Z ∂(volume.restrict (S ×ˢ Ioo t₀ T)), P Z := by
  have h' : ∀ τ : ℚ, ∀ᵐ Z ∂(volume.restrict (S ×ˢ Ioo t₀ T)),
      (τ : ℝ) ∈ Ioo t₀ T → Z ∈ S ×ˢ Ioc ((τ : ℝ) - r) τ → P Z := by
    intro τ
    by_cases hτ : (τ : ℝ) ∈ Ioo t₀ T
    · have := (ae_restrict_iff' (hS.prod measurableSet_Ioc)).1 (h τ hτ)
      exact ae_restrict_of_ae (this.mono fun Z hZ _ hZ' => hZ hZ')
    · exact Eventually.of_forall fun Z h => absurd h hτ
  filter_upwards [ae_all_iff.2 h', ae_restrict_mem (hS.prod measurableSet_Ioo)] with Z hZ hZm
  obtain ⟨τ, hτ1, hτ2⟩ := exists_rat_btwn
    (show Z.2 < min T (Z.2 + r) from lt_min hZm.2.2 (by linarith))
  exact hZ τ ⟨hZm.2.1.trans hτ1, hτ2.trans_le (min_le_left _ _)⟩
    ⟨hZm.1, by linarith [min_le_right T (Z.2 + r)], hτ1.le⟩

/-- The right side of Corollary 1.2.8. -/
abbrev rhs128 (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T p : ℝ)
    (f u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioc 0 T)) +
    eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict (Ω ×ˢ Ioc 0 T))

/-- **Local maximum principle near an interior point.** -/
theorem interior_local (hn : 0 < n) {Ω : Set 𝔼} (hΩo : IsOpen Ω) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω)
    {T p t₀ : ℝ} (hp : 0 < p) (ht₀ : t₀ ∈ Ioo 0 T) (Λ : ℝ) :
    ∃ W : Set 𝔼, IsOpen W ∧ x₀ ∈ W ∧ ∃ C : ℝ, 0 < C ∧ ∀ (b : 𝕏 → 𝔼) (c f u : 𝕏 → ℝ),
      ContinuousOn b (closure Ω ×ˢ Icc 0 T) → ContinuousOn c (closure Ω ×ˢ Icc 0 T) →
      (∀ X ∈ Ω ×ˢ Ioc 0 T, ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) (Ω ×ˢ Ioc 0 T) (fun _ => 1)
        (fun X => -b X) (fun X => -c X) f u →
      ∀ᵐ X ∂(volume.restrict ((W ∩ Ω) ×ˢ Ioo t₀ T)),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C * rhs128 n Ω T p f u := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀
  set R : ℝ := min (ε / 2) (Real.sqrt t₀ / 2) with hR
  have hR0 : 0 < R := lt_min (by positivity) (by have := Real.sqrt_pos.2 ht₀.1; positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRt : R ^ 2 < t₀ := by
    have h1 : R ≤ Real.sqrt t₀ / 2 := min_le_right _ _
    have h2 : R ^ 2 ≤ (Real.sqrt t₀ / 2) ^ 2 := pow_le_pow_left₀ hR0.le h1 2
    have h3 : (Real.sqrt t₀ / 2) ^ 2 = t₀ / 4 := by
      rw [div_pow, Real.sq_sqrt ht₀.1.le]; ring
    linarith [ht₀.1]
  obtain ⟨C₀, hC₀, hlmp⟩ := lmp_meas (n := n) hn (lam := 1) (Λ := |Λ| + 1) one_pos hR0 hp
    (r' := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨ball x₀ (1 / 2 * R), isOpen_ball, mem_ball_self (by positivity), C₀, hC₀,
    fun b c f u hbc hcc hbd hsub => ?_⟩
  set Q : Set 𝕏 := Ω ×ˢ Ioo 0 T with hQ
  have hQo : IsOpen Q := hΩo.prod isOpen_Ioo
  have hQsub : Q ⊆ Ω ×ˢ Ioc 0 T := prod_mono subset_rfl Ioo_subset_Ioc_self
  have hsubQ := IsParabolicStrongSubsolution.mono hQsub hsub
  have hQcl : Q ⊆ closure Ω ×ˢ Icc 0 T := prod_mono subset_closure Ioo_subset_Icc_self
  have hell : ∀ X ∈ Q, ∀ ξ : 𝔼, 1 * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ k, (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) X i k * ξ i * ξ k := by
    intro X _ ξ
    rw [one_mul, EuclideanSpace.norm_sq_eq]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk])
      (by simp)]
    simp [Real.norm_eq_abs, sq]
  have hbds : ∀ X ∈ Q, (∀ i k, |(fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) X i k| ≤ |Λ| + 1) ∧
      ‖(fun X => -b X) X‖ ≤ |Λ| + 1 ∧ |(fun X => -c X) X| ≤ |Λ| + 1 := by
    intro X hX
    obtain ⟨h1, h2⟩ := hbd X (hQsub hX)
    refine ⟨fun i k => ?_, ?_, ?_⟩
    · have h1' : |(1 : Matrix (Fin n) (Fin n) ℝ) i k| ≤ 1 := by
        simp only [Matrix.one_apply]; split_ifs <;> simp
      exact h1'.trans (by linarith [abs_nonneg Λ])
    · rw [norm_neg]; linarith [le_abs_self Λ]
    · rw [abs_neg]; linarith [le_abs_self Λ]
  have ham : ∀ i k, AEStronglyMeasurable (fun X => (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) X i k)
      (volume.restrict Q) := fun i k => aestronglyMeasurable_const
  have hbm : ∀ i, AEStronglyMeasurable (fun X => (fun X => -b X) X i) (volume.restrict Q) :=
    fun i => ((PiLp.continuous_apply 2 _ i).comp_continuousOn
      ((hbc.mono hQcl).neg)).aestronglyMeasurable hQo.measurableSet
  have hcm : AEStronglyMeasurable (fun X => -c X) (volume.restrict Q) :=
    ((hcc.mono hQcl).neg).aestronglyMeasurable hQo.measurableSet
  have hmain : ∀ᵐ X ∂(volume.restrict (ball x₀ (1 / 2 * R) ×ˢ Ioo t₀ T)),
      ENNReal.ofReal (u X) ≤ ENNReal.ofReal C₀ *
        (eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) +
          eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q)) := by
    refine ae_of_rat_tops measurableSet_ball (r := (1 / 2 * R) ^ 2) (by positivity)
      fun τ hτ => ?_
    have hCyl : closedBall x₀ R ×ˢ Icc ((τ : ℝ) - R ^ 2) ((τ : ℝ) - R ^ 2 + R ^ 2) ⊆ Q := by
      intro X hX
      refine ⟨hεΩ (closedBall_subset_ball hRε hX.1), ?_, ?_⟩
      · linarith [hX.2.1, hτ.1]
      · linarith [hX.2.2, hτ.2]
    have h := hlmp ((τ : ℝ) - R ^ 2) x₀ Q _ _ _ f u hQo hCyl hell hbds ham hbm hcm hsubQ
    rwa [sub_add_cancel] at h
  have hA : (ball x₀ (1 / 2 * R) ∩ Ω) ×ˢ Ioo t₀ T ⊆ ball x₀ (1 / 2 * R) ×ˢ Ioo t₀ T :=
    prod_mono inter_subset_left subset_rfl
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hA hmain] with X hX
  refine hX.trans (mul_le_mul_right (add_le_add ?_ ?_) _)
  · exact eLpNorm_mono_measure _ (Measure.restrict_mono hQsub le_rfl)
  · exact eLpNorm_mono_measure _ (Measure.restrict_mono hQsub le_rfl)

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
