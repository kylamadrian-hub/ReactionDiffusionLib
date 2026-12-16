/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.SmoothLimit
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smoothing the coefficients in `t`

Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105): "We may certainly assume that the `a^{ij}` are
infinitely differentiable and have bounded derivatives." The coefficients `a(t)` of §4 are
mollified in `t`: `a_n = θ_n * a` with a normed bump `θ_n` supported in `(−1/(n+1), 1/(n+1))`.
Then `a_n` is smooth, satisfies the conditions of p. 93 with the same `κ` (an average of
symmetric `κ`-elliptic matrices), and `a_n → a` almost everywhere (Lebesgue differentiation).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Convolution

variable {d : ℕ}

/-- The bumps `θ_n` on `ℝ`. -/
noncomputable def coeffBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; linarith⟩

/-- The mollified coefficients `a_n = θ_n * a`. -/
noncomputable def smoothCoeff (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ((coeffBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (fun s => a s i j)) t

theorem locallyIntegrable_coeff {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (i j : Fin d) : LocallyIntegrable (fun s => a s i j) volume := by
  refine (memLp_top_of_bound (ha.1 i j).aestronglyMeasurable κ⁻¹
    (Eventually.of_forall fun s => ?_)).locallyIntegrable le_top
  rw [Real.norm_eq_abs]; exact ha.abs_entry_le hκ s i j

theorem integrable_bump_mul {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (n : ℕ) (t : ℝ) (i j : Fin d) :
    Integrable fun s => (coeffBump n).normed volume s * a (t - s) i j := by
  have hθ : Integrable ((coeffBump n).normed volume) := (coeffBump n).integrable_normed
  refine Integrable.mono' (hθ.mul_const κ⁻¹) ?_ (Eventually.of_forall fun s => ?_)
  · exact hθ.1.mul (((ha.1 i j).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left volume t)).aestronglyMeasurable)
  · rw [norm_mul, Real.norm_of_nonneg ((coeffBump n).nonneg_normed s), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha.abs_entry_le hκ _ i j) ((coeffBump n).nonneg_normed s)

theorem smoothCoeff_apply (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (t : ℝ) (i j : Fin d) :
    smoothCoeff a n t i j = ∫ s, (coeffBump n).normed volume s * a (t - s) i j := by
  simp [smoothCoeff, convolution, smul_eq_mul]

theorem isSmoothCoeff_smoothCoeff {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (n : ℕ) : IsSmoothCoeff (smoothCoeff a n) := fun i j =>
  ((coeffBump n).hasCompactSupport_normed).contDiff_convolution_left _
    ((coeffBump n).contDiff_normed) (locallyIntegrable_coeff hκ ha i j)

theorem isCh4Coeff_smoothCoeff {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) (n : ℕ) : IsCh4Coeff κ (smoothCoeff a n) := by
  set θ := (coeffBump n).normed volume
  have hθ0 : ∀ s, 0 ≤ θ s := (coeffBump n).nonneg_normed
  have hθ1 : ∫ s, θ s = 1 := (coeffBump n).integral_normed
  have hθi : Integrable θ := (coeffBump n).integrable_normed
  refine ⟨fun i j => ((isSmoothCoeff_smoothCoeff hκ ha n i j).continuous).aemeasurable,
    fun t i j => ?_, fun t ξ => ?_⟩
  · simp only [smoothCoeff_apply, ha.2.1 _ i j]
  · have hQ : ∑ i, ∑ j, smoothCoeff a n t i j * ξ i * ξ j =
        ∫ s, θ s * ∑ i, ∑ j, a (t - s) i j * ξ i * ξ j := by
      have G : ∀ i j, Integrable fun s => θ s * a (t - s) i j * ξ i * ξ j := fun i j =>
        ((integrable_bump_mul hκ ha n t i j).mul_const (ξ i)).mul_const (ξ j)
      have hpt : (fun s => θ s * ∑ i, ∑ j, a (t - s) i j * ξ i * ξ j) =
          fun s => ∑ i, ∑ j, θ s * a (t - s) i j * ξ i * ξ j := by
        funext s; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hpt, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => G i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => G i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smoothCoeff_apply, integral_mul_const, integral_mul_const]
    have hint : Integrable fun s => θ s * ∑ i, ∑ j, a (t - s) i j * ξ i * ξ j := by
      have := integrable_finsetSum (μ := volume) Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ =>
          ((integrable_bump_mul hκ ha n t i j).mul_const (ξ i)).mul_const (ξ j)
      refine this.congr (Eventually.of_forall fun s => ?_)
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hQ]
    constructor
    · calc κ * ∑ i, ξ i ^ 2 = ∫ s, θ s * (κ * ∑ i, ξ i ^ 2) := by
            rw [integral_mul_const, hθ1, one_mul]
        _ ≤ _ := integral_mono (hθi.mul_const _) hint fun s =>
            mul_le_mul_of_nonneg_left (ha.2.2 _ ξ).1 (hθ0 s)
    · calc ∫ s, θ s * ∑ i, ∑ j, a (t - s) i j * ξ i * ξ j
          ≤ ∫ s, θ s * (κ⁻¹ * ∑ i, ξ i ^ 2) := integral_mono hint (hθi.mul_const _) fun s =>
            mul_le_mul_of_nonneg_left (ha.2.2 _ ξ).2 (hθ0 s)
        _ = κ⁻¹ * ∑ i, ξ i ^ 2 := by rw [integral_mul_const, hθ1, one_mul]

theorem ae_tendsto_smoothCoeff {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) :
    ∀ᵐ t, ∀ i j, Tendsto (fun n => smoothCoeff a n t i j) atTop (𝓝 (a t i j)) := by
  have hr : Tendsto (fun n => (coeffBump n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hK : ∀ᶠ n in atTop, (coeffBump n).rOut ≤ 2 * (coeffBump n).rIn :=
    Eventually.of_forall fun n => by
      change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      rw [show (2 : ℝ) * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) by field_simp]
  simp only [ae_all_iff]
  exact fun i j => ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := coeffBump) hr hK (locallyIntegrable_coeff hκ ha i j)

end ReactionDiffusionLib.Krylov

end
