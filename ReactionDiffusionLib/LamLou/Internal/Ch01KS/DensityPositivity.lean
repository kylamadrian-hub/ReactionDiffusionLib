/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongLMP

/-!
# Positivity from a large density (internal)

The Krylov–Safonov lemma of Chen, Ch. 7, Lemma 3.1, for the operator
`L₀ = ∂_t − aⁱʲ D_{ij} − bⁱ D_i` and towards Lam–Lou, Theorem 1.2.5: if `u ≥ 0` is a strong
supersolution `L₀ u ≥ 0` in an open set `Q ⊇ B̄_R(x₀) × [t₁, t₁ + R²]` of finite measure and
`|{u < 1} ∩ Q| ≤ μ R^{n+2}`, then `u ≥ 1/2` almost everywhere on the top part
`B_{r'R}(x₀) × (t₁ + R² − (r'R)², t₁ + R²]`. The constant `μ` depends only on `n`, `λ`, `Λ`,
`R₀`, `r'` (and the auxiliary exponent `j`).

Proof: `w = 1 − u` is a strong subsolution `L₀ w ≤ 0`, so the local maximum principle
`strong_lmp_cyl` bounds `w` by `C₁ R^{−(n+2)/q} ‖w⁺‖_{L^q(Q)}`, and `0 ≤ w⁺ ≤ 1_{u < 1}`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.density_positivity`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Lemma 3.1, p. 164.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Positivity from a large density.** -/
theorem density_positivity (hn : 0 < n) {lam Λ R₀ r' : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀)
    (j : ℕ) (hr0 : 0 < r') (hr1 : r' < 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (R t₁ : ℝ) (x₀ : 𝔼) (Q : Set (𝔼 × ℝ))
      (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼) (u ut : 𝔼 × ℝ → ℝ)
      (ux : Fin n → 𝔼 × ℝ → ℝ) (uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ),
      0 < R → R ≤ R₀ → IsOpen Q → volume Q ≠ ⊤ →
      closedBall x₀ R ×ˢ Icc t₁ (t₁ + R ^ 2) ⊆ Q →
      (∀ X ∈ Q, ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ Q, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q)) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q)) →
      IsW21pSobolev ((n : ℝ) + 1) Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
        (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) →
      (∀ᵐ X ∂(volume.restrict Q),
        0 ≤ ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X) →
      (∀ X ∈ Q, 0 ≤ u X) →
      volume.restrict Q {X | u X < 1} ≤ ENNReal.ofReal (μ * R ^ (n + 2)) →
      ∀ᵐ X ∂(volume.restrict
          (ball x₀ (r' * R) ×ˢ Ioc (t₁ + R ^ 2 - (r' * R) ^ 2) (t₁ + R ^ 2))),
        1 / 2 ≤ u X := by
  obtain ⟨C₁, hC₁, hcyl⟩ := strong_lmp_cyl (Λ := Λ) hn hlam hR₀ j hr0 hr1
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨(2 * C₁) ^ (-q), by positivity, ?_⟩
  intro R t₁ x₀ Q a b u ut ux uxx hR hRR₀ hQ hQfin hCylQ hell hbd ham hbm hW hsup hpos hdens
  have hQm : MeasurableSet Q := hQ.measurableSet
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQfin
  have hur := (isW21pSobolev_re hW).1
  obtain ⟨hu1, hu2, hu3, hu4, hd1, hd2, hd3⟩ := hW
  set w : 𝔼 × ℝ → ℝ := fun X => 1 - u X with hw
  -- the constant has weak derivative `0`
  have hconst : ∀ v : 𝔼 × ℝ, HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩
      (fun _ : 𝔼 × ℝ => (1 : ℂ)) (fun _ => 0) v := fun v =>
    hasWeakLineDerivOn_of_hasLineDerivAt (locallyIntegrableOn_const (1 : ℂ))
      (locallyIntegrableOn_const (0 : ℂ)) fun x _ => hasDerivAt_const _ _
  have hWw : IsW21pSobolev ((n : ℝ) + 1) Q (fun X => (w X : ℂ)) (fun X => ((-ut X : ℝ) : ℂ))
      (fun i X => ((-ux i X : ℝ) : ℂ)) (fun i j X => ((-uxx i j X : ℝ) : ℂ)) := by
    have ew : (fun X => (w X : ℂ)) = (fun _ => (1 : ℂ)) - fun X => (u X : ℂ) := by
      funext X; simp [hw]
    have en : ∀ g : 𝔼 × ℝ → ℝ, (fun X => ((-g X : ℝ) : ℂ)) = -fun X => (g X : ℂ) := by
      intro g; funext X; simp
    refine ⟨?_, fun i => ?_, fun i k => ?_, ?_, fun i => ?_, fun i k => ?_, ?_⟩
    · rw [ew]; exact (memLp_const (1 : ℂ)).sub hu1
    · beta_reduce; rw [en]; exact (hu2 i).neg
    · beta_reduce; rw [en]; exact (hu3 i k).neg
    · rw [en]; exact hu4.neg
    · beta_reduce; rw [ew, en]
      have h := (hconst ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))).sub (hd1 i)
      exact h.congr_ae_deriv (Eventually.of_forall fun X => by simp)
    · beta_reduce; rw [en, en]; exact (hd2 i k).neg
    · rw [ew, en]
      have h := (hconst (((0 : 𝔼), (1 : ℝ)))).sub hd3
      exact h.congr_ae_deriv (Eventually.of_forall fun X => by simp)
  have hsub : LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q a b (fun _ => 0)
      (fun _ => 0) w := by
    refine ⟨fun X => -ut X, fun i X => -ux i X, fun i j X => -uxx i j X, hWw, ?_⟩
    filter_upwards [hsup] with X hX
    simp only [mul_neg, Finset.sum_neg_distrib, zero_mul, sub_zero]
    linarith
  have hΛ0 : 0 ≤ Λ := by
    have hmem : (x₀, t₁) ∈ Q := hCylQ ⟨mem_closedBall_self hR.le, le_rfl, by nlinarith⟩
    exact (abs_nonneg _).trans ((hbd _ hmem).1 ⟨0, hn⟩ ⟨0, hn⟩)
  have hlmp := hcyl R t₁ x₀ Q a b (fun _ => 0) (fun _ => 0) w hR hRR₀ hQ hCylQ hell
    (fun X hX => ⟨(hbd X hX).1, (hbd X hX).2, by simpa using hΛ0⟩) ham hbm
    aestronglyMeasurable_const hsub
  -- the `L^q` norm of `w⁺` is controlled by the measure of `{u < 1}`
  set T := toMeasurable (volume.restrict Q) {X | u X < 1} with hT
  have hnorm : eLpNorm (fun X => max (w X) 0) (ENNReal.ofReal q) (volume.restrict Q) ≤
      ENNReal.ofReal ((2 * C₁) ^ (-q) * R ^ (n + 2)) ^ (1 / q) := by
    have hwm : AEStronglyMeasurable (fun X => max (w X) 0) (volume.restrict Q) :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.sub hur.aestronglyMeasurable)
    calc eLpNorm (fun X => max (w X) 0) (ENNReal.ofReal q) (volume.restrict Q)
        ≤ eLpNorm (T.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal q) (volume.restrict Q) := by
          refine eLpNorm_mono_ae hwm ((ae_restrict_mem hQm).mono fun X hX => ?_)
          by_cases hu : u X < 1
          · rw [indicator_of_mem (subset_toMeasurable _ _ hu)]
            have h0 := hpos X hX
            simp only [hw, norm_one, Real.norm_eq_abs]
            rw [abs_of_nonneg (le_max_right _ _)]
            exact max_le (by linarith) zero_le_one
          · have h1 : max (w X) 0 = 0 := max_eq_right (by simp only [hw]; linarith [not_lt.mp hu])
            rw [h1, norm_zero]; exact norm_nonneg _
      _ = ‖(1 : ℝ)‖ₑ * volume.restrict Q T ^ (1 / (ENNReal.ofReal q).toReal) :=
          eLpNorm_indicator_const (measurableSet_toMeasurable _ _).nullMeasurableSet
            (by simpa using hq0) ENNReal.ofReal_ne_top
      _ ≤ _ := by
          rw [eNorm_one, one_mul, measure_toMeasurable, ENNReal.toReal_ofReal hq0.le]
          exact ENNReal.rpow_le_rpow hdens (by positivity)
  have hval : C₁ * (R ^ (-((n : ℝ) + 2) / q) * ((2 * C₁) ^ (-q) * R ^ (n + 2)) ^ (1 / q)) =
      1 / 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast R (n + 2), ← Real.rpow_mul hR.le]
    have e1 : -q * (1 / q) = -1 := by field_simp
    rw [e1, Real.rpow_neg_one]
    have e2 : R ^ (-((n : ℝ) + 2) / q) * ((2 * C₁)⁻¹ * R ^ (((n + 2 : ℕ) : ℝ) * (1 / q))) =
        (2 * C₁)⁻¹ * (R ^ (-((n : ℝ) + 2) / q) * R ^ (((n + 2 : ℕ) : ℝ) * (1 / q))) := by ring
    rw [e2, ← Real.rpow_add hR]
    have e3 : -((n : ℝ) + 2) / q + ((n + 2 : ℕ) : ℝ) * (1 / q) = 0 := by
      push_cast; field_simp; ring
    rw [e3, Real.rpow_zero]
    field_simp
  filter_upwards [hlmp] with X hX
  have hb : ENNReal.ofReal (w X) ≤ ENNReal.ofReal (1 / 2) := by
    refine hX.trans ?_
    have h0 : eLpNorm (fun _ : 𝔼 × ℝ => (0 : ℝ)) (ENNReal.ofReal ((n : ℝ) + 1))
        (volume.restrict Q) = 0 := eLpNorm_fun_zero
    rw [h0, mul_zero, add_zero, ← hval, ENNReal.ofReal_mul hC₁.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    gcongr
    refine hnorm.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hb
  simp only [hw] at this
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
