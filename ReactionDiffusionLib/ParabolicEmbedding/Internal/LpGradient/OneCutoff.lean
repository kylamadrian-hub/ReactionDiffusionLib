/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.OneSmoothBound
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.CutoffBound

/-!
# The endpoint `p = 1` for smooth functions with integrable derivatives (internal)

For `n ≥ 1`, `q = (n+2)/(n+1)` and `q̃ = (n+2)/n`, and `w ∈ C³(ℝⁿ⁺¹)` with `w, D_j w ∈ L¹`:

* `eLpNorm_dirD_le_one_of_memLp`: `‖D_i w‖_q ≤ C (∫ |w_t| + ∫ Σ_{i,j} |D_i D_j w|)`;
* `eLpNorm_le_one_of_memLp`: `‖w‖_q̃ ≤ C (∫ |w_t| + ∫ Σ_{i,j} |D_i D_j w|)`.

For compactly supported `w` these follow from `OneSmoothBound.lean` and the weighted
arithmetic–geometric mean inequality (`eLpNorm_le_of_lintegral_rpow_le`). The compact support is
removed with the cut-off `χ(z/R)` and Fatou's lemma, as in `CutoffBound.lean`; the product rule
for mixed second derivatives is `dirD_dirD_smul_mixed`.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.3, pp. 29–31.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Linearization -/

/-- If `∫ |f|^q ≤ K S^{q−1} H` with `q > 1`, then `‖f‖_q ≤ K^{1/q} (S + H)`. -/
theorem eLpNorm_le_of_lintegral_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {q : ℝ} (hq : 1 < q) {K : ℝ≥0}
    {S H : ℝ≥0∞} (h : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≤ K * (S ^ (q - 1) * H)) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ (K : ℝ≥0∞) ^ (1 / q) * (S + H) := by
  have hq0 : 0 < q := by linarith
  have hw1 : (0 : ℝ) ≤ (q - 1) / q := div_nonneg (by linarith) hq0.le
  have hw2 : (0 : ℝ) ≤ 1 / q := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ ((K : ℝ≥0∞) * (S ^ (q - 1) * H)) ^ (1 / q) := by gcongr
    _ = (K : ℝ≥0∞) ^ (1 / q) *
          (S ^ ((((q - 1) / q).toNNReal : ℝ≥0) : ℝ) * H ^ (((1 / q).toNNReal : ℝ≥0) : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hw2, ENNReal.mul_rpow_of_nonneg _ _ hw2,
          ← ENNReal.rpow_mul, Real.coe_toNNReal _ hw1, Real.coe_toNNReal _ hw2]
        congr 3
        field_simp
    _ ≤ (K : ℝ≥0∞) ^ (1 / q) * (((q - 1) / q).toNNReal * S + (1 / q).toNNReal * H) := by
        gcongr
        refine ENNReal.geom_mean_le_arith_mean2_weighted _ _ _ _ ?_
        rw [← Real.toNNReal_add hw1 hw2, show (q - 1) / q + 1 / q = 1 by field_simp; ring,
          Real.toNNReal_one]
    _ ≤ (K : ℝ≥0∞) ^ (1 / q) * (S + H) := by
        have h1 : (((q - 1) / q).toNNReal : ℝ≥0∞) ≤ 1 := by
          rw [ENNReal.coe_le_one_iff, Real.toNNReal_le_one, div_le_one hq0]; linarith
        have h2 : (((1 / q).toNNReal) : ℝ≥0∞) ≤ 1 := by
          rw [ENNReal.coe_le_one_iff, Real.toNNReal_le_one, div_le_one hq0]; linarith
        gcongr
        · exact mul_le_of_le_one_left zero_le h1
        · exact mul_le_of_le_one_left zero_le h2

/-- **The gradient at `p = 1`, compactly supported case.** -/
theorem exists_eLpNorm_dirD_le_one (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ u : 𝕏 → ℂ, ContDiff ℝ 2 u → HasCompactSupport u → ∀ i : Fin n,
      eLpNorm (dirD (eX i) u) (ENNReal.ofReal ((n + 2) / (n + 1))) volume ≤
        C * ((∫⁻ z, ‖dirD eT u z‖ₑ) + ∫⁻ z, hessX u z) := by
  obtain ⟨K, hK⟩ := exists_lintegral_dirD_rpow_le (n := n) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 : ℝ) < (n + 2) / (n + 1) := by rw [one_lt_div (by positivity)]; linarith
  refine ⟨K ^ (1 / ((n + 2) / (n + 1) : ℝ)), fun u hu hc i => ?_⟩
  rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  refine eLpNorm_le_of_lintegral_rpow_le
    (contDiff_dirD (m := 1) hu _).continuous.aestronglyMeasurable hq ?_
  have he : ((n : ℝ) + 2) / (n + 1) - 1 = 1 / (n + 1) := by field_simp; ring
  rw [he]
  exact hK u hu hc i

/-- **The function at `p = 1`, compactly supported case.** -/
theorem exists_eLpNorm_le_one (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ u : 𝕏 → ℂ, ContDiff ℝ 2 u → HasCompactSupport u →
      eLpNorm u (ENNReal.ofReal ((n + 2) / n)) volume ≤
        C * ((∫⁻ z, ‖dirD eT u z‖ₑ) + ∫⁻ z, hessX u z) := by
  obtain ⟨K, hK⟩ := exists_lintegral_rpow_le (n := n) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 : ℝ) < (n + 2) / n := by rw [one_lt_div hn0]; linarith
  refine ⟨K ^ (1 / ((n + 2) / n : ℝ)), fun u hu hc => ?_⟩
  rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  refine eLpNorm_le_of_lintegral_rpow_le hu.continuous.aestronglyMeasurable hq ?_
  have he : ((n : ℝ) + 2) / n - 1 = 2 / n := by field_simp; ring
  rw [he]
  exact hK u hu hc

/-! ### The product rule for mixed derivatives and the cut-off -/

/-- Mixed second derivatives of a product. -/
theorem dirD_dirD_smul_mixed {χ : 𝕏 → ℝ} {w : 𝕏 → ℂ} (hχ : ContDiff ℝ 2 χ)
    (hw : ContDiff ℝ 2 w) (a b z : 𝕏) :
    dirD a (dirD b (fun z => χ z • w z)) z = χ z • dirD a (dirD b w) z +
      rD a χ z • dirD b w z + rD b χ z • dirD a w z + rD a (rD b χ) z • w z := by
  have dχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have dw : Differentiable ℝ w := hw.differentiable (by norm_num)
  have d1 : Differentiable ℝ (dirD b w) :=
    (contDiff_dirD (m := 1) hw b).differentiable one_ne_zero
  have d2 : Differentiable ℝ (rD b χ) := (contDiff_rD (m := 1) hχ b).differentiable one_ne_zero
  have h1 : dirD b (fun z => χ z • w z) = fun z => χ z • dirD b w z + rD b χ z • w z :=
    funext fun z => dirD_smul (dχ z) (dw z) b
  rw [h1, dirD_add (f := fun z => χ z • dirD b w z) (g := fun z => rD b χ z • w z)
      ((dχ z).smul (d1 z)) ((d2 z).smul (dw z)), dirD_smul (dχ z) (d1 z),
    dirD_smul (d2 z) (dw z)]
  abel

/-- Bounds for all second derivatives of the rescaled cut-off. -/
theorem exists_cutR_bounds_mixed :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ a b : 𝕏, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ z,
      |rD a (cutR (n := n) R) z| ≤ B / R ∧ |rD a (rD b (cutR (n := n) R)) z| ≤ B / R := by
  set χ : 𝕏 → ℝ := ⇑(cutBump (n := n))
  have hχ : ContDiff ℝ 2 χ := (cutBump (n := n)).contDiff
  have hc : HasCompactSupport χ := (cutBump (n := n)).hasCompactSupport
  obtain ⟨B₁, hB₁⟩ := (hχ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hχ' : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (m := 1) (by norm_num)
  obtain ⟨B₂, hB₂⟩ := (hχ'.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  refine ⟨max B₁ B₂, le_max_of_le_left hB₁0, fun R hR a b ha hb z => ?_⟩
  have hR0 : 0 < R := by linarith
  have dχ : Differentiable ℝ χ := ((cutBump (n := n)).contDiff (n := 1)).differentiable
    (by norm_num)
  have dχ' : Differentiable ℝ (rD b χ) :=
    (contDiff_rD (m := 1) ((cutBump (n := n)).contDiff (n := 2)) b).differentiable one_ne_zero
  have h1 : ∀ c : 𝕏, rD c (cutR (n := n) R) = fun z => R⁻¹ * rD c χ (R⁻¹ • z) := fun c =>
    funext fun z => rD_comp_smul dχ R⁻¹ c z
  have hfirst : ∀ c : 𝕏, ‖c‖ ≤ 1 → ∀ y, |rD c χ y| ≤ max B₁ B₂ := fun c hc' y => by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ χ y c‖ ≤ ‖fderiv ℝ χ y‖ * ‖c‖ := (fderiv ℝ χ y).le_opNorm c
      _ ≤ B₁ * 1 := mul_le_mul (hB₁ y) hc' (norm_nonneg _) hB₁0
      _ ≤ max B₁ B₂ := by rw [mul_one]; exact le_max_left _ _
  have hsecond : ∀ y, |rD a (rD b χ) y| ≤ max B₁ B₂ := fun y => by
    have hd : DifferentiableAt ℝ (fderiv ℝ χ) y := hχ'.differentiable one_ne_zero y
    have heq : rD a (rD b χ) y = fderiv ℝ (fderiv ℝ χ) y a b := by
      change fderiv ℝ (fun z => fderiv ℝ χ z b) y a = _
      rw [fderiv_clm_apply hd (differentiableAt_const b)]
      simp
    rw [heq, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ χ) y a b‖ ≤ ‖fderiv ℝ (fderiv ℝ χ) y a‖ * ‖b‖ :=
          (fderiv ℝ (fderiv ℝ χ) y a).le_opNorm b
      _ ≤ ‖fderiv ℝ (fderiv ℝ χ) y‖ * ‖a‖ * ‖b‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ χ) y).le_opNorm a
      _ ≤ B₂ * 1 * 1 := by gcongr; exact hB₂ y
      _ ≤ max B₁ B₂ := by rw [mul_one, mul_one]; exact le_max_right _ _
  have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  constructor
  · rw [h1, abs_mul, abs_of_pos (inv_pos.2 hR0), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hfirst a ha _) (inv_nonneg.2 hR0.le)
  · rw [h1, rD_const_mul (f := fun z => rD b χ (R⁻¹ • z))
      (dχ'.comp (by fun_prop : Differentiable ℝ fun z : 𝕏 => R⁻¹ • z)), rD_comp_smul dχ',
      abs_mul, abs_mul, abs_of_pos (inv_pos.2 hR0), div_eq_inv_mul]
    calc R⁻¹ * (R⁻¹ * |rD a (rD b χ) (R⁻¹ • z)|) ≤ R⁻¹ * (1 * max B₁ B₂) := by
          gcongr
          exact hsecond _
      _ = R⁻¹ * max B₁ B₂ := by ring

/-- The error density of the cut-off at `p = 1`. -/
def errG1 (w : 𝕏 → ℂ) (z : 𝕏) : ℝ≥0∞ :=
  ‖w z‖ₑ + ∑ i, ∑ j, (‖dirD (eX j) w z‖ₑ + ‖dirD (eX i) w z‖ₑ + ‖w z‖ₑ)

theorem enorm_smul_le_of_abs_le {r β : ℝ} (h : |r| ≤ β) (x : ℂ) :
    ‖r • x‖ₑ ≤ ENNReal.ofReal β * ‖x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ((abs_nonneg r).trans h), norm_smul,
    Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- **The data of a cut-off product.** -/
theorem time_hess_smul_le {χ : 𝕏 → ℝ} (hχ : ContDiff ℝ 2 χ) {w : 𝕏 → ℂ} (hw : ContDiff ℝ 2 w)
    {β : ℝ} (hχ1 : ∀ z, |χ z| ≤ 1)
    (hd : ∀ a b : 𝕏, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ z, |rD a χ z| ≤ β ∧ |rD a (rD b χ) z| ≤ β)
    (z : 𝕏) :
    ‖dirD eT (fun z => χ z • w z) z‖ₑ + hessX (fun z => χ z • w z) z ≤
      ‖dirD eT w z‖ₑ + hessX w z + ENNReal.ofReal β * errG1 w z := by
  have dχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have dw : Differentiable ℝ w := hw.differentiable (by norm_num)
  have h1 : ∀ x : ℂ, ‖χ z • x‖ₑ ≤ ‖x‖ₑ := fun x => by
    have := enorm_smul_le_of_abs_le (hχ1 z) x
    rwa [ENNReal.ofReal_one, one_mul] at this
  have hT : ‖dirD eT (fun z => χ z • w z) z‖ₑ ≤ ‖dirD eT w z‖ₑ +
      ENNReal.ofReal β * ‖w z‖ₑ := by
    rw [dirD_smul (dχ z) (dw z)]
    exact (eNorm_add_le _ _).trans (add_le_add (h1 _)
      (enorm_smul_le_of_abs_le (hd eT eT norm_eT_le norm_eT_le z).1 _))
  have hH : ∀ i j : Fin n, ‖dirD (eX i) (dirD (eX j) (fun z => χ z • w z)) z‖ₑ ≤
      ‖dirD (eX i) (dirD (eX j) w) z‖ₑ + ENNReal.ofReal β *
        (‖dirD (eX j) w z‖ₑ + ‖dirD (eX i) w z‖ₑ + ‖w z‖ₑ) := fun i j => by
    obtain ⟨hi1, hij⟩ := hd (eX i) (eX j) (norm_eX_le i) (norm_eX_le j) z
    obtain ⟨hj1, -⟩ := hd (eX j) (eX j) (norm_eX_le j) (norm_eX_le j) z
    rw [dirD_dirD_smul_mixed hχ hw]
    have e1 := h1 (dirD (eX i) (dirD (eX j) w) z)
    have e2 := enorm_smul_le_of_abs_le hi1 (dirD (eX j) w z)
    have e3 := enorm_smul_le_of_abs_le hj1 (dirD (eX i) w z)
    have e4 := enorm_smul_le_of_abs_le hij (w z)
    set t1 := χ z • dirD (eX i) (dirD (eX j) w) z
    set t2 := rD (eX i) χ z • dirD (eX j) w z
    set t3 := rD (eX j) χ z • dirD (eX i) w z
    set t4 := rD (eX i) (rD (eX j) χ) z • w z
    calc ‖t1 + t2 + t3 + t4‖ₑ ≤ ‖t1‖ₑ + ‖t2‖ₑ + ‖t3‖ₑ + ‖t4‖ₑ := by
          refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact eNorm_add_le _ _
      _ ≤ ‖dirD (eX i) (dirD (eX j) w) z‖ₑ + ENNReal.ofReal β * ‖dirD (eX j) w z‖ₑ +
          ENNReal.ofReal β * ‖dirD (eX i) w z‖ₑ + ENNReal.ofReal β * ‖w z‖ₑ := by gcongr
      _ = _ := by ring
  calc ‖dirD eT (fun z => χ z • w z) z‖ₑ + hessX (fun z => χ z • w z) z
      ≤ (‖dirD eT w z‖ₑ + ENNReal.ofReal β * ‖w z‖ₑ) + ∑ i, ∑ j,
          (‖dirD (eX i) (dirD (eX j) w) z‖ₑ + ENNReal.ofReal β *
            (‖dirD (eX j) w z‖ₑ + ‖dirD (eX i) w z‖ₑ + ‖w z‖ₑ)) :=
        add_le_add hT (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hH i j)
    _ = _ := by
        simp only [hessX, errG1, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
        ring

theorem measurable_errG1 {w : 𝕏 → ℂ} (hw : ContDiff ℝ 1 w) : Measurable (errG1 w) := by
  have hD : ∀ j, Measurable fun z => ‖dirD (eX j) w z‖ₑ := fun j =>
    (contDiff_dirD (m := 0) hw _).continuous.measurable.eNorm
  have h0 : Measurable fun z => ‖w z‖ₑ := hw.continuous.measurable.eNorm
  unfold errG1
  exact h0.add (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hD j).add (hD i)).add h0)

theorem lintegral_errG1_ne_top {w : 𝕏 → ℂ} (hw : ContDiff ℝ 1 w) (hw1 : MemLp w 1 volume)
    (hDw : ∀ j, MemLp (dirD (eX j) w) 1 volume) : ∫⁻ z, errG1 w z ≠ ⊤ := by
  have hD : ∀ j, Measurable fun z => ‖dirD (eX j) w z‖ₑ := fun j =>
    (contDiff_dirD (m := 0) hw _).continuous.measurable.eNorm
  have h0 : Measurable fun z => ‖w z‖ₑ := hw.continuous.measurable.eNorm
  have f0 : ∫⁻ z, ‖w z‖ₑ ≠ ⊤ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hw1.aestronglyMeasurable]; exact hw1.eLpNorm_ne_top
  have fD : ∀ j, ∫⁻ z, ‖dirD (eX j) w z‖ₑ ≠ ⊤ := fun j => by
    rw [← eLpNorm_one_eq_lintegral_eNorm (hDw j).aestronglyMeasurable]
    exact (hDw j).eLpNorm_ne_top
  unfold errG1
  rw [lintegral_add_left h0, lintegral_finsetSum]
  · refine ENNReal.add_ne_top.2 ⟨f0, ENNReal.sum_ne_top.2 fun i _ => ?_⟩
    rw [lintegral_finsetSum]
    · refine ENNReal.sum_ne_top.2 fun j _ => ?_
      rw [lintegral_add_left (f := fun a => ‖dirD (eX j) w a‖ₑ + ‖dirD (eX i) w a‖ₑ)
        ((hD j).add (hD i)), lintegral_add_left (hD j)]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨fD j, fD i⟩, f0⟩
    · exact fun j _ => ((hD j).add (hD i)).add h0
  · exact fun i _ => Finset.measurable_sum _ fun j _ => ((hD j).add (hD i)).add h0

/-- `∫ |∂_t (χ_R w)| + ∫ hessX (χ_R w) ≤ ∫ |∂_t w| + ∫ hessX w + (B/R) ∫ errG1 w`. -/
theorem lintegral_time_hess_cutR_le {w : 𝕏 → ℂ} (hw : ContDiff ℝ 2 w) {B R : ℝ}
    (hd : ∀ a b : 𝕏, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ z,
      |rD a (cutR (n := n) R) z| ≤ B / R ∧ |rD a (rD b (cutR (n := n) R)) z| ≤ B / R) :
    (∫⁻ z, ‖dirD eT (fun z => cutR R z • w z) z‖ₑ) + ∫⁻ z, hessX (fun z => cutR R z • w z) z ≤
      ((∫⁻ z, ‖dirD eT w z‖ₑ) + ∫⁻ z, hessX w z) +
        ENNReal.ofReal (B / R) * ∫⁻ z, errG1 w z := by
  have hv : ContDiff ℝ 2 fun z => cutR (n := n) R z • w z := (contDiff_cutR R).smul hw
  have hTv : Measurable fun z => ‖dirD eT (fun z => cutR (n := n) R z • w z) z‖ₑ :=
    (contDiff_dirD (m := 1) hv _).continuous.measurable.eNorm
  have hTw : Measurable fun z => ‖dirD eT w z‖ₑ :=
    (contDiff_dirD (m := 1) hw _).continuous.measurable.eNorm
  calc (∫⁻ z, ‖dirD eT (fun z => cutR R z • w z) z‖ₑ) +
        ∫⁻ z, hessX (fun z => cutR R z • w z) z
      = ∫⁻ z, (‖dirD eT (fun z => cutR R z • w z) z‖ₑ +
          hessX (fun z => cutR R z • w z) z) := (lintegral_add_left hTv _).symm
    _ ≤ ∫⁻ z, ((‖dirD eT w z‖ₑ + hessX w z) + ENNReal.ofReal (B / R) * errG1 w z) :=
        lintegral_mono fun z => time_hess_smul_le (contDiff_cutR R) hw (abs_cutR_le R) hd z
    _ = (∫⁻ z, (‖dirD eT w z‖ₑ + hessX w z)) + ENNReal.ofReal (B / R) * ∫⁻ z, errG1 w z := by
        rw [lintegral_add_left (f := fun z => ‖dirD eT w z‖ₑ + hessX w z)
            (hTw.add (measurable_hessX hw)),
          lintegral_const_mul _ (measurable_errG1 (hw.of_le (by norm_num)))]
    _ = _ := by rw [lintegral_add_left hTw]

/-- **The gradient at `p = 1` without compact support.** -/
theorem eLpNorm_dirD_le_one_of_memLp (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ w : 𝕏 → ℂ, ContDiff ℝ 3 w → MemLp w 1 volume →
      (∀ j, MemLp (dirD (eX j) w) 1 volume) → ∀ i : Fin n,
      eLpNorm (dirD (eX i) w) (ENNReal.ofReal ((n + 2) / (n + 1))) volume ≤
        C * ((∫⁻ z, ‖dirD eT w z‖ₑ) + ∫⁻ z, hessX w z) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_dirD_le_one (n := n) hn
  obtain ⟨B, hB0, hB⟩ := exists_cutR_bounds_mixed (n := n)
  refine ⟨C, fun w hw hw1 hDw i => ?_⟩
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  set v : ℕ → 𝕏 → ℂ := fun m z => cutR ((m : ℝ) + 1) z • w z
  have hvc : ∀ m, ContDiff ℝ 2 (v m) := fun m => (contDiff_cutR _).smul hw2
  have hDv : ∀ m, dirD (eX i) (v m) = fun z => cutR ((m : ℝ) + 1) z • dirD (eX i) w z +
      rD (eX i) (cutR ((m : ℝ) + 1)) z • w z := fun m => funext fun z =>
    dirD_smul ((contDiff_cutR (m := 1) _).differentiable one_ne_zero z)
      (hw.differentiable (by norm_num) z) _
  refine eLpNorm_le_of_cutoff (f := fun m => dirD (eX i) (v m))
    (fun m => (contDiff_dirD (m := 1) (hvc m) _).continuous.aestronglyMeasurable)
    (contDiff_dirD (m := 2) hw _).continuous.aestronglyMeasurable (fun z => ?_)
    ENNReal.coe_ne_top (lintegral_errG1_ne_top (hw.of_le (by norm_num)) hw1 hDw) (B := B)
    (fun m => ?_)
  · simp only [hDv]
    have h1 := tendsto_cutR (n := n) z
    have h2 : Tendsto (fun m : ℕ => rD (eX i) (cutR ((m : ℝ) + 1)) z) atTop (𝓝 0) := by
      have hb : Tendsto (fun m : ℕ => B / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
      refine squeeze_zero_norm (fun m => ?_) hb
      rw [Real.norm_eq_abs]
      exact (hB _ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) _ _ (norm_eX_le i)
        (norm_eX_le i) z).1
    have := (h1.smul_const (dirD (eX i) w z)).add (h2.smul_const (w z))
    simpa using this
  · have hR : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    refine (hC (v m) (hvc m) (((cutBump (n := n)).hasCompactSupport.comp_smul
      (inv_ne_zero (by linarith))).smul_right) i).trans ?_
    exact mul_le_mul_right (lintegral_time_hess_cutR_le hw2 (hB _ hR)) _

/-- **The function at `p = 1` without compact support.** -/
theorem eLpNorm_le_one_of_memLp (hn : 0 < n) :
    ∃ C : ℝ≥0, ∀ w : 𝕏 → ℂ, ContDiff ℝ 2 w → MemLp w 1 volume →
      (∀ j, MemLp (dirD (eX j) w) 1 volume) →
      eLpNorm w (ENNReal.ofReal ((n + 2) / n)) volume ≤
        C * ((∫⁻ z, ‖dirD eT w z‖ₑ) + ∫⁻ z, hessX w z) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_one (n := n) hn
  obtain ⟨B, hB0, hB⟩ := exists_cutR_bounds_mixed (n := n)
  refine ⟨C, fun w hw hw1 hDw => ?_⟩
  set v : ℕ → 𝕏 → ℂ := fun m z => cutR ((m : ℝ) + 1) z • w z
  refine eLpNorm_le_of_cutoff (f := v)
    (fun m => ((contDiff_cutR (m := 0) _).continuous.smul hw.continuous).aestronglyMeasurable)
    hw.continuous.aestronglyMeasurable (fun z => ?_)
    ENNReal.coe_ne_top (lintegral_errG1_ne_top (hw.of_le (by norm_num)) hw1 hDw) (B := B)
    (fun m => ?_)
  · simp only [v]
    simpa using (tendsto_cutR (n := n) z).smul_const (w z)
  · have hR : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    refine (hC (v m) ((contDiff_cutR _).smul hw) (((cutBump (n := n)).hasCompactSupport.comp_smul
      (inv_ne_zero (by linarith))).smul_right)).trans ?_
    exact mul_le_mul_right (lintegral_time_hess_cutR_le hw (hB _ hR)) _

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
