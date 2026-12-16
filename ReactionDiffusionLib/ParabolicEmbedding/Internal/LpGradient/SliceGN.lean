/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.LandauL1
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
public import TauCeti.Analysis.FunctionalSpaces.SobolevInequality

/-!
# `L¹` Gagliardo–Nirenberg inequalities on `ℝⁿ` (internal)

For `v ∈ C²(ℝⁿ)` with compact support, `n ≥ 1`, write `A = ∫ |v|` and `B = ∫ ‖D²v‖`. Then

* `eLpNorm_fderiv_one_le`: `‖Dv‖₁ ≤ 3n (A B)^{1/2}` (the Landau inequality, `LandauL1.lean`);
* `exists_eLpNorm_fderiv_le_gn`: `‖Dv‖_q ≤ K A^{1/(n+2)} B^{(n+1)/(n+2)}` for
  `q = (n+2)/(n+1)` (Chen, Ch. 2, (2.24) with `p = r = 1`);
* `exists_eLpNorm_le_gn`: `‖v‖_q̃ ≤ K A^{2/(n+2)} B^{n/(n+2)}` for `q̃ = (n+2)/n`
  (Chen, Ch. 2, (2.25) with `p = r = 1`).

The second bound interpolates (`TauCeti.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`) between the
first and the Gagliardo–Nirenberg–Sobolev inequality `‖Dv‖_{n/(n−1)} ≤ c B`
(`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one`, `n ≥ 2`), resp. `‖Dv‖_∞ ≤ B` (`n = 1`,
`TauCeti.HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv`). The third interpolates between
`L¹` and `‖v‖_{n/(n−2)} ≤ c B` (GNS twice, `n ≥ 3`), `‖v‖_∞ ≤ B` (`n = 2`), resp.
`‖v‖_∞ ≤ ‖Dv‖₁` (`n = 1`).

These are the slice inequalities of the endpoint `p = 1` of the parabolic Sobolev embedding.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.1, Lemma 2.2, pp. 24–29, and the proof of
  Theorem 2.3, p. 30.
* L. Nirenberg, *On elliptic partial differential equations*, Ann. Sc. Norm. Sup. Pisa 13 (1959).
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter Module
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The operator norm of a linear functional on `ℝⁿ` is at most the sum of its values on the
standard basis. -/
theorem opNorm_le_sum_single (L : 𝔼 →L[ℝ] ℂ) :
    ‖L‖ ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun h => ?_
  have hh : h = ∑ i, h i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc ‖L h‖ = ‖∑ i, h i • L (EuclideanSpace.single i 1)‖ := by
        conv_lhs => rw [hh]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖h i • L (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖h‖ * ‖L (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        gcongr
        exact PiLp.norm_apply_le h i
    _ = (∑ i, ‖L (EuclideanSpace.single i 1)‖) * ‖h‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem norm_fderiv_fderiv_apply_le {v : 𝔼 → ℂ} (hv : ContDiff ℝ 2 v) (e x : 𝔼) (he : ‖e‖ ≤ 1) :
    ‖fderiv ℝ (fun y => fderiv ℝ v y e) x e‖ ≤ ‖fderiv ℝ (fderiv ℝ v) x‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have heq : fderiv ℝ (fun y => fderiv ℝ v y e) x e = fderiv ℝ (fderiv ℝ v) x e e := by
    rw [fderiv_clm_apply hd (differentiableAt_const e)]
    simp
  rw [heq]
  calc ‖fderiv ℝ (fderiv ℝ v) x e e‖ ≤ ‖fderiv ℝ (fderiv ℝ v) x e‖ * ‖e‖ :=
        (fderiv ℝ (fderiv ℝ v) x e).le_opNorm e
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) x‖ * ‖e‖ * ‖e‖ := by
        gcongr; exact (fderiv ℝ (fderiv ℝ v) x).le_opNorm e
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) x‖ * 1 * 1 := by gcongr
    _ = _ := by ring

theorem lintegral_enorm_ne_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] {f : E → F} (hf : Continuous f)
    (hc : HasCompactSupport f) : ∫⁻ x, ‖f x‖ₑ ∂μ ≠ ⊤ :=
  (hf.integrable_of_hasCompactSupport hc).hasFiniteIntegral.ne

/-- **The gradient in `L¹`.** `‖Dv‖₁ ≤ 3n (∫|v|)^{1/2} (∫‖D²v‖)^{1/2}`. -/
theorem lintegral_enorm_fderiv_le_gn {v : 𝔼 → ℂ} (hv : ContDiff ℝ 2 v)
    (hc : HasCompactSupport v) :
    ∫⁻ x, ‖fderiv ℝ v x‖ₑ ≤ 3 * n * ((∫⁻ x, ‖v x‖ₑ) *
      ∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ) ^ (1 / 2 : ℝ) := by
  set A := ∫⁻ x, ‖v x‖ₑ
  set B := ∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ
  have hA : A ≠ ⊤ := lintegral_enorm_ne_top hv.continuous hc
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ v)) :=
    (hv.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
  have hBi : ∀ i, ∫⁻ x, ‖fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1)‖ₑ ≤ B := fun i => lintegral_mono fun x => by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_fderiv_fderiv_apply_le hv _ x (by simp))
  have hB : B ≠ ⊤ := lintegral_enorm_ne_top h2.continuous ((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  calc ∫⁻ x, ‖fderiv ℝ v x‖ₑ
      ≤ ∫⁻ x, ∑ i, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ := lintegral_mono fun x => by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (opNorm_le_sum_single _)).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
        simp only [ofReal_norm, le_refl]
    _ = ∑ i, ∫⁻ x, ‖fderiv ℝ v x (EuclideanSpace.single i 1)‖ₑ :=
        lintegral_finsetSum _ fun i _ =>
          ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable.eNorm
    _ ≤ ∑ _i : Fin n, 3 * (A * B) ^ (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
        refine (lintegral_enorm_fderiv_le_sqrt hv _ hA (ne_top_of_le_ne_top hB (hBi i))).trans ?_
        gcongr
        exact hBi i
    _ = 3 * n * (A * B) ^ (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The gradient in the critical Lebesgue space.** For `n ≥ 1` there are `c` and an exponent
`p₁` with `1/p₁ = 1 − 1/n` such that `‖Dv‖_{p₁} ≤ c ∫ ‖D²v‖` for `v ∈ C²` with compact support:
the Gagliardo–Nirenberg–Sobolev inequality for `n ≥ 2` and the sup bound for `n = 1`. -/
theorem exists_eLpNorm_fderiv_le_critical (hn : 0 < n) :
    ∃ (c : ℝ≥0) (p₁ : ℝ≥0∞), p₁⁻¹ = ENNReal.ofReal (1 - 1 / n) ∧
      ∀ v : 𝔼 → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
        eLpNorm (fderiv ℝ v) p₁ volume ≤ c * ∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    refine ⟨1, ⊤, by simp, fun v hv hc => ?_⟩
    have h1v : ContDiff ℝ (finrank ℝ (EuclideanSpace ℝ (Fin 1))) (fderiv ℝ v) := by
      rw [finrank_euclideanSpace_fin]
      exact hv.fderiv_right (m := 1) (by norm_num)
    have hpt : ∀ x, ‖fderiv ℝ v x‖ₑ ≤ ∫⁻ y, ‖fderiv ℝ (fderiv ℝ v) y‖ₑ := fun x => by
      refine (HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv h1v
        (hc.fderiv (𝕜 := ℝ)) x).trans_eq ?_
      refine lintegral_congr fun y => ?_
      rw [finrank_euclideanSpace_fin, ← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
    rw [ENNReal.coe_one, one_mul, eLpNorm_exponent_top]
    · exact essSup_le_of_ae_le _ (ae_of_all _ hpt)
    · exact (hv.continuous_fderiv (by norm_num)).aestronglyMeasurable
  · have hn1 : (1 : ℝ≥0) < n := by exact_mod_cast h2
    set q : ℝ≥0 := NNReal.conjExponent n
    have hq : NNReal.HolderConjugate (n : ℝ≥0) q := NNReal.HolderConjugate.conjExponent hn1
    have hqr := Real.holderConjugate_iff.1 hq.coe
    have hq0 : q ≠ 0 := hq.symm.ne_zero
    refine ⟨eLpNormLESNormFDerivOneConst (volume : Measure 𝔼) q, q, ?_, fun v hv hc => ?_⟩
    · rw [← ENNReal.coe_inv hq0, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv]
      congr 1
      have h2 := hqr.2
      push_cast at h2
      rw [one_div]
      linarith
    · have hu : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (m := 1) (by norm_num)
      have := eLpNorm_le_eLpNorm_fderiv_one (μ := volume) hu (hc.fderiv (𝕜 := ℝ))
        (p := q) (by rw [finrank_euclideanSpace_fin]; exact hq)
      refine this.trans_eq ?_
      rw [eLpNorm_one_eq_lintegral_eNorm
        ((hu.continuous_fderiv one_ne_zero).aestronglyMeasurable)]

/-- **Chen (2.24) at `p = r = 1` on a time slice.** For `n ≥ 1` and `q = (n+2)/(n+1)`,
`‖Dv‖_q ≤ K (∫ |v|)^{1/(n+2)} (∫ ‖D²v‖)^{(n+1)/(n+2)}` for `v ∈ C²(ℝⁿ)` with compact support. -/
theorem exists_eLpNorm_fderiv_le_gn (hn : 0 < n) :
    ∃ K : ℝ≥0, ∀ v : 𝔼 → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
      eLpNorm (fderiv ℝ v) (ENNReal.ofReal ((n + 2) / (n + 1))) volume ≤
        K * ((∫⁻ x, ‖v x‖ₑ) ^ (1 / (n + 2) : ℝ) *
          (∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ) ^ ((n + 1) / (n + 2) : ℝ)) := by
  obtain ⟨c, p₁, hp₁, hc⟩ := exists_eLpNorm_fderiv_le_critical (n := n) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set θ : ℝ := n / (n + 2)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : 1 - θ = 2 / (n + 2) := by simp only [θ]; field_simp; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn0]; exact hn1
  refine ⟨((3 * n : ℝ≥0) ^ (1 - θ)) * c ^ θ, fun v hv hcs => ?_⟩
  set A := ∫⁻ x, ‖v x‖ₑ
  set B := ∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ
  have hint := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := volume) (f := fderiv ℝ v)
    (p₀ := 1) (p₁ := p₁) (p := ENNReal.ofReal ((n + 2) / (n + 1))) (θ := θ)
    ⟨hθ0, by simp only [θ]; rw [div_le_one (by positivity)]; linarith⟩ (by
      rw [hp₁, inv_one, mul_one, ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_add (by rw [hθ1]; positivity)
          (mul_nonneg hθ0 hinv)]
      congr 1
      rw [hθ1]
      simp only [θ]
      field_simp
      ring)
  have h1 : eLpNorm (fderiv ℝ v) 1 volume ≤ 3 * n * (A * B) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((hv.continuous_fderiv (by norm_num)).aestronglyMeasurable)]
    exact lintegral_enorm_fderiv_le_gn hv hcs
  refine hint.trans ?_
  calc eLpNorm (fderiv ℝ v) 1 volume ^ (1 - θ) * eLpNorm (fderiv ℝ v) p₁ volume ^ θ
      ≤ (3 * n * (A * B) ^ (1 / 2 : ℝ)) ^ (1 - θ) * (c * B) ^ θ := by
        gcongr
        · rw [hθ1]; positivity
        · exact hc v hv hcs
    _ = _ := by
        have h1θ : (0 : ℝ) ≤ 1 - θ := by rw [hθ1]; positivity
        have h12 : (1 / 2 : ℝ) * (1 - θ) = 1 / (n + 2) := by rw [hθ1]; field_simp
        have e1 : (3 * n * (A * B) ^ (1 / 2 : ℝ)) ^ (1 - θ) =
            (3 * n : ℝ≥0∞) ^ (1 - θ) * (A ^ (1 / (n + 2) : ℝ) * B ^ (1 / (n + 2) : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ← ENNReal.rpow_mul, h12,
            ENNReal.mul_rpow_of_nonneg A B (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2))]
        have hexp : B ^ ((n + 1) / (n + 2) : ℝ) = B ^ (1 / (n + 2) : ℝ) * B ^ θ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hθ0]
          congr 1
          simp only [θ]
          field_simp
          ring
        rw [e1, ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.coe_mul,
          ENNReal.coe_rpow_of_nonneg _ h1θ, ENNReal.coe_rpow_of_nonneg _ hθ0, hexp]
        push_cast
        ring

/-- **The second-order critical bound.** For `n ≥ 2` there are `c` and `p₂` with
`1/p₂ = 1 − 2/n` such that `‖v‖_{p₂} ≤ c ∫ ‖D²v‖` for `v ∈ C²` with compact support: the sup
bound for `n = 2`, the Gagliardo–Nirenberg–Sobolev inequality twice for `n ≥ 3`. -/
theorem exists_eLpNorm_le_critical_two (hn : 2 ≤ n) :
    ∃ (c : ℝ≥0) (p₂ : ℝ≥0∞), p₂⁻¹ = ENNReal.ofReal (1 - 2 / n) ∧
      ∀ v : 𝔼 → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
        eLpNorm v p₂ volume ≤ c * ∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ := by
  rcases Nat.lt_or_ge n 3 with h1 | h3
  · obtain rfl : n = 2 := by omega
    refine ⟨1, ⊤, by norm_num, fun v hv hc => ?_⟩
    have h2v : ContDiff ℝ (finrank ℝ (EuclideanSpace ℝ (Fin 2))) v := by
      rw [finrank_euclideanSpace_fin]; exact hv
    have hpt : ∀ x, ‖v x‖ₑ ≤ ∫⁻ y, ‖fderiv ℝ (fderiv ℝ v) y‖ₑ := fun x => by
      refine (HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv h2v hc x).trans_eq ?_
      refine lintegral_congr fun y => ?_
      have h11 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := v) (x := y) (n := 1)
      rw [norm_iteratedFDeriv_one] at h11
      rw [finrank_euclideanSpace_fin, ← ofReal_norm, ← ofReal_norm]
      exact congrArg ENNReal.ofReal h11.symm
    rw [ENNReal.coe_one, one_mul, eLpNorm_exponent_top]
    · exact essSup_le_of_ae_le _ (ae_of_all _ hpt)
    · exact hv.continuous.aestronglyMeasurable
  · have hn1 : (1 : ℝ≥0) < n := by exact_mod_cast (by omega : 1 < n)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
    set q : ℝ≥0 := NNReal.conjExponent n
    have hq : NNReal.HolderConjugate (n : ℝ≥0) q := NNReal.HolderConjugate.conjExponent hn1
    have hqr := Real.holderConjugate_iff.1 hq.coe
    push_cast at hqr
    have hqinv : (q : ℝ)⁻¹ = 1 - 1 / n := by rw [one_div]; linarith [hqr.2]
    have hq1 : (1 : ℝ≥0) ≤ q := by
      have := hq.symm.lt
      exact this.le
    set p' : ℝ≥0 := ((n : ℝ) / (n - 2)).toNNReal
    have hp' : (p' : ℝ)⁻¹ = (q : ℝ)⁻¹ - (finrank ℝ 𝔼 : ℝ)⁻¹ := by
      rw [Real.coe_toNNReal _ (div_nonneg hn0.le (by linarith)), hqinv,
        finrank_euclideanSpace_fin]
      field_simp
      ring
    refine ⟨SNormLESNormFDerivOfEqConst ℂ (volume : Measure 𝔼) q *
      eLpNormLESNormFDerivOneConst (volume : Measure 𝔼) q, p', ?_, fun v hv hc => ?_⟩
    · rw [← ENNReal.coe_inv (by
        rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact div_pos hn0 (by linarith)),
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv,
        Real.coe_toNNReal _ (div_nonneg hn0.le (by linarith))]
      congr 1
      field_simp
    · have hu : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (m := 1) (by norm_num)
      have hG1 := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := volume) (F := ℂ)
        (hv.of_le (by norm_num)) hc hq1 (by rw [finrank_euclideanSpace_fin]; omega) hp'
      have hG2 := eLpNorm_le_eLpNorm_fderiv_one (μ := volume) hu (hc.fderiv (𝕜 := ℝ))
        (p := q) (by rw [finrank_euclideanSpace_fin]; exact hq)
      rw [eLpNorm_one_eq_lintegral_eNorm
        ((hu.continuous_fderiv one_ne_zero).aestronglyMeasurable)] at hG2
      refine hG1.trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      gcongr

/-- **Chen (2.25) at `p = r = 1` on a time slice.** For `n ≥ 1` and `q̃ = (n+2)/n`,
`‖v‖_q̃ ≤ K (∫ |v|)^{2/(n+2)} (∫ ‖D²v‖)^{n/(n+2)}` for `v ∈ C²(ℝⁿ)` with compact support. -/
theorem exists_eLpNorm_le_gn (hn : 0 < n) :
    ∃ K : ℝ≥0, ∀ v : 𝔼 → ℂ, ContDiff ℝ 2 v → HasCompactSupport v →
      eLpNorm v (ENNReal.ofReal ((n + 2) / n)) volume ≤
        K * ((∫⁻ x, ‖v x‖ₑ) ^ (2 / (n + 2) : ℝ) *
          (∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ) ^ (n / (n + 2) : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- `n = 1`: `‖v‖_∞ ≤ ‖Dv‖₁ ≤ 3 (A B)^{1/2}`, interpolation with `θ = 2/3`
    obtain rfl : n = 1 := by omega
    refine ⟨(3 : ℝ≥0) ^ (2 / 3 : ℝ), fun v hv hcs => ?_⟩
    set A := ∫⁻ x, ‖v x‖ₑ
    set B := ∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ
    have h1v : ContDiff ℝ (finrank ℝ (EuclideanSpace ℝ (Fin 1))) v := by
      rw [finrank_euclideanSpace_fin]; exact hv.of_le (by norm_num)
    have hsup : eLpNorm v ⊤ volume ≤ 3 * (A * B) ^ (1 / 2 : ℝ) := by
      have hpt : ∀ x, ‖v x‖ₑ ≤ 3 * (A * B) ^ (1 / 2 : ℝ) := fun x => by
        refine (HasCompactSupport.eNorm_le_lintegral_iteratedFDeriv h1v hcs x).trans ?_
        have := lintegral_enorm_fderiv_le_gn hv hcs
        simp only [Nat.cast_one, mul_one] at this
        refine le_trans (le_of_eq ?_) this
        refine lintegral_congr fun y => ?_
        rw [finrank_euclideanSpace_fin, ← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
      rw [eLpNorm_exponent_top]
      · exact essSup_le_of_ae_le _ (ae_of_all _ hpt)
      · exact hv.continuous.aestronglyMeasurable
    have hint := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := volume) (f := v)
      (p₀ := 1) (p₁ := ⊤) (p := ENNReal.ofReal ((((1 : ℕ) : ℝ) + 2) / ((1 : ℕ) : ℝ)))
      (θ := 2 / 3) ⟨by norm_num, by norm_num⟩ (by
        rw [inv_one, mul_one, ENNReal.inv_top, mul_zero, add_zero,
          ← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num)
    refine hint.trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm hv.continuous.aestronglyMeasurable]
    calc A ^ (1 - 2 / 3 : ℝ) * eLpNorm v ⊤ volume ^ (2 / 3 : ℝ)
        ≤ A ^ (1 - 2 / 3 : ℝ) * (3 * (A * B) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
        have hA : A ^ (2 / (((1 : ℕ) : ℝ) + 2) : ℝ) =
            A ^ (1 - 2 / 3 : ℝ) * A ^ (1 / 2 * (2 / 3) : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
        rw [hA]
        norm_num
        ring
  · -- `n ≥ 2`: interpolation between `L¹` and `L^{p₂}`, `θ = n/(n+2)`
    obtain ⟨c, p₂, hp₂, hc⟩ := exists_eLpNorm_le_critical_two (n := n) h2
    set θ : ℝ := n / (n + 2)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : 1 - θ = 2 / (n + 2) := by simp only [θ]; field_simp; ring
    have h2n : 0 ≤ 1 - 2 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn0]; exact_mod_cast h2
    refine ⟨c ^ θ, fun v hv hcs => ?_⟩
    have hint := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := volume) (f := v)
      (p₀ := 1) (p₁ := p₂) (p := ENNReal.ofReal ((n + 2) / n)) (θ := θ)
      ⟨hθ0, by simp only [θ]; rw [div_le_one (by positivity)]; linarith⟩ (by
        rw [hp₂, inv_one, mul_one, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_add (by rw [hθ1]; positivity)
            (mul_nonneg hθ0 h2n)]
        congr 1
        rw [hθ1]
        simp only [θ]
        field_simp
        ring)
    refine hint.trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm hv.continuous.aestronglyMeasurable, hθ1]
    calc (∫⁻ x, ‖v x‖ₑ) ^ (2 / (n + 2) : ℝ) * eLpNorm v p₂ volume ^ θ
        ≤ (∫⁻ x, ‖v x‖ₑ) ^ (2 / (n + 2) : ℝ) *
            ((c : ℝ≥0∞) * ∫⁻ x, ‖fderiv ℝ (fderiv ℝ v) x‖ₑ) ^ θ := by
          gcongr; exact hc v hv hcs
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.coe_rpow_of_nonneg _ hθ0]
          ring

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
