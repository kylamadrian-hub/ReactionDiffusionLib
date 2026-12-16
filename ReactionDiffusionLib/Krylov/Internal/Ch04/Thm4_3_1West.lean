/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1Aux

/-!
# The `L_2` estimate of the mollified solution

Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105), estimate (3) "by Theorem 2.2.12
`∫_{ℝ^{d+1}_0} |w_xx|² ≤ N ∫_{ℝ^{d+1}_0} |g|²`", in the form needed for the mollified
solution: for an approximating sequence `φ` of a solution of `u_t + Lu − μu = S`, `μ ≥ 0`,
and a probability density `ρ` in `x`,
`∫_{ℝ^{d+1}_0} Σ_{ij} |limX φ (D_j D_i ρ)|² ≤ N² ‖S‖²_{L_2(ℝ^{d+1}_0)}`
with `N = N(d, κ)` of Theorem 2.2.12 (`lintegral_limX_hess_le`). The proof combines the
estimate (10) of Theorem 2.2.12 for each `φ n` (on `ℝ^{d+1}_0`), Young's inequality and Fatou's
lemma.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

theorem eNorm_hessNorm_sq {X : Type*} (F : Fin d → Fin d → X → ℂ) (z : X) :
    ‖hessNorm F z‖ₑ ^ 2 = ∑ i, ∑ j, ‖F i j z‖ₑ ^ 2 := by
  have h0 : 0 ≤ hessNorm F z := Real.sqrt_nonneg _
  rw [Real.eNorm_of_nonneg h0, ← ENNReal.ofReal_pow h0, hessNorm_sq,
    ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Estimate of the mollified Hessian of the solution.** -/
theorem lintegral_limX_hess_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ μ : ℝ, 0 ≤ μ →
      ∀ (S : ℝ × (Fin d → ℝ) → ℂ) (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ), IsAppSeq a μ S φ →
      ∀ ρ : (Fin d → ℝ) → ℝ, IsTestX ρ → (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 →
      ∫⁻ z in halfSpace d (0 : ℝ), ∑ i, ∑ j, ‖limX φ (pdX j (pdX i ρ)) z‖ₑ ^ 2 ≤
        ((N : ℝ≥0∞) * eLpNorm S 2 (volume.restrict (halfSpace d (0 : ℝ)))) ^ 2 := by
  obtain ⟨N, hN⟩ := krylov_thm_2_2_12_estimate d hκ
  refine ⟨N, fun a ha μ hμ S φ hφ ρ hρ hρ0 hρ1 => ?_⟩
  set H := halfSpace d (0 : ℝ)
  set ν := volume.restrict H
  have hHm : MeasurableSet (halfLine (0 : WithBot ℝ)) := (isOpen_halfLine _).measurableSet
  set g : ℕ → ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun n z =>
    ∑ i, ∑ j, ‖xconv (pdX j (pdX i ρ)) (φ n) z‖ₑ ^ 2
  have hgm : ∀ n, Measurable (g n) := fun n =>
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((continuous_xconv ((hρ.pdX i).pdX j) (hφ.test n)).measurable.eNorm).pow_const 2
  have hlim : ∀ z, Tendsto (fun n => g n z) atTop
      (𝓝 (∑ i, ∑ j, ‖limX φ (pdX j (pdX i ρ)) z‖ₑ ^ 2)) := by
    intro z
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ENNReal.Tendsto.pow ((continuous_eNorm.tendsto _).comp
      ((hφ.tendstoUniformly ((hρ.pdX i).pdX j)).tendsto_at z))
  -- the estimate for each `n`
  have hb : ∀ n, ∫⁻ z, g n z ∂ν ≤ ((N : ℝ≥0∞) * eLpNorm (heatA a μ (φ n)) 2 ν) ^ 2 := by
    intro n
    have hφn := hφ.test n
    have hY : ∀ i j, ∫⁻ z in H, ‖xconv (pdX j (pdX i ρ)) (φ n) z‖ₑ ^ 2 ≤
        ∫⁻ z in H, ‖dXXcF (φ n) j i z‖ₑ ^ 2 := by
      intro i j
      rw [← xconv_dXXc hρ hφn i j, show H = halfLine (0 : WithBot ℝ) ×ˢ univ from
        halfSpace_eq_prod d _]
      exact lintegral_xconv_sq_le hρ hρ0 hρ1 (hφn.hess j i).continuous hHm
    have hW := hφn.isW12pSobolev H
    have hest := hN a ha μ hμ (0 : ℝ) _ _ _ _ hW
    have h2 : eLpNorm (hessNorm (dXXcF (φ n))) 2 ν ≤ (N : ℝ≥0∞) * eLpNorm (heatA a μ (φ n)) 2 ν :=
      (le_add_self.trans le_self_add).trans (hest.trans_eq rfl)
    calc ∫⁻ z, g n z ∂ν = ∑ i, ∑ j, ∫⁻ z in H, ‖xconv (pdX j (pdX i ρ)) (φ n) z‖ₑ ^ 2 := by
          rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ =>
            ((continuous_xconv ((hρ.pdX i).pdX j) hφn).measurable.eNorm).pow_const 2]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact lintegral_finsetSum _ fun j _ =>
            ((continuous_xconv ((hρ.pdX i).pdX j) hφn).measurable.eNorm).pow_const 2
      _ ≤ ∑ i, ∑ j, ∫⁻ z in H, ‖dXXcF (φ n) j i z‖ₑ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hY i j
      _ = ∫⁻ z in H, ‖hessNorm (dXXcF (φ n)) z‖ₑ ^ 2 := by
          simp_rw [eNorm_hessNorm_sq]
          rw [Finset.sum_comm, lintegral_finsetSum _ fun j _ => Finset.measurable_sum _
            fun i _ => ((hφn.hess j i).continuous.measurable.eNorm).pow_const 2]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum _ fun i _ =>
            ((hφn.hess j i).continuous.measurable.eNorm).pow_const 2]
      _ = eLpNorm (hessNorm (dXXcF (φ n))) 2 ν ^ 2 := by
          rw [eLpNorm_two_sq (aestronglyMeasurable_hessNorm fun i j =>
            (hφn.hess i j).continuous.aestronglyMeasurable)]
      _ ≤ _ := by gcongr
  -- passage to the limit
  set e : ℕ → ℝ≥0∞ := fun n => eLpNorm (heatA a μ (φ n) - S) 2 volume
  have he : Tendsto e atTop (𝓝 0) := hφ.src
  have hHn : ∀ n, eLpNorm (heatA a μ (φ n)) 2 ν ≤ eLpNorm S 2 ν + e n := by
    intro n
    have : heatA a μ (φ n) = S + (heatA a μ (φ n) - S) := by abel
    rw [this]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl ?_)
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hT : Tendsto (fun n => ((N : ℝ≥0∞) * (eLpNorm S 2 ν + e n)) ^ 2) atTop
      (𝓝 (((N : ℝ≥0∞) * eLpNorm S 2 ν) ^ 2)) := by
    have h1 : Tendsto (fun n => eLpNorm S 2 ν + e n) atTop (𝓝 (eLpNorm S 2 ν)) := by
      simpa using (tendsto_const_nhds (x := eLpNorm S 2 ν)).add he
    exact ENNReal.Tendsto.pow (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top))
  calc ∫⁻ z in H, ∑ i, ∑ j, ‖limX φ (pdX j (pdX i ρ)) z‖ₑ ^ 2
      = ∫⁻ z, liminf (fun n => g n z) atTop ∂ν :=
        lintegral_congr fun z => ((hlim z).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ z, g n z ∂ν) atTop := lintegral_liminf_le hgm
    _ ≤ liminf (fun n => ((N : ℝ≥0∞) * (eLpNorm S 2 ν + e n)) ^ 2) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => (hb n).trans (by gcongr; exact hHn n))
    _ = _ := hT.liminf_eq

end ReactionDiffusionLib.Krylov

end
