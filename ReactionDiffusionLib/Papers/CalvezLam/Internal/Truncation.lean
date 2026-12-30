/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ConstrainedValue
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.DuBoisReymond
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Truncation of the velocity of an absolutely continuous curve

An absolutely continuous curve `γ` of finite action is approximated by Lipschitz curves
`ηₙ(s) = γ(0) + ∫₀ˢ γ̇ 1_{|γ̇| ≤ n}`: `ηₙ → γ` uniformly on `[0, t]`, and by (L4) the action of
`ηₙ` is at most that of `γ` up to `o(1)` (`exists_lipschitzWith_approx`). Hence the infimum in
(1.4) may be taken over Lipschitz curves. This is part of the standard method for the
existence of minimising curves for (1.4); Section 2 of Calvez–Lam (arXiv:1809.05317v1, p. 7)
works with "any minimizing curve `γ` in (1.4)".
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology
open scoped NNReal

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {T t : ℝ}

/-- **Lipschitz approximation with almost the same action.** -/
theorem exists_lipschitzWith_approx
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL4 : SatisfiesL4 L)
    (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) {γ : ℝ → 𝔼}
    (hγ : AbsolutelyContinuousOnInterval γ 0 t)
    (hint : IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s)) volume 0 t) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (η : ℝ → 𝔼), LipschitzWith (n : ℝ≥0) η ∧ η 0 = γ 0 ∧ ‖η t - γ t‖ ≤ ε ∧
      (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) ≤
        (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + ε := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hsI : ∀ s ∈ Ioc 0 t, I s ∈ Ioo (-J) J := fun s hs ↦ hIJ s ⟨hs.1, hs.2.trans_lt ht.2⟩
  set μ : Measure ℝ := volume.restrict (Ioc 0 t) with hμ
  set v : ℝ → 𝔼 := deriv γ with hv
  have hvm : Measurable v := measurable_deriv γ
  have hvi : Integrable v μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  obtain ⟨Kγ, hKγ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (by simpa [uIcc_of_le ht.1] using hγ.continuousOn)
  obtain ⟨α, hα, β, hβ, hαβ⟩ := hL4 J hJ (|Kγ| + 1 + 1) (by positivity)
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_continuous hL J (|Kγ| + 1) 0
  set c : ℝ := β * Real.exp (β * 1) with hc
  have hcpos : 0 ≤ c := by positivity
  set ℓ : ℝ → ℝ := fun s ↦ L (I s) (γ s) (v s) with hℓ
  have hℓi : Integrable ℓ μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hint
  -- truncated velocities and curves
  set E : ℕ → Set ℝ := fun n ↦ {s | ‖v s‖ ≤ n} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_le hvm.norm measurable_const
  set vn : ℕ → ℝ → 𝔼 := fun n ↦ (E n).indicator v with hvn
  have hvnm : ∀ n, Measurable (vn n) := fun n ↦ hvm.indicator (hEm n)
  have hvnb : ∀ n s, ‖vn n s‖ ≤ n := fun n s ↦ by
    by_cases hs : s ∈ E n
    · rw [hvn]
      simp only [indicator_of_mem hs]
      exact hs
    · rw [hvn]
      simp only [indicator_of_notMem hs, norm_zero]
      exact Nat.cast_nonneg n
  set ηn : ℕ → ℝ → 𝔼 := fun n s ↦ γ 0 + ∫ r in (0 : ℝ)..s, vn n r with hηn
  have hηlip : ∀ n : ℕ, LipschitzWith ((n : ℕ) : ℝ≥0) (ηn n) := fun n ↦
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [hηn, dist_add_left]
      have h1 := (lipschitzWith_integral (hvnm n).aestronglyMeasurable (hvnb n)).dist_le_mul a b
      rwa [Real.coe_toNNReal _ (Nat.cast_nonneg n)] at h1
  -- the error `eₙ = ∫ |v − vₙ| → 0`
  set e : ℕ → ℝ := fun n ↦ ∫ s, ‖v s - vn n s‖ ∂μ with he
  have hdiffb : ∀ n s, ‖v s - vn n s‖ ≤ ‖v s‖ := fun n s ↦ by
    by_cases hs : s ∈ E n
    · simp [hvn, indicator_of_mem hs]
    · simp [hvn, indicator_of_notMem hs]
  have hev : ∀ s, ∀ᶠ n : ℕ in atTop, s ∈ E n := fun s ↦ by
    filter_upwards [eventually_ge_atTop ⌈‖v s‖⌉₊] with n hn
    have h1 : (⌈‖v s‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    change ‖v s‖ ≤ (n : ℝ)
    exact (Nat.le_ceil _).trans h1
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_dominated_convergence (μ := μ) (fun s ↦ ‖v s‖)
      (F := fun n s ↦ ‖v s - vn n s‖) (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ (hvm.sub (hvnm n)).norm.aestronglyMeasurable) hvi.norm
      (fun n ↦ Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hdiffb n s)
      (Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' (by
        filter_upwards [hev s] with n hn
        simp [hvn, indicator_of_mem hn]))
    simpa using h1
  have he_nonneg : ∀ n, 0 ≤ e n := fun n ↦ integral_nonneg fun s ↦ norm_nonneg _
  have hclose : ∀ n, ∀ s ∈ Icc 0 t, ‖ηn n s - γ s‖ ≤ e n := fun n s hs ↦ by
    have hmem : s ∈ uIcc 0 t := by rw [uIcc_of_le ht.1]; exact hs
    have hvs : IntervalIntegrable v volume 0 s :=
      hγ.intervalIntegrable_deriv_of_finiteDimensional.mono_set
        (uIcc_subset_uIcc left_mem_uIcc hmem)
    have hvns : IntervalIntegrable (vn n) volume 0 s :=
      intervalIntegrable_of_norm_le (hvnm n) (hvnb n)
    have h1 : γ s - γ 0 = ∫ r in (0 : ℝ)..s, v r :=
      ((hγ.mono (uIcc_subset_uIcc left_mem_uIcc hmem)).integral_deriv_eq_sub_of_finiteDimensional
        ).symm
    have h2 : ηn n s - γ s = -∫ r in (0 : ℝ)..s, (v r - vn n r) := by
      rw [intervalIntegral.integral_sub hvs hvns, ← h1]
      simp only [hηn]
      abel
    rw [h2, norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    rw [intervalIntegral.integral_of_le hs.1]
    exact setIntegral_mono_set (hvi.sub ((hvi.indicator (hEm n)))).norm
      (Eventually.of_forall fun r ↦ norm_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
  have hηK : ∀ n, e n ≤ 1 → ∀ s ∈ Icc 0 t, ‖ηn n s‖ ≤ |Kγ| + 1 := fun n hn s hs ↦ by
    have h1 := hclose n s hs
    have h2 := (hKγ s hs).trans (le_abs_self Kγ)
    have h3 : ‖ηn n s‖ ≤ ‖γ s‖ + ‖ηn n s - γ s‖ := by
      simpa using norm_add_le (γ s) (ηn n s - γ s)
    linarith
  -- comparison functions
  have hconst : ∀ k : ℝ, Integrable (fun _ : ℝ ↦ k) μ := fun k ↦
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  set Gn : ℕ → ℝ → ℝ := fun n s ↦
    (E n).indicator ℓ s + (E n)ᶜ.indicator (fun _ ↦ |C₁|) s with hGn
  have hGin : ∀ n s, s ∈ E n → Gn n s = ℓ s := fun n s hs ↦ by
    simp [hGn, indicator_of_mem hs, indicator_of_notMem (notMem_compl_iff.mpr hs)]
  have hGout : ∀ n s, s ∉ E n → Gn n s = |C₁| := fun n s hs ↦ by
    simp [hGn, indicator_of_notMem hs, indicator_of_mem (mem_compl hs)]
  have hGni : ∀ n, Integrable (Gn n) μ := fun n ↦
    (hℓi.indicator (hEm n)).add ((hconst |C₁|).indicator (hEm n).compl)
  have hG : Tendsto (fun n ↦ ∫ s, Gn n s ∂μ) atTop (𝓝 (∫ s, ℓ s ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun s ↦ ‖ℓ s‖ + |C₁|)
      (fun n ↦ (hGni n).aestronglyMeasurable) (hℓi.norm.add (hconst |C₁|))
      (fun n ↦ Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ E n
        · rw [hGin n s hs]
          linarith [abs_nonneg C₁]
        · rw [hGout n s hs, Real.norm_eq_abs, abs_abs]
          linarith [norm_nonneg (ℓ s)])
      (Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' (by
        filter_upwards [hev s] with n hn
        exact (hGin n s hn).symm))
  set Bℓ : ℝ := ∫ s, ‖ℓ s + α / β‖ ∂μ with hBℓ
  have hBi : Integrable (fun s ↦ ‖ℓ s + α / β‖) μ := (hℓi.add (hconst (α / β))).norm
  have hmain : ∀ n, e n ≤ 1 → (∫ s in (0 : ℝ)..t, L (I s) (ηn n s) (deriv (ηn n) s)) ≤
      (∫ s, Gn n s ∂μ) + e n * c * Bℓ := fun n hn ↦ by
    have hderiv : ∀ᵐ s ∂μ, deriv (ηn n) s = vn n s := by
      filter_upwards [ae_restrict_of_ae
        (ae_hasDerivAt_integral_of_norm_le (hvnm n).aestronglyMeasurable (hvnb n))] with s hs
      exact (hs.const_add (γ 0)).deriv
    have hAint : Integrable (fun s ↦ L (I s) (ηn n s) (deriv (ηn n) s)) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (intervalIntegrable_action_of_lipschitzWith hL hI ht (hηlip n))
    rw [intervalIntegral.integral_of_le ht.1, hBℓ, ← integral_const_mul,
      ← integral_add (hGni n) (hBi.const_mul _)]
    refine integral_mono_ae hAint ((hGni n).add (hBi.const_mul _)) ?_
    filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioc] with s hs hmem
    have hsm : s ∈ Icc 0 t := ⟨hmem.1.le, hmem.2⟩
    have hnn : 0 ≤ e n * c * ‖ℓ s + α / β‖ :=
      mul_nonneg (mul_nonneg (he_nonneg n) hcpos) (norm_nonneg _)
    change L (I s) (ηn n s) (deriv (ηn n) s) ≤ Gn n s + e n * c * ‖ℓ s + α / β‖
    rw [hs]
    by_cases hsE : s ∈ E n
    · have h1 : vn n s = v s := indicator_of_mem hsE v
      have hcl := hclose n s hsm
      have h2 := sub_le_norm_mul (L := L) (i := I s) (α := α) (β := β) (K := |Kγ| + 1 + 1)
        (H₀ := 1) (x := γ s) (h := ηn n s - γ s) (v := v s) (hLx _ _)
        (fun y hy ↦ hαβ (I s) (hsI s hmem) y hy (v s)) hβ (fun θ hθ ↦ by
          rw [mem_ball_zero_iff]
          have h3 : ‖θ • (ηn n s - γ s)‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (hcl.trans hn)
          linarith [norm_add_le (γ s) (θ • (ηn n s - γ s)), (hKγ s hsm).trans (le_abs_self Kγ)])
        (hcl.trans hn)
      rw [add_sub_cancel] at h2
      have h4 : ‖ηn n s - γ s‖ * (c * (ℓ s + α / β)) ≤ e n * (c * ‖ℓ s + α / β‖) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hcpos)
          (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hcl (by positivity))
      rw [h1, hGin n s hsE]
      simp only [hc] at h4
      linarith
    · have h1 : vn n s = 0 := indicator_of_notMem hsE v
      have h2 := hC₁ (I s) (hsI s hmem) (ηn n s) 0 (hηK n hn s hsm) (by simp)
      rw [Real.norm_eq_abs] at h2
      rw [h1, hGout n s hsE]
      linarith [le_abs_self (L (I s) (ηn n s) 0), le_abs_self C₁]
  -- choice of `n`
  have h1 : ∀ᶠ n in atTop, e n < min ε 1 := (tendsto_order.1 he0).2 _ (lt_min hε one_pos)
  have h2 : ∀ᶠ n in atTop, ∫ s, Gn n s ∂μ < (∫ s, ℓ s ∂μ) + ε / 2 :=
    (tendsto_order.1 hG).2 _ (by linarith)
  have h3 : ∀ᶠ n in atTop, e n * c * Bℓ < ε / 2 := by
    have h4 : Tendsto (fun n ↦ e n * c * Bℓ) atTop (𝓝 0) := by
      simpa using (he0.mul_const c).mul_const Bℓ
    exact (tendsto_order.1 h4).2 _ (half_pos hε)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((h1.and h2).and h3).exists
  refine ⟨n, ηn n, hηlip n, by simp [hηn], ?_, ?_⟩
  · exact (hclose n t ⟨ht.1, le_rfl⟩).trans (hn1.le.trans (min_le_left _ _))
  · have h5 := hmain n (hn1.le.trans (min_le_right _ _))
    have h6 : (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) = ∫ s, ℓ s ∂μ :=
      intervalIntegral.integral_of_le ht.1
    linarith

end CalvezLam.Internal
