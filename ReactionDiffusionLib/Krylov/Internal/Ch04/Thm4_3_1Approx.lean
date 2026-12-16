/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.SmoothBootstrap
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_2_12Solv
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_1_6

/-!
# Approximation by `C_0^∞` functions in `W^{1,2}_2(ℝ^{d+1})`

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105).

* `exists_isTestC_tendsto`: `C_0^∞(ℝ^{d+1})` is dense in `W^{1,2}_2(ℝ^{d+1})` (for `u`, `u_t`,
  `u_xx`), from Theorem 2.1.6 and the estimate of Theorem 2.2.12 for `L = Δ`.
* `exists_isAppSeq`: for `λ > 0` and `S ∈ L_2`, the solution of `u_t + Lu − λu = S`
  (Theorem 2.2.12) has an approximating sequence (`IsAppSeq`).
* `heatA_exp_mul`: `(∂_t + L − μ)(e^{ct} F) = e^{ct} (∂_t + L − (μ − c)) F`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

theorem tendsto_of_le_mul_zero {f g : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ n, f n ≤ C * g n) : Tendsto f atTop (𝓝 0) := by
  have h0 := ENNReal.Tendsto.const_mul hg (Or.inr hC)
  rw [mul_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) h

/-- **Density of `C_0^∞` in `W^{1,2}_2(ℝ^{d+1})`.** -/
theorem exists_isTestC_tendsto {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev 2 univ u ut ux uxx) :
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, IsTestC (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - u) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (dd dirT (φ n) - ut) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (hessNorm fun i j => dXXcF (φ n) i j - uxx i j) 2 volume) atTop
        (𝓝 0) := by
  obtain ⟨N, hN⟩ := krylov_thm_2_2_12_estimate d (κ := 1 / 2) (by norm_num)
  set F : ℝ × (Fin d → ℝ) → ℂ := fun z => ut z + ∑ i, uxx i i z - (1 : ℂ) * u z
  have hF : MemLp F 2 volume := by
    have h1 : MemLp u 2 volume := by simpa using hu.1
    have h2 : MemLp ut 2 volume := by simpa using hu.2.1
    have h3 : ∀ i j, MemLp (uxx i j) 2 volume := fun i j => by simpa using hu.2.2.2.1 i j
    exact (h2.add (memLp_finsetSum _ fun i _ => h3 i i)).sub (h1.const_mul _)
  have hex : ∀ n : ℕ, ∃ φ, IsTestC φ ∧
      eLpNorm (heatOpC 1 φ - F) 2 volume < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n => exists_isTestC_heatOpC_near one_pos hF (by positivity)
  choose φ hφ hφF using hex
  have hεt : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hεF : Tendsto (fun n => eLpNorm (heatOpC 1 (φ n) - F) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεt (fun _ => zero_le)
      fun n => (hφF n).le
  have hest : ∀ n, eLpNorm (dd dirT (φ n) - ut) 2 volume +
      eLpNorm (hessNorm fun i j => dXXcF (φ n) i j - uxx i j) 2 volume +
      ENNReal.ofReal 1 * eLpNorm (φ n - u) 2 volume ≤
      (N : ℝ≥0∞) * eLpNorm (heatOpC 1 (φ n) - F) 2 volume := by
    intro n
    have hw := ((hφ n).isW12pSobolev univ).sub hu
    rw [← halfSpace_bot d] at hw
    have := hN _ isCh4Coeff_one 1 zero_le_one ⊥ _ _ _ _ hw
    rw [halfSpace_bot, Measure.restrict_univ] at this
    refine this.trans (le_of_eq ?_)
    congr 2
    funext z
    simp only [Pi.sub_apply, modelOp_one, heatOpC, F, Complex.ofReal_one, one_mul]
    simp only [dTcF, Finset.sum_sub_distrib]
    ring
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · exact tendsto_of_le_mul_zero ENNReal.coe_ne_top hεF fun n =>
      (le_trans (by simp) (le_add_self)).trans (hest n)
  · exact tendsto_of_le_mul_zero ENNReal.coe_ne_top hεF fun n =>
      (le_self_add.trans le_self_add).trans (hest n)
  · exact tendsto_of_le_mul_zero ENNReal.coe_ne_top hεF fun n =>
      ((le_add_self).trans le_self_add).trans (hest n)

/-- **Approximating sequences for the solutions of Theorem 2.2.12.** -/
theorem exists_isAppSeq {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {μ : ℝ} (hμ : 0 < μ) {S : ℝ × (Fin d → ℝ) → ℂ}
    (hS : MemLp S 2 volume) : ∃ φ, IsAppSeq a μ S φ := by
  have hS' : MemLp S 2 (volume.restrict (halfSpace d ⊥)) := by
    rwa [halfSpace_bot, Measure.restrict_univ]
  obtain ⟨W, Wt, Wx, Wxx, hW, hWeq⟩ := ((krylov_thm_2_2_12_k0 d hκ).1 a ha μ hμ ⊥ S hS').1
  rw [halfSpace_bot] at hW
  rw [halfSpace_bot, Measure.restrict_univ] at hWeq
  obtain ⟨φ, hφ, h0, ht, hxx⟩ := exists_isTestC_tendsto hW
  have hW0 : AEStronglyMeasurable W volume := by simpa using hW.1.aestronglyMeasurable
  have hWt : AEStronglyMeasurable Wt volume := by simpa using hW.2.1.aestronglyMeasurable
  have hWxx : ∀ i j, AEStronglyMeasurable (Wxx i j) volume := fun i j => by
    simpa using (hW.2.2.2.1 i j).aestronglyMeasurable
  have hm0 : ∀ n, AEStronglyMeasurable (φ n - W) volume := fun n =>
    ((hφ n).continuous.aestronglyMeasurable).sub hW0
  have hmt : ∀ n, AEStronglyMeasurable (dd dirT (φ n) - Wt) volume := fun n =>
    (((hφ n).ddir dirT).continuous.aestronglyMeasurable).sub hWt
  refine ⟨φ, ⟨hφ, fun ε hε => ?_, ?_⟩⟩
  · have hev : ∀ᶠ n in atTop, eLpNorm (φ n - W) 2 volume < ε / 4 ∧
        eLpNorm (dd dirT (φ n) - Wt) 2 volume < ε / 4 := by
      have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
      exact (h0.eventually (gt_mem_nhds hε4)).and (ht.eventually (gt_mem_nhds hε4))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun m hm n hn => ?_⟩
    have e1 : φ n - φ m = (φ n - W) - (φ m - W) := by abel
    have e2 : dd dirT (φ n) - dd dirT (φ m) = (dd dirT (φ n) - Wt) - (dd dirT (φ m) - Wt) := by
      abel
    rw [e1, e2]
    calc eLpNorm ((φ n - W) - (φ m - W)) 2 volume +
          eLpNorm ((dd dirT (φ n) - Wt) - (dd dirT (φ m) - Wt)) 2 volume
        ≤ (eLpNorm (φ n - W) 2 volume + eLpNorm (φ m - W) 2 volume) +
          (eLpNorm (dd dirT (φ n) - Wt) 2 volume + eLpNorm (dd dirT (φ m) - Wt) 2 volume) :=
          add_le_add (eLpNorm_sub_le (by norm_num))
            (eLpNorm_sub_le (by norm_num))
      _ < (ε / 4 + ε / 4) + (ε / 4 + ε / 4) := by
          gcongr
          · exact (hN n hn).1
          · exact (hN m hm).1
          · exact (hN n hn).2
          · exact (hN m hm).2
      _ = 4 * (ε / 4) := by ring
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  · -- `heatA (φ n) − S = (φ n − W)_t + L(φ n − W) − μ(φ n − W)` a.e.
    set K : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * d ^ 2)
    have hb : ∀ n, eLpNorm (heatA a μ (φ n) - S) 2 volume ≤
        eLpNorm (dd dirT (φ n) - Wt) 2 volume +
          K * eLpNorm (hessNorm fun i j => dXXcF (φ n) i j - Wxx i j) 2 volume +
          ENNReal.ofReal μ * eLpNorm (φ n - W) 2 volume := by
      intro n
      have hae : heatA a μ (φ n) - S =ᵐ[volume] fun z =>
          (dd dirT (φ n) - Wt) z + modelOp a (fun i j => dXXcF (φ n) i j - Wxx i j) z -
            (μ : ℂ) * (φ n - W) z := by
        filter_upwards [hWeq] with z hz
        rw [Pi.sub_apply, ← hz]
        simp only [heatA, modelOp, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [eLpNorm_congr_ae hae]
      have hmx : AEStronglyMeasurable (fun z => modelOp a
          (fun i j => dXXcF (φ n) i j - Wxx i j) z) volume :=
        by
          have := aestronglyMeasurable_modelOp ha (T := ⊥)
            (v := fun i j => dXXcF (φ n) i j - Wxx i j) fun i j => by
              rw [halfSpace_bot, Measure.restrict_univ]
              exact (((hφ n).hess i j).continuous.aestronglyMeasurable).sub (hWxx i j)
          rwa [halfSpace_bot, Measure.restrict_univ] at this
      refine (eLpNorm_sub_le (by norm_num)).trans
        (add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl ?_))
          ?_)
      · refine (eLpNorm_mono_real hmx (g := fun z => κ⁻¹ * d ^ 2 *
          hessNorm (fun i j => dXXcF (φ n) i j - Wxx i j) z) fun z => ?_).trans ?_
        · exact norm_modelOp_le ha hκ _ z
        · rw [show (fun z => κ⁻¹ * (d : ℝ) ^ 2 * hessNorm (fun i j => dXXcF (φ n) i j - Wxx i j) z)
              = (κ⁻¹ * (d : ℝ) ^ 2) • hessNorm (fun i j => dXXcF (φ n) i j - Wxx i j) from rfl,
            eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
      · rw [show (fun z => (μ : ℂ) * (φ n - W) z) = (μ : ℂ) • (φ n - W) from rfl,
          eLpNorm_const_smul]
        rw [show ‖(μ : ℂ)‖ₑ = ENNReal.ofReal μ by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hμ.le]]
    have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
    have := ((ht.add (ENNReal.Tendsto.const_mul hxx (Or.inr hK))).add
      (ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.ofReal_ne_top (r := μ)))))
    simp only [mul_zero, add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) hb

/-! ### Multiplication by `e^{ct}` -/

theorem dd_mul_time {g : ℝ → ℂ} (hg : Differentiable ℝ g) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : Differentiable ℝ F) (e z : ℝ × (Fin d → ℝ)) :
    dd e (fun w => g w.1 * F w) z = e.1 • deriv g z.1 * F z + g z.1 * dd e F z := by
  have h1 : HasFDerivAt (fun w : ℝ × (Fin d → ℝ) => g w.1)
      ((fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ))) z :=
    (hg z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h : HasFDerivAt (fun w => g w.1 * F w) _ z := h1.mul (hF z).hasFDerivAt
  have : fderiv ℝ g z.1 e.1 = e.1 • deriv g z.1 := by
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  rw [dd, h.fderiv]
  simp [this, dd]
  ring

/-- `(∂_t + L − μ)(e^{ct} F) = e^{ct} (∂_t + L − (μ − c)) F`. -/
theorem heatA_exp_mul (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ c : ℝ)
    {F : ℝ × (Fin d → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (z : ℝ × (Fin d → ℝ)) :
    heatA a μ (fun w => (Real.exp (c * w.1) : ℂ) * F w) z =
      (Real.exp (c * z.1) : ℂ) * heatA a (μ - c) F z := by
  set g : ℝ → ℂ := fun t => (Real.exp (c * t) : ℂ)
  change heatA a μ (fun w => g w.1 * F w) z = g z.1 * heatA a (μ - c) F z
  have hg : Differentiable ℝ g := fun t =>
    (((Real.differentiable_exp.comp (differentiable_id.const_mul c)) t).hasDerivAt.ofReal_comp
      ).differentiableAt
  have hgd : ∀ t, deriv g t = c * g t := by
    intro t
    have h := (((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c))).ofReal_comp
    have e : (fun y : ℝ => (((Real.exp ∘ HMul.hMul c) y : ℝ) : ℂ)) = g := by
      funext y; simp [g]
    rw [e] at h
    rw [h.deriv]
    simp [g]
    ring
  have hFd := differentiable_of_smooth hF
  have hx : ∀ i, dd (dirX i) (fun w => g w.1 * F w) = fun w => g w.1 * dd (dirX i) F w := by
    intro i; funext w; rw [dd_mul_time hg hFd]; simp [dirX]
  have hxx : ∀ i j, dXXcF (fun w => g w.1 * F w) i j = fun w => g w.1 * dXXcF F i j w := by
    intro i j; funext w
    change dd (dirX j) (dd (dirX i) fun w => g w.1 * F w) w = _
    rw [hx i, dd_mul_time hg (differentiable_of_smooth (contDiff_dd hF _))]
    simp only [dirX, zero_smul, zero_mul, zero_add]
    rfl
  simp only [heatA, modelOp, hxx]
  rw [dd_mul_time hg hFd, hgd]
  have hs : ∑ i, ∑ j, (a z.1 i j : ℂ) * (g z.1 * dXXcF F i j z) =
      g z.1 * ∑ i, ∑ j, (a z.1 i j : ℂ) * dXXcF F i j z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp only [dirT, one_smul, Complex.ofReal_sub]
  ring

end ReactionDiffusionLib.Krylov

end
