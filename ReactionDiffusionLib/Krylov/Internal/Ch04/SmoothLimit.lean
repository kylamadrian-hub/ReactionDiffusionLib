/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.SmoothXConvBound

/-!
# Limits of mollifications in `x` along approximating sequences

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105) ("By Corollary 2.4.3 the
function `v` is infinitely differentiable").

An *approximating sequence* (`IsAppSeq a μ S φ`) is a sequence `φ n ∈ C_0^∞(ℝ^{d+1})`, Cauchy in
`L_2` together with `∂_t φ n`, such that `∂_t φ n + L φ n − μ φ n → S` in `L_2`. For every
`ψ ∈ C_0^∞(ℝ^d)` the mollifications `ψ *_x φ n` converge uniformly (`tendstoUniformly_limX`);
the limit `limX φ ψ` is continuous, and satisfies in `t` the integrated equation
`limX φ ψ (t, x) − limX φ ψ (s, x) = ∫_s^t Tψ` with
`Tψ = ψ *_x S + μ limX φ ψ − a^{ij} limX φ (D_i D_j ψ)` (`limX_sub_eq_integral`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- `u_t + Lu − μu` for a smooth function `u`. -/
noncomputable def heatA (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) (u : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  dd dirT u z + modelOp a (dXXcF u) z - (μ : ℂ) * u z

/-- Smooth coefficients. -/
def IsSmoothCoeff (a : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j, ContDiff ℝ ∞ fun t => a t i j

/-- An approximating sequence for a solution of `u_t + Lu − μu = S` in `W^{1,2}_2(ℝ^{d+1})`. -/
structure IsAppSeq (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) (S : ℝ × (Fin d → ℝ) → ℂ)
    (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ) : Prop where
  test : ∀ n, IsTestC (φ n)
  cauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
    eLpNorm (φ n - φ m) 2 volume + eLpNorm (dd dirT (φ n) - dd dirT (φ m)) 2 volume < ε
  src : Tendsto (fun n => eLpNorm (heatA a μ (φ n) - S) 2 volume) atTop (𝓝 0)

/-- The limit of the mollifications. -/
noncomputable def limX (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ) (ψ : (Fin d → ℝ) → ℝ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  limUnder atTop fun n => xconv ψ (φ n) z

/-! ### Linearity of `xconv` -/

theorem xconv_add {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {F G : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (hG : IsTestC G) (z : ℝ × (Fin d → ℝ)) :
    xconv ψ (F + G) z = xconv ψ F z + xconv ψ G z := by
  simp only [xconv, Pi.add_apply, smul_add]
  exact integral_add (integrable_xconv hψ hF z) (integrable_xconv hψ hG z)

theorem xconv_sub {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {F G : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (hG : IsTestC G) (z : ℝ × (Fin d → ℝ)) :
    xconv ψ (F - G) z = xconv ψ F z - xconv ψ G z := by
  simp only [xconv, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_xconv hψ hF z) (integrable_xconv hψ hG z)

theorem xconv_mul_time (ψ : (Fin d → ℝ) → ℝ) (c : ℝ → ℂ) (F : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) :
    xconv ψ (fun w => c w.1 * F w) z = c z.1 * xconv ψ F z := by
  simp only [xconv, sub_zero_prod]
  rw [← integral_const_mul]
  congr 1; funext y
  rw [mul_smul_comm]

theorem xconv_sum {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {ι : Type*} (s : Finset ι)
    {F : ι → ℝ × (Fin d → ℝ) → ℂ} (hF : ∀ i, IsTestC (F i)) (z : ℝ × (Fin d → ℝ)) :
    xconv ψ (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, xconv ψ (F i) z := by
  simp only [xconv, Finset.smul_sum]
  exact integral_finsetSum s fun i _ => integrable_xconv hψ (hF i) z

theorem dd_sub' {F G : ℝ × (Fin d → ℝ) → ℂ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (e : ℝ × (Fin d → ℝ)) : dd e (F - G) = dd e F - dd e G := by
  funext z
  simp [dd, fderiv_sub (hF z) (hG z)]

theorem IsTestC.ddir {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (e : ℝ × (Fin d → ℝ)) :
    IsTestC (dd e φ) := hφ.fderiv_apply e

theorem IsTestC.finsetSum {ι : Type*} (s : Finset ι) {F : ι → ℝ × (Fin d → ℝ) → ℂ}
    (hF : ∀ i, IsTestC (F i)) : IsTestC fun z => ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact IsTestC.zero
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i).add ih

theorem IsTestC.mul_time {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) {c : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ c) : IsTestC fun z => c z.1 * φ z :=
  ⟨(hc.comp contDiff_fst).mul hφ.1, hφ.2.mul_left⟩

theorem isTestC_coeff {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsSmoothCoeff a)
    {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : IsTestC φ) (i j : Fin d) : IsTestC fun z => (a z.1 i j : ℂ) * φ z :=
  hφ.mul_time (Complex.ofRealCLM.contDiff.comp (ha i j))

theorem IsTestC.hess {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (i j : Fin d) :
    IsTestC (dXXcF φ i j) := (hφ.ddir (dirX i)).ddir (dirX j)

theorem IsTestC.heat {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsSmoothCoeff a) (μ : ℝ)
    {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) : IsTestC (heatA a μ φ) := by
  have h1 : IsTestC fun z => modelOp a (dXXcF φ) z :=
    IsTestC.finsetSum _ fun i => IsTestC.finsetSum _ fun j => isTestC_coeff ha (hφ.hess i j) i j
  have h2 : IsTestC fun z => (μ : ℂ) * φ z := hφ.mul_time contDiff_const
  exact ((hφ.ddir dirT).add h1).sub h2

/-- The `t`-derivative of `ψ *_x φ` through the equation. -/
theorem xconv_dirT_eq {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsSmoothCoeff a) (μ : ℝ)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ)
    (z : ℝ × (Fin d → ℝ)) :
    xconv ψ (dd dirT φ) z = xconv ψ (heatA a μ φ) z + (μ : ℂ) * xconv ψ φ z -
      ∑ i, ∑ j, (a z.1 i j : ℂ) * xconv (pdX i (pdX j ψ)) φ z := by
  have hM : IsTestC fun w => ∑ i, ∑ j, (a w.1 i j : ℂ) * dXXcF φ i j w :=
    IsTestC.finsetSum _ fun i => IsTestC.finsetSum _ fun j => isTestC_coeff ha (hφ.hess i j) i j
  have hμ : IsTestC fun w => (μ : ℂ) * φ w := hφ.mul_time contDiff_const
  have heq : dd dirT φ = (heatA a μ φ + fun w => (μ : ℂ) * φ w) -
      fun w => ∑ i, ∑ j, (a w.1 i j : ℂ) * dXXcF φ i j w := by
    funext w; simp only [heatA, modelOp, Pi.add_apply, Pi.sub_apply]; ring
  rw [heq, xconv_sub hψ ((hφ.heat ha μ).add hμ) hM, xconv_add hψ (hφ.heat ha μ) hμ,
    xconv_mul_time ψ (fun _ => (μ : ℂ)) φ z]
  congr 1
  rw [xconv_sum hψ _ fun i => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [xconv_sum hψ _ fun j => isTestC_coeff ha (hφ.hess i j) i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [xconv_mul_time ψ (fun t => (a t i j : ℂ)) (dXXcF φ i j) z]
    congr 1
    have e1 : dXXcF φ i j = dd (dirX j) (dd (dirX i) φ) := rfl
    rw [e1, ← dd_xconv hψ (hφ.ddir (dirX i)), dd_dirX_xconv hψ (hφ.ddir (dirX i)),
      ← dd_xconv (hψ.pdX j) hφ, dd_dirX_xconv (hψ.pdX j) hφ]
  · exact IsTestC.finsetSum _ fun j => isTestC_coeff ha (hφ.hess i j) i j

/-! ### Uniform convergence -/

theorem tendstoUniformly_limUnder {X : Type*} {F : ℕ → X → ℂ}
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x, ‖F n x - F m x‖ ≤ ε) :
    TendstoUniformly F (fun x => limUnder atTop fun n => F n x) atTop := by
  have hconv : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (limUnder atTop fun n => F n x)) := by
    intro x
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm]; exact (hN n hn m hm x).trans_lt (by linarith)⟩
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  refine eventually_atTop.2 ⟨N, fun n hn x => ?_⟩
  have hlim : Tendsto (fun m => ‖F m x - F n x‖) atTop
      (𝓝 ‖(limUnder atTop fun n => F n x) - F n x‖) :=
    ((hconv x).sub_const _).norm
  have hle : ‖(limUnder atTop fun n => F n x) - F n x‖ ≤ ε / 2 :=
    le_of_tendsto hlim (eventually_atTop.2 ⟨N, fun m hm => hN n hn m hm x⟩)
  rw [dist_eq_norm]
  linarith

theorem eLpNorm_testX_lt_top {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) :
    eLpNorm ψ 2 volume < ⊤ :=
  (hψ.continuous.memLp_of_hasCompactSupport hψ.2).eLpNorm_lt_top

theorem IsAppSeq.tendstoUniformly {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    {S : ℝ × (Fin d → ℝ) → ℂ} {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφ : IsAppSeq a μ S φ)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) :
    TendstoUniformly (fun n => xconv ψ (φ n)) (limX φ ψ) atTop := by
  refine tendstoUniformly_limUnder fun ε hε => ?_
  set C := eLpNorm ψ 2 volume
  have hC : C ≠ ⊤ := (eLpNorm_testX_lt_top hψ).ne
  set η : ℝ≥0∞ := ENNReal.ofReal ε / (C + 1)
  have hη : 0 < η := ENNReal.div_pos (by simpa using hε) (by simp [hC])
  obtain ⟨N, hN⟩ := hφ.cauchy η hη
  refine ⟨N, fun m hm n hn z => ?_⟩
  have hsub := xconv_sub hψ (hφ.test n) (hφ.test m) z
  have hb := enorm_xconv_le hψ ((hφ.test n).sub (hφ.test m)) z
  rw [hsub, dd_sub' (hφ.test n).differentiable (hφ.test m).differentiable] at hb
  have h1 : C * (eLpNorm (φ n - φ m) 2 volume +
      eLpNorm (dd dirT (φ n) - dd dirT (φ m)) 2 volume) ≤ (C + 1) * η :=
    mul_le_mul' le_self_add (hN m hm n hn).le
  rw [ENNReal.mul_div_cancel (by simp) (by simp [hC])] at h1
  have := hb.trans h1
  rw [← ofReal_norm] at this
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 this

theorem IsAppSeq.continuous_limX {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    {S : ℝ × (Fin d → ℝ) → ℂ} {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφ : IsAppSeq a μ S φ)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) : Continuous (limX φ ψ) :=
  (hφ.tendstoUniformly hψ).continuous (Frequently.of_forall fun n =>
    continuous_xconv hψ (hφ.test n))

/-! ### The equation in `t` -/

/-- `Tψ = ψ *_x S + μ limX φ ψ − a^{ij}(t) limX φ (D_i D_j ψ)`. -/
noncomputable def limT (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) (S : ℝ × (Fin d → ℝ) → ℂ)
    (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ) (ψ : (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  xconv ψ S z + (μ : ℂ) * limX φ ψ z - ∑ i, ∑ j, (a z.1 i j : ℂ) * limX φ (pdX i (pdX j ψ)) z

theorem continuous_coeffC {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsSmoothCoeff a) (i j : Fin d) :
    Continuous fun t => (a t i j : ℂ) :=
  Complex.continuous_ofReal.comp (ha i j).continuous

theorem IsAppSeq.continuous_limT {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsSmoothCoeff a)
    {μ : ℝ} {S : ℝ × (Fin d → ℝ) → ℂ} (hS : IsTestC S) {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) :
    Continuous (limT a μ S φ ψ) := by
  refine ((continuous_xconv hψ hS).add (continuous_const.mul (hφ.continuous_limX hψ))).sub ?_
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_coeffC ha i j).comp continuous_fst).mul
      (hφ.continuous_limX ((hψ.pdX j).pdX i))

/-- `∫_s^t c f_n → ∫_s^t c f` for `f_n → f` uniformly and `c` continuous. -/
theorem tendsto_intervalIntegral_mul {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hF : TendstoUniformly F f atTop) (hFc : ∀ n, Continuous (F n)) {c : ℝ → ℂ}
    (hc : Continuous c) (s t : ℝ) :
    Tendsto (fun n => ∫ τ in s..t, c τ * F n τ) atTop (𝓝 (∫ τ in s..t, c τ * f τ)) := by
  have hf : Continuous f := hF.continuous (Frequently.of_forall hFc)
  obtain ⟨A, hA⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    hc.continuousOn
  set K : ℝ := (|A| + 1) * (|t - s| + 1)
  have hK : 0 < K := by positivity
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hF (ε / K)
    (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (f := fun τ => c τ * F n τ)
    (g := fun τ => c τ * f τ) ((hc.mul (hFc n)).intervalIntegrable _ _)
    ((hc.mul hf).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (|A| + 1) * (ε / K))
    fun τ hτ => ?_).trans_lt ?_
  · rw [← mul_sub, norm_mul]
    refine mul_le_mul ((hA τ (uIoc_subset_uIcc hτ)).trans (by linarith [le_abs_self A]))
      ?_ (norm_nonneg _) (by positivity)
    rw [← dist_eq_norm, dist_comm]; exact (hN n hn τ).le
  · have : (|A| + 1) * (ε / K) * |t - s| = ε * (|t - s| / (|t - s| + 1)) := by
      simp only [K]; field_simp
    rw [this]
    have h1 : |t - s| / (|t - s| + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith

/-- Splitting an interval integral of `A + μ B − Σ C`. -/
theorem intervalIntegral_split {A B : ℝ → ℂ} {C : Fin d → Fin d → ℝ → ℂ} (hA : Continuous A)
    (hB : Continuous B) (hC : ∀ i j, Continuous (C i j)) (μ : ℂ) (s t : ℝ) :
    ∫ τ in s..t, (A τ + μ * B τ - ∑ i, ∑ j, C i j τ) =
      (∫ τ in s..t, A τ) + μ * (∫ τ in s..t, B τ) - ∑ i, ∑ j, ∫ τ in s..t, C i j τ := by
  have hC' : ∀ i, Continuous fun τ => ∑ j, C i j τ := fun i =>
    continuous_finsetSum _ fun j _ => hC i j
  rw [intervalIntegral.integral_sub (f := fun τ => A τ + μ * B τ)
      (g := fun τ => ∑ i, ∑ j, C i j τ)
      ((hA.add (continuous_const.mul hB)).intervalIntegrable _ _)
      ((continuous_finsetSum _ fun i _ => hC' i).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := A) (g := fun τ => μ * B τ) (hA.intervalIntegrable _ _)
      ((continuous_const.mul hB).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ => (hC' i).intervalIntegrable _ _]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact intervalIntegral.integral_finsetSum fun j _ => (hC i j).intervalIntegrable _ _

/-- **The integrated equation in `t`.** -/
theorem IsAppSeq.limX_sub_eq_integral {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsSmoothCoeff a) {μ : ℝ} {S : ℝ × (Fin d → ℝ) → ℂ} (hS : IsTestC S)
    {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ}
    (hψ : IsTestX ψ) (x : Fin d → ℝ) {s t : ℝ} (hst : s ≤ t) :
    limX φ ψ (t, x) - limX φ ψ (s, x) = ∫ τ in s..t, limT a μ S φ ψ (τ, x) := by
  have hU := fun ψ' (h' : IsTestX ψ') => ((hφ.tendstoUniformly h').comp fun τ : ℝ => (τ, x))
  have hcx : ∀ ψ', IsTestX ψ' → ∀ n, Continuous fun τ : ℝ => xconv ψ' (φ n) (τ, x) :=
    fun ψ' h' n => (continuous_xconv h' (hφ.test n)).comp (by fun_prop)
  have hlc : ∀ ψ', IsTestX ψ' → Continuous fun τ : ℝ => limX φ ψ' (τ, x) :=
    fun ψ' h' => (hφ.continuous_limX h').comp (by fun_prop)
  have hSc : Continuous fun τ : ℝ => xconv ψ S (τ, x) :=
    (continuous_xconv hψ hS).comp (by fun_prop)
  have hHc : ∀ n, Continuous fun τ : ℝ => xconv ψ (heatA a μ (φ n)) (τ, x) :=
    fun n => (continuous_xconv hψ ((hφ.test n).heat ha μ)).comp (by fun_prop)
  set ψ2 : Fin d → Fin d → (Fin d → ℝ) → ℝ := fun i j => pdX i (pdX j ψ)
  have hψ2 : ∀ i j, IsTestX (ψ2 i j) := fun i j => (hψ.pdX j).pdX i
  have hac := continuous_coeffC ha
  -- the identity for each `n`
  have hn : ∀ n, xconv ψ (φ n) (t, x) - xconv ψ (φ n) (s, x) =
      (∫ τ in s..t, xconv ψ (heatA a μ (φ n)) (τ, x)) +
        ((μ : ℂ) * ∫ τ in s..t, xconv ψ (φ n) (τ, x)) -
        ∑ i, ∑ j, ∫ τ in s..t, (a τ i j : ℂ) * xconv (ψ2 i j) (φ n) (τ, x) := by
    intro n
    have hder : ∀ τ, HasDerivAt (fun τ => xconv ψ (φ n) (τ, x))
        (xconv ψ (dd dirT (φ n)) (τ, x)) τ := by
      intro τ
      have := hasDerivAt_dd_time (differentiable_xconv hψ (hφ.test n)) x τ
      rwa [dd_xconv hψ (hφ.test n)] at this
    have hdc : Continuous fun τ => xconv ψ (dd dirT (φ n)) (τ, x) :=
      (continuous_xconv hψ ((hφ.test n).ddir dirT)).comp (by fun_prop)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder τ)
      (hdc.intervalIntegrable _ _)]
    simp_rw [xconv_dirT_eq ha μ hψ (hφ.test n)]
    exact intervalIntegral_split (hHc n) (hcx ψ hψ n) (fun i j => (hac i j).mul
      (hcx _ (hψ2 i j) n)) (μ : ℂ) s t
  -- limits
  have hL : Tendsto (fun n => xconv ψ (φ n) (t, x) - xconv ψ (φ n) (s, x)) atTop
      (𝓝 (limX φ ψ (t, x) - limX φ ψ (s, x))) :=
    ((hφ.tendstoUniformly hψ).tendsto_at _).sub ((hφ.tendstoUniformly hψ).tendsto_at _)
  have hH : Tendsto (fun n => ∫ τ in s..t, xconv ψ (heatA a μ (φ n)) (τ, x)) atTop
      (𝓝 (∫ τ in s..t, xconv ψ S (τ, x))) := by
    rw [tendsto_iff_eNorm_sub_tendsto_zero]
    set C := ENNReal.ofReal (t - s) ^ (1 / 2 : ℝ) * eLpNorm ψ 2 volume
    have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top) (eLpNorm_testX_lt_top hψ).ne
    have hb : ∀ n, ‖(∫ τ in s..t, xconv ψ (heatA a μ (φ n)) (τ, x)) -
        ∫ τ in s..t, xconv ψ S (τ, x)‖ₑ ≤ C * eLpNorm (heatA a μ (φ n) - S) 2 volume := by
      intro n
      rw [← intervalIntegral.integral_sub ((hHc n).intervalIntegrable _ _)
        (hSc.intervalIntegrable _ _), intervalIntegral.integral_of_le hst]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      have h1 := lintegral_xconv_le hψ.continuous
        (((hφ.test n).heat ha μ).continuous.sub hS.continuous) x s t
      refine le_trans ?_ h1
      refine (lintegral_mono_set Ioc_subset_Icc_self).trans_eq' ?_
      congr 1; funext τ
      rw [xconv_sub hψ ((hφ.test n).heat ha μ) hS]
    have h0 := ENNReal.Tendsto.const_mul hφ.src (Or.inr hC)
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      hb
  have hμ : Tendsto (fun n => (μ : ℂ) * ∫ τ in s..t, xconv ψ (φ n) (τ, x)) atTop
      (𝓝 ((μ : ℂ) * ∫ τ in s..t, limX φ ψ (τ, x))) := by
    have := tendsto_intervalIntegral_mul (hU ψ hψ) (hcx ψ hψ) continuous_const s t
      (c := fun _ => (1 : ℂ))
    simp only [one_mul] at this
    exact this.const_mul _
  have hA : Tendsto (fun n => ∑ i, ∑ j, ∫ τ in s..t, (a τ i j : ℂ) * xconv (ψ2 i j) (φ n) (τ, x))
      atTop (𝓝 (∑ i, ∑ j, ∫ τ in s..t, (a τ i j : ℂ) * limX φ (ψ2 i j) (τ, x))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_intervalIntegral_mul (hU _ (hψ2 i j)) (hcx _ (hψ2 i j)) (hac i j) s t
  have hlim := tendsto_nhds_unique hL (by
    simp_rw [hn]; exact (hH.add hμ).sub hA)
  rw [hlim]
  simp only [limT]
  exact (intervalIntegral_split hSc (hlc ψ hψ) (fun i j => (hac i j).mul (hlc _ (hψ2 i j)))
    (μ : ℂ) s t).symm

end ReactionDiffusionLib.Krylov

end
