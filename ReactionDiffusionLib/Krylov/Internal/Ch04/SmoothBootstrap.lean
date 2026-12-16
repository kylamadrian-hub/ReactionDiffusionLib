/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.SmoothLimit
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Smoothness of the mollified limits (cf. Krylov, Corollary 2.4.3)

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105): "By Corollary 2.4.3 the
function `v` is infinitely differentiable". Here, for smooth coefficients `a(t)`, a smooth
right-hand side `S ∈ C_0^∞` and an approximating sequence `φ` (`IsAppSeq a μ S φ`), the limits
`limX φ ψ` of the `x`-mollifications are infinitely differentiable, with
`D_i limX φ ψ = limX φ (D_i ψ)` and `∂_t limX φ ψ = ψ *_x S + μ limX φ ψ − a^{ij} limX φ (D_iD_jψ)`
(`IsAppSeq.limX_smooth`). The proof is a bootstrap: the partial derivatives in `x` and `t` are of
the same form, they are continuous, and by induction all of them are `C^k` for every `k`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ}

/-! ### Linear maps on `ℝ^{d+1}` -/

/-- `w ↦ w_t`, with values in `ℂ`. -/
noncomputable def clmT : (ℝ × (Fin d → ℝ)) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).smulRight (1 : ℂ)

/-- `w ↦ w_{x^i}`, with values in `ℂ`. -/
noncomputable def clmX (i : Fin d) : (ℝ × (Fin d → ℝ)) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))).smulRight
    (1 : ℂ)

/-- `v ↦ v_i` on `ℝ^d`, with values in `ℂ`. -/
noncomputable def clmP (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj i).smulRight (1 : ℂ)

theorem eq_sum_dir (w : ℝ × (Fin d → ℝ)) : w = w.1 • dirT + ∑ i, w.2 i • dirX i := by
  ext j
  · simp [dirT, dirX, Prod.fst_sum]
  · simp [dirT, dirX, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem clm_decomp (M : (ℝ × (Fin d → ℝ)) →L[ℝ] ℂ) :
    M = M dirT • clmT + ∑ i, M (dirX i) • clmX i := by
  refine ContinuousLinearMap.ext fun w => ?_
  conv_lhs => rw [eq_sum_dir w]
  simp [clmT, clmX, map_sum, mul_comm]

theorem clm_decomp_x (M : (Fin d → ℝ) →L[ℝ] ℂ) :
    M = ∑ i, M (Pi.single i 1) • clmP i := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ i, v i • (Pi.single i 1 : Fin d → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [clmP, map_sum, mul_comm]

theorem norm_sum_smul_clmP_le (c : Fin d → ℂ) : ‖∑ i, c i • clmP i‖ ≤ ∑ i, ‖c i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, clmP, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_smul, norm_one, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)

/-- **`C^{k+1}` from the partial derivatives.** -/
theorem contDiff_succ_of_dd {f : ℝ × (Fin d → ℝ) → ℂ} {k : ℕ} (hf : Differentiable ℝ f)
    (ht : ContDiff ℝ k (dd dirT f)) (hx : ∀ i, ContDiff ℝ k (dd (dirX i) f)) :
    ContDiff ℝ ((k : WithTop ℕ∞) + 1) f := by
  have hfd : fderiv ℝ f = fun z => dd dirT f z • clmT + ∑ i, dd (dirX i) f z • clmX i :=
    funext fun z => clm_decomp _
  refine contDiff_succ_iff_fderiv.2 ⟨hf, fun h => absurd h (by simp), ?_⟩
  rw [hfd]
  exact (ht.smul contDiff_const).add (ContDiff.sum fun i _ => (hx i).smul contDiff_const)

theorem contDiff_infty_of_forall {f : ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ k : ℕ, ContDiff ℝ k f) : ContDiff ℝ ∞ f := contDiff_infty.2 h

/-- `ψ *_x G` is smooth for `G ∈ C_0^∞`. -/
theorem contDiff_xconv {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {G : ℝ × (Fin d → ℝ) → ℂ}
    (hG : IsTestC G) : ContDiff ℝ ∞ (xconv ψ G) := by
  suffices h : ∀ k : ℕ, ∀ G, IsTestC G → ContDiff ℝ k (xconv ψ G) from
    contDiff_infty_of_forall fun k => h k G hG
  intro k
  induction k with
  | zero => exact fun G hG => contDiff_zero.2 (continuous_xconv hψ hG)
  | succ k ih =>
    intro G hG
    have := contDiff_succ_of_dd (differentiable_xconv hψ hG)
      (by rw [dd_xconv hψ hG]; exact ih _ (hG.ddir dirT))
      (fun i => by rw [dd_xconv hψ hG]; exact ih _ (hG.ddir (dirX i)))
    exact_mod_cast this

/-! ### The partial derivatives of the limits -/

/-- The derivative in `x` of a slice. -/
theorem hasFDerivAt_slice_x {f : ℝ × (Fin d → ℝ) → ℂ} (hf : Differentiable ℝ f) (t : ℝ)
    (x : Fin d → ℝ) :
    HasFDerivAt (fun x => f (t, x)) (∑ i, dd (dirX i) f (t, x) • clmP i) x := by
  have h := (hf (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  refine h.congr_fderiv ?_
  rw [clm_decomp_x ((fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)))]
  rfl

theorem tendstoUniformly_sum_clmP {F : ℕ → Fin d → (Fin d → ℝ) → ℂ} {G : Fin d → (Fin d → ℝ) → ℂ}
    (h : ∀ i, TendstoUniformly (F · i) (G i) atTop) :
    TendstoUniformly (fun n x => ∑ i, F n i x • clmP i) (fun x => ∑ i, G i x • clmP i)
      atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  have h1 : ∀ᶠ n in atTop, ∀ i x, dist (G i x) (F n i x) < ε / (d + 1) := by
    simp only [eventually_all]
    exact fun i => Metric.tendstoUniformly_iff.1 (h i) _ (by positivity)
  filter_upwards [h1] with n hn x
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  refine (norm_sum_smul_clmP_le _).trans_lt ?_
  calc ∑ i, ‖G i x - F n i x‖ ≤ ∑ _i : Fin d, ε / (d + 1) :=
        Finset.sum_le_sum fun i _ => by rw [← dist_eq_norm]; exact (hn i x).le
    _ = d * (ε / (d + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

variable {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} {S : ℝ × (Fin d → ℝ) → ℂ}
  {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ}

theorem IsAppSeq.hasFDerivAt_x (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ}
    (hψ : IsTestX ψ) (t : ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (fun x => limX φ ψ (t, x)) (∑ i, limX φ (pdX i ψ) (t, x) • clmP i) x := by
  have hU := fun i => ((hφ.tendstoUniformly (hψ.pdX i)).comp fun x : Fin d → ℝ => (t, x))
  refine hasFDerivAt_of_tendstoUniformly (f := fun n x => xconv ψ (φ n) (t, x))
    (f' := fun n x => ∑ i, xconv (pdX i ψ) (φ n) (t, x) • clmP i)
    (tendstoUniformly_sum_clmP (F := fun n i x => xconv (pdX i ψ) (φ n) (t, x)) hU)
    (fun n x => ?_) (fun x => (hφ.tendstoUniformly hψ).tendsto_at _) x
  have := hasFDerivAt_slice_x (differentiable_xconv hψ (hφ.test n)) t x
  simpa only [dd_dirX_xconv hψ (hφ.test n)] using this

theorem IsAppSeq.hasDerivAt_t (ha : IsSmoothCoeff a) (hS : IsTestC S)
    (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) (t : ℝ)
    (x : Fin d → ℝ) :
    HasDerivAt (fun τ => limX φ ψ (τ, x)) (limT a μ S φ ψ (t, x)) t := by
  have hc : Continuous fun τ => limT a μ S φ ψ (τ, x) :=
    (hφ.continuous_limT ha hS hψ).comp (by fun_prop)
  have h1 := (hc.integral_hasStrictDerivAt (t - 1) t).hasDerivAt.const_add
    (limX φ ψ (t - 1, x))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show t - 1 < t by linarith)] with τ hτ
  rw [← hφ.limX_sub_eq_integral ha hS hψ x (le_of_lt hτ)]
  ring

/-- **The derivative of the limits.** -/
theorem IsAppSeq.hasFDerivAt (ha : IsSmoothCoeff a) (hS : IsTestC S)
    (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) (z : ℝ × (Fin d → ℝ)) :
    HasFDerivAt (limX φ ψ) ((limT a μ S φ ψ z • (1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℂ)).coprod
      (∑ i, limX φ (pdX i ψ) z • clmP i)) z := by
  have hc1 : Continuous fun p : ℝ × (Fin d → ℝ) =>
      limT a μ S φ ψ p • (1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℂ) :=
    (hφ.continuous_limT ha hS hψ).smul continuous_const
  have hc2 : Continuous fun p : ℝ × (Fin d → ℝ) => ∑ i, limX φ (pdX i ψ) p • clmP i :=
    continuous_finsetSum _ fun i _ => (hφ.continuous_limX (hψ.pdX i)).smul continuous_const
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z)
    (f := fun t x => limX φ ψ (t, x))
    (f₁ := fun t x => limT a μ S φ ψ (t, x) • (1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℂ))
    (f₂ := fun t x => ∑ i, limX φ (pdX i ψ) (t, x) • clmP i)
    (Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    hc1.continuousAt hc2.continuousAt
  · exact h.hasFDerivAt
  · have := (hφ.hasDerivAt_t ha hS hψ v.1 v.2).hasFDerivAt
    refine this.congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change _ = (limT a μ S φ ψ (v.1, v.2) • (1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℂ)) 1
    simp
  · exact hφ.hasFDerivAt_x hψ v.1 v.2

theorem IsAppSeq.differentiable_limX (ha : IsSmoothCoeff a) (hS : IsTestC S)
    (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) :
    Differentiable ℝ (limX φ ψ) :=
  fun z => (hφ.hasFDerivAt ha hS hψ z).differentiableAt

theorem IsAppSeq.dd_dirT_limX (ha : IsSmoothCoeff a) (hS : IsTestC S)
    (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) :
    dd dirT (limX φ ψ) = limT a μ S φ ψ := by
  funext z
  simp [dd, (hφ.hasFDerivAt ha hS hψ z).fderiv, dirT]

theorem IsAppSeq.dd_dirX_limX (ha : IsSmoothCoeff a) (hS : IsTestC S)
    (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) (i : Fin d) :
    dd (dirX i) (limX φ ψ) = limX φ (pdX i ψ) := by
  funext z
  simp [dd, (hφ.hasFDerivAt ha hS hψ z).fderiv, dirX, clmP, Pi.single_apply]

/-- **Smoothness of the limits** (the bootstrap). -/
theorem IsAppSeq.contDiff_limX (ha : IsSmoothCoeff a) (hS : IsTestC S)
    (hφ : IsAppSeq a μ S φ) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) :
    ContDiff ℝ ∞ (limX φ ψ) := by
  suffices h : ∀ k : ℕ, ∀ ψ, IsTestX ψ → ContDiff ℝ k (limX φ ψ) from
    contDiff_infty_of_forall fun k => h k ψ hψ
  intro k
  induction k with
  | zero => exact fun ψ hψ => contDiff_zero.2 (hφ.continuous_limX hψ)
  | succ k ih =>
    intro ψ hψ
    have hT : ContDiff ℝ k (limT a μ S φ ψ) := by
      refine (((contDiff_xconv hψ hS).of_le (by exact_mod_cast le_top)).add
        (contDiff_const.mul (ih ψ hψ))).sub (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
      exact ((Complex.ofRealCLM.contDiff.comp (ha i j)).comp contDiff_fst).of_le
        (by exact_mod_cast le_top) |>.mul (ih _ ((hψ.pdX j).pdX i))
    have := contDiff_succ_of_dd (hφ.differentiable_limX ha hS hψ)
      (by rw [hφ.dd_dirT_limX ha hS hψ]; exact hT)
      (fun i => by rw [hφ.dd_dirX_limX ha hS hψ]; exact ih _ (hψ.pdX i))
    exact_mod_cast this

end ReactionDiffusionLib.Krylov

end
