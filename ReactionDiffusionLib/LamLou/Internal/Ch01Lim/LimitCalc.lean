/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv

/-!
# Analysis tools for the limit `t → ∞` (Lam–Lou, Corollary 1.2.4, second part)

Lam–Lou, Corollary 1.2.4 (p. 11): "`u_∞(x) := lim_{t→∞} u(x, t)` converges in `C(Ω̄)`, such
that `u_∞ ∈ W^{2,p}(Ω)` [...] is a strong solution of (1.16)". Tools for the identification of
the limit:

* `tendsto_intervalIntegral_of_tendsto`: if `ψ(s) → L` then `∫_t^{t+1} ψ → L`;
* `tendsto_eLpNorm_zero_of_bound`: bounded convergence in `L^q` of a finite measure;
* `exists_hasGradientAt_of_holder`: if `φ_s → U` pointwise near `x` and the derivatives `Dφ_s`
  are uniformly Hölder continuous at `x`, then `U` is differentiable at `x` and
  `∇φ_s(x) → ∇U(x)` (mean value interpolation);
* `IsObliqueStrongSolution.congr_closure`: a strong solution may be changed off `Ω̄` and its
  right-hand side on a null set.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology Metric MeasureTheory InnerProductSpace
  ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- If `ψ(s) → L` as `s → ∞` (and `ψ` is eventually integrable on unit intervals), then the
averages `∫_t^{t+1} ψ(s) ds` tend to `L`. -/
theorem tendsto_intervalIntegral_of_tendsto {ψ : ℝ → ℝ} {L : ℝ} (hψ : Tendsto ψ atTop (𝓝 L))
    (hint : ∀ᶠ t in atTop, IntervalIntegrable ψ volume t (t + 1)) :
    Tendsto (fun t => ∫ s in t..t + 1, ψ s) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hψ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS⟩ := hψ (ε / 2) (half_pos hε)
  filter_upwards [hint, eventually_ge_atTop S] with t ht htS
  have h1 : ∫ s in t..t + 1, ψ s = (∫ s in t..t + 1, (ψ s - L)) + L := by
    rw [intervalIntegral.integral_sub ht intervalIntegrable_const]
    simp
  have h2 : ‖∫ s in t..t + 1, (ψ s - L)‖ ≤ ε / 2 * |t + 1 - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le (by linarith)] at hs
    rw [← dist_eq_norm]
    exact (hS s (by linarith [hs.1])).le
  rw [show |t + 1 - t| = 1 by norm_num, mul_one] at h2
  rw [Real.dist_eq, h1, add_sub_cancel_right, ← Real.norm_eq_abs]
  linarith

/-- **Bounded convergence in `L^q`** of a finite measure (`0 < q < ∞`): uniformly bounded
functions converging to `0` almost everywhere converge to `0` in `L^q`. -/
theorem tendsto_eLpNorm_zero_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) {h : ℝ → X → ℝ} {B : ℝ}
    (hmeas : ∀ᶠ t in atTop, AEStronglyMeasurable (h t) μ)
    (hbd : ∀ᶠ t in atTop, ∀ᵐ x ∂μ, |h t x| ≤ B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t => h t x) atTop (𝓝 0)) :
    Tendsto (fun t => eLpNorm (h t) q μ) atTop (𝓝 0) := by
  have hq0' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hL : Tendsto (fun t => ∫⁻ x, ‖h t x‖ₑ ^ q.toReal ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ) (l := (atTop : Filter ℝ))
      (F := fun t x => ‖h t x‖ₑ ^ q.toReal) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal B ^ q.toReal) ?_ ?_ ?_ ?_
    · simpa using this
    · filter_upwards [hmeas] with t ht
      exact ht.eNorm.pow_const _
    · filter_upwards [hbd] with t ht
      filter_upwards [ht] with x hx
      refine ENNReal.rpow_le_rpow ?_ hq0'.le
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal hx
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0'.le ENNReal.ofReal_ne_top)
        (measure_ne_top μ univ)
    · filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun t => ‖h t x‖ₑ) atTop (𝓝 0) := by
        have h0 := (continuous_eNorm.tendsto (0 : ℝ)).comp hx
        rw [eNorm_zero] at h0
        exact h0
      have h2 := ((ENNReal.continuous_rpow_const (y := q.toReal)).tendsto 0).comp h1
      rw [ENNReal.zero_rpow_of_pos hq0'] at h2
      exact h2
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0).comp hL
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hq0')] at h3
  refine h3.congr' ?_
  filter_upwards [hmeas] with t ht
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq ht]
  rfl

/-- The derivative of a real function on `ℝ^N` is the inner product with its gradient. -/
theorem fderiv_apply_eq_inner_gradient (φ : E → ℝ) (x v : E) :
    fderiv ℝ φ x v = ⟪gradient φ x, v⟫_ℝ := by
  rw [gradient, toDual_symm_apply]

/-- The coordinates of the gradient are the partial derivatives. -/
theorem gradient_apply_single (φ : E → ℝ) (x : E) (i : Fin N) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  rw [fderiv_apply_eq_inner_gradient, EuclideanSpace.inner_single_right]
  simp

/-- **Mean value interpolation.** If `φ` is differentiable on `B̄(x, r)` with
`‖Dφ(y) − Dφ(x)‖ ≤ C ‖y − x‖^α` there (`C, α ≥ 0`), then
`|φ(x + v) − φ(x) − Dφ(x) v| ≤ C ‖v‖^α ‖v‖` for `‖v‖ ≤ r`. -/
theorem abs_sub_sub_fderiv_le {φ : E → ℝ} {x v : E} {r C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hd : ∀ y ∈ closedBall x r, DifferentiableAt ℝ φ y)
    (hH : ∀ y ∈ closedBall x r, ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ C * ‖y - x‖ ^ α)
    (hv : ‖v‖ ≤ r) :
    |φ (x + v) - φ x - fderiv ℝ φ x v| ≤ C * ‖v‖ ^ α * ‖v‖ := by
  have hsub : closedBall x ‖v‖ ⊆ closedBall x r := closedBall_subset_closedBall hv
  have h := (convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (f := φ) (φ := fderiv ℝ φ x) (C := C * ‖v‖ ^ α) (fun y hy => hd y (hsub hy))
    (fun y hy => (hH y (hsub hy)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_iff_norm.1 hy) hα) hC))
    (mem_closedBall_self (norm_nonneg v))
    (show x + v ∈ closedBall x ‖v‖ by rw [mem_closedBall_iff_norm, add_sub_cancel_left])
  simpa [Real.norm_eq_abs] using h

/-- **Limits of uniformly `C^{1,α}` functions** (mean value interpolation). Let `φ_s → U`
pointwise on `B̄(x, r)` as `s → ∞`, where for `s ≥ s₀` every `φ_s` is differentiable on
`B̄(x, r)` with `‖Dφ_s(y) − Dφ_s(x)‖ ≤ C ‖y − x‖^α`, `α > 0`. Then `U` has a gradient `G` at `x`
and `∇φ_s(x) → G`. -/
theorem exists_hasGradientAt_of_holder {φ : ℝ → E → ℝ} {U : E → ℝ} {x : E} {r C α s₀ : ℝ}
    (hr : 0 < r) (hα : 0 < α)
    (hd : ∀ s, s₀ ≤ s → ∀ y ∈ closedBall x r, DifferentiableAt ℝ (φ s) y)
    (hH : ∀ s, s₀ ≤ s → ∀ y ∈ closedBall x r,
      ‖fderiv ℝ (φ s) y - fderiv ℝ (φ s) x‖ ≤ C * ‖y - x‖ ^ α)
    (hlim : ∀ y ∈ closedBall x r, Tendsto (fun s => φ s y) atTop (𝓝 (U y))) :
    ∃ G : E, HasGradientAt U G x ∧ Tendsto (fun s => gradient (φ s) x) atTop (𝓝 G) := by
  set Cp := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hH' : ∀ s, s₀ ≤ s → ∀ y ∈ closedBall x r,
      ‖fderiv ℝ (φ s) y - fderiv ℝ (φ s) x‖ ≤ Cp * ‖y - x‖ ^ α := fun s hs y hy =>
    (hH s hs y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hkey : ∀ s, s₀ ≤ s → ∀ v : E, ‖v‖ ≤ r →
      |φ s (x + v) - φ s x - ⟪gradient (φ s) x, v⟫_ℝ| ≤ Cp * ‖v‖ ^ α * ‖v‖ :=
    fun s hs v hv => by
      rw [← fderiv_apply_eq_inner_gradient]
      exact abs_sub_sub_fderiv_le hCp0 hα.le (hd s hs) (hH' s hs) hv
  -- the partial derivatives at `x` form Cauchy families
  have hcauchy : ∀ i : Fin N, CauchySeq (fun s => gradient (φ s) x i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), Cp * h ^ α < ε / 4 ∧ h < r := by
      have hc : Tendsto (fun h : ℝ => Cp * h ^ α) (𝓝 0) (𝓝 0) := by
        exact (continuous_const.mul (Real.continuous_rpow_const hα.le) :
          Continuous fun h : ℝ => Cp * h ^ α).tendsto' 0 0 (by simp [Real.zero_rpow hα.ne'])
      exact nhdsWithin_le_nhds ((hc.eventually (gt_mem_nhds (by positivity))).and
        (gt_mem_nhds hr))
    obtain ⟨h, ⟨hk, hhr⟩, hh⟩ := (hsmall.and self_mem_nhdsWithin).exists
    have hh : (0 : ℝ) < h := hh
    set e : E := EuclideanSpace.single i 1
    have he : ‖h • e‖ = h := by simp [e, norm_smul, abs_of_pos hh]
    have hy1 : x + h • e ∈ closedBall x r := by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, he]; exact hhr.le
    have hy0 : x ∈ closedBall x r := mem_closedBall_self hr.le
    have hδ : 0 < ε * h / 8 := by positivity
    obtain ⟨S1, hS1⟩ := Metric.tendsto_atTop.1 (hlim _ hy1) _ hδ
    obtain ⟨S0, hS0⟩ := Metric.tendsto_atTop.1 (hlim _ hy0) _ hδ
    refine ⟨max (max S1 S0) s₀, fun m hm n hn => ?_⟩
    have hm1 : S1 ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
    have hm0 : S0 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
    have hms : s₀ ≤ m := (le_max_right _ _).trans hm
    have hn1 : S1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn0 : S0 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hns : s₀ ≤ n := (le_max_right _ _).trans hn
    have hin : ∀ s, ⟪gradient (φ s) x, h • e⟫_ℝ = h * gradient (φ s) x i := fun s => by
      rw [inner_smul_right, EuclideanSpace.inner_single_right]; simp
    have hAm := abs_le.1 (hkey m hms (h • e) (he.le.trans hhr.le))
    have hAn := abs_le.1 (hkey n hns (h • e) (he.le.trans hhr.le))
    rw [hin, he] at hAm hAn
    have hk' : Cp * h ^ α * h < ε / 4 * h := mul_lt_mul_of_pos_right hk hh
    have h1m := abs_lt.1 (by simpa [Real.dist_eq] using hS1 m hm1)
    have h1n := abs_lt.1 (by simpa [Real.dist_eq] using hS1 n hn1)
    have h0m := abs_lt.1 (by simpa [Real.dist_eq] using hS0 m hm0)
    have h0n := abs_lt.1 (by simpa [Real.dist_eq] using hS0 n hn0)
    have hlt : |h * (gradient (φ m) x i - gradient (φ n) x i)| < h * ε := by
      rw [abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hh] at hlt
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left hlt hh.le
  choose γ hγ using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  set G : E := WithLp.toLp 2 γ with hG
  have hgrad : Tendsto (fun s => gradient (φ s) x) atTop (𝓝 G) := by
    have h := ((PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).tendsto γ).comp
      (tendsto_pi_nhds.2 hγ)
    refine h.congr fun s => ?_
    simp only [Function.comp_apply]
  -- the interpolation inequality passes to the limit
  have hlimit : ∀ v : E, ‖v‖ ≤ r → |U (x + v) - U x - ⟪G, v⟫_ℝ| ≤ Cp * ‖v‖ ^ α * ‖v‖ := by
    intro v hv
    have hxv : x + v ∈ closedBall x r := by rwa [mem_closedBall_iff_norm, add_sub_cancel_left]
    have ht : Tendsto (fun s => |φ s (x + v) - φ s x - ⟪gradient (φ s) x, v⟫_ℝ|) atTop
        (𝓝 |U (x + v) - U x - ⟪G, v⟫_ℝ|) :=
      (continuous_abs.tendsto _).comp (((hlim _ hxv).sub (hlim _ (mem_closedBall_self hr.le))).sub
        (hgrad.inner tendsto_const_nhds))
    exact le_of_tendsto ht ((eventually_ge_atTop s₀).mono fun s hs => hkey s hs v hv)
  refine ⟨G, ?_, hgrad⟩
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc
  have hc0 : Tendsto (fun v : E => Cp * ‖v‖ ^ α) (𝓝 0) (𝓝 0) := by
    exact (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp continuous_norm) :
      Continuous fun v : E => Cp * ‖v‖ ^ α).tendsto' 0 0 (by simp [Real.zero_rpow hα.ne'])
  filter_upwards [hc0.eventually (gt_mem_nhds hc), closedBall_mem_nhds (0 : E) hr] with v hv hvr
  rw [mem_closedBall_zero_iff] at hvr
  rw [toDual_apply_apply, Real.norm_eq_abs]
  exact (hlimit v hvr).trans (mul_le_mul_of_nonneg_right hv.le (norm_nonneg v))

/-- A strong solution stays a strong solution when it is replaced by a function equal to it on
`Ω̄` and its right-hand side by a function equal to it a.e. in `Ω`. -/
theorem IsObliqueStrongSolution.congr_closure {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ}
    {b p : E → E} {c p0 u v f g : E → ℝ} (hΩ : MeasurableSet Ω)
    (h : IsObliqueStrongSolution Ω a b c p p0 u f) (huv : EqOn u v (closure Ω))
    (hfg : f =ᵐ[volume.restrict Ω] g) : IsObliqueStrongSolution Ω a b c p p0 v g := by
  obtain ⟨hc, Du, D2u, hW, hD, he, hB⟩ := h
  have hae : v =ᵐ[volume.restrict Ω] u := by
    filter_upwards [ae_restrict_mem hΩ] with x hx using (huv (subset_closure hx)).symm
  refine ⟨hc.congr fun x hx => (huv hx).symm, Du, D2u, fun q hq hq' =>
    PrincipalEigen.HasW2pWeakDerivs.congr_ae (hW q hq hq') hae (fun _ => ae_eq_refl _)
      (fun _ _ => ae_eq_refl _), hD, ?_, fun x hx => ?_⟩
  · filter_upwards [he, hfg, ae_restrict_mem hΩ] with x h1 h2 hx
    rw [← h2, ← h1]
    simp only [strongOp, huv (subset_closure hx)]
  · rw [← huv (frontier_subset_closure hx)]
    exact hB x hx

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
