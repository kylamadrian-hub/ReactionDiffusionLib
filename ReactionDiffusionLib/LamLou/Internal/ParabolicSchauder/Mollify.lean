/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mollification of very weak solutions of the heat equation (internal)

Interior regularity for `Θ_t − dΔΘ = f` by mollification. The heat operator has constant
coefficients, so it commutes with convolution: if `Θ` is a very weak solution near `X₀`
(`IsLocVeryWeakHeat`), and `ρ_n` is a smooth mollifier supported in the ball of radius
`ε_n → 0`, then `θ_n = ρ_n ⋆ Θ` is smooth and `∂_t θ_n − dΔθ_n = ρ_n ⋆ f` near `X₀`: the
derivatives fall on the mollifier, and `Z ↦ ρ_n (X − Z)` is a test function for the very weak
identity. As `n → ∞`, `θ_n → Θ` and `ρ_n ⋆ f → f` uniformly near `X₀`, and `ρ_n ⋆ f` inherits
every Hölder bound of `f` (translation invariance of the metric).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.exists_mollified`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open MeasureTheory Metric Set Filter Function ContinuousLinearMap
open scoped ContDiff Convolution NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

namespace Mollify

theorem volume_isAddHaarMeasure_prodE : (volume : Measure (E × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure E).prod (volume : Measure ℝ)).IsAddHaarMeasure

attribute [local instance] volume_isAddHaarMeasure_prodE

/-- The heat operator `∂_t − dΔ` through the joint derivatives on `ℝ^N × ℝ`. -/
def heatOp (d : ℝ) (φ : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  fderiv ℝ φ X (0, 1) -
    d * ∑ i, fderiv ℝ (fderiv ℝ φ) X (EuclideanSpace.single i 1, 0)
      (EuclideanSpace.single i 1, 0)

theorem support_heatAdj_subset (d : ℝ) (φ : E × ℝ → ℝ) :
    support (heatAdj d φ) ⊆ tsupport φ := by
  intro X hX
  by_contra hn
  have h1 : fderiv ℝ φ X = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_fderiv_subset ℝ h)
  have h2 : fderiv ℝ (fderiv ℝ φ) X = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hn (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
  exact hX (by simp [heatAdj, h1, h2])

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_fderiv_apply {φ : F → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : F) :
    ContDiff ℝ ∞ (fun X => fderiv ℝ φ X v) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_fderiv_apply {φ : F → ℝ} (hφ : ContDiff ℝ ∞ φ) (v w X : F) :
    fderiv ℝ (fun Y => fderiv ℝ φ Y v) X w = fderiv ℝ (fderiv ℝ φ) X w v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) X :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) X
  rw [fderiv_clm_apply h1 (differentiableAt_const v)]
  simp

theorem hasCompactSupport_fderiv_apply {φ : F → ℝ} (h : HasCompactSupport φ) (v : F) :
    HasCompactSupport (fun X => fderiv ℝ φ X v) :=
  (h.fderiv ℝ).comp_left (g := fun L : F →L[ℝ] ℝ => L v) (by simp)

theorem contDiff_fderiv_fderiv_apply {φ : F → ℝ} (hφ : ContDiff ℝ ∞ φ) (v w : F) :
    ContDiff ℝ ∞ (fun X => fderiv ℝ (fderiv ℝ φ) X w v) := by
  simpa only [fderiv_fderiv_apply hφ] using contDiff_fderiv_apply (contDiff_fderiv_apply hφ v) w

theorem hasCompactSupport_fderiv_fderiv_apply {φ : F → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : HasCompactSupport φ) (v w : F) :
    HasCompactSupport (fun X => fderiv ℝ (fderiv ℝ φ) X w v) := by
  simpa only [fderiv_fderiv_apply hφ] using
    hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply h v) w

/-- Derivative of a reflected function `Z ↦ k (X − Z)`. -/
theorem fderiv_comp_const_sub {k : F → ℝ} (hk : Differentiable ℝ k) (X Z w : F) :
    fderiv ℝ (fun Z => k (X - Z)) Z w = -fderiv ℝ k (X - Z) w := by
  have h : HasFDerivAt (fun Z => k (X - Z))
      ((fderiv ℝ k (X - Z)).comp (-ContinuousLinearMap.id ℝ F)) Z :=
    (hk (X - Z)).hasFDerivAt.comp Z ((hasFDerivAt_id Z).const_sub X)
  rw [h.fderiv]
  simp

theorem fderiv_neg_comp_const_sub {k : F → ℝ} (hk : Differentiable ℝ k) (X Z w : F) :
    fderiv ℝ (fun Z => -k (X - Z)) Z w = fderiv ℝ k (X - Z) w := by
  have h : HasFDerivAt (fun Z => -k (X - Z))
      (-(fderiv ℝ k (X - Z)).comp (-ContinuousLinearMap.id ℝ F)) Z :=
    ((hk (X - Z)).hasFDerivAt.comp Z ((hasFDerivAt_id Z).const_sub X)).neg
  rw [h.fderiv]
  simp

end Calculus

/-- The time derivative of a slice is the joint derivative along `(0, 1)`. -/
theorem deriv_slice_time {θ : E × ℝ → ℝ} (hθ : Differentiable ℝ θ) (x : E) (t : ℝ) :
    deriv (fun s => θ (x, s)) t = fderiv ℝ θ (x, t) (0, 1) := by
  have h : HasFDerivAt (fun s => θ (x, s)) ((fderiv ℝ θ (x, t)).comp (inr ℝ E ℝ)) t :=
    (hθ (x, t)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)
  rw [h.hasDerivAt.deriv]
  simp

/-- The spatial derivative of a slice is the joint derivative along `(e, 0)`. -/
theorem fderiv_slice_space {k : E × ℝ → ℝ} (hk : Differentiable ℝ k) (y : E) (t : ℝ) (e : E) :
    fderiv ℝ (fun y => k (y, t)) y e = fderiv ℝ k (y, t) (e, 0) := by
  have h : HasFDerivAt (fun y => k (y, t)) ((fderiv ℝ k (y, t)).comp (inl ℝ E ℝ)) y :=
    (hk (y, t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)
  rw [h.fderiv]
  simp

/-- The spatial Hessian of a slice is the joint Hessian along `(e, 0)`. -/
theorem hessian_slice {θ : E × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (x : E) (t : ℝ) (e : E) :
    fderiv ℝ (fderiv ℝ (fun y => θ (y, t))) x e e = fderiv ℝ (fderiv ℝ θ) (x, t) (e, 0) (e, 0) := by
  have hs : ContDiff ℝ ∞ (fun y => θ (y, t)) := hθ.comp (contDiff_id.prodMk contDiff_const)
  have hd : Differentiable ℝ θ := hθ.differentiable (by simp)
  rw [← fderiv_fderiv_apply hs]
  have h1 : (fun y => fderiv ℝ (fun y => θ (y, t)) y e) =
      fun y => (fun Y => fderiv ℝ θ Y (e, 0)) (y, t) :=
    funext fun y => fderiv_slice_space hd y t e
  rw [h1, fderiv_slice_space ((contDiff_fderiv_apply hθ _).differentiable (by simp)),
    fderiv_fderiv_apply hθ]

/-- The slice form of `∂_t − dΔ` agrees with `heatOp`. -/
theorem slice_eq_heatOp {θ : E × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (d : ℝ) (X : E × ℝ) :
    deriv (fun s => θ (X.1, s)) X.2 - d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = heatOp d θ X := by
  obtain ⟨x, t⟩ := X
  simp only [deriv_slice_time (hθ.differentiable (by simp)), hessian_slice hθ, heatOp]

/-- `heatAdj` of the reflected translate `Z ↦ ψ (X − Z)` is `heatOp ψ` at `X − Z`. -/
theorem heatAdj_reflect {ψ : E × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (d : ℝ) (X Z : E × ℝ) :
    heatAdj d (fun Z => ψ (X - Z)) Z = heatOp d ψ (X - Z) := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hr : ContDiff ℝ ∞ (fun Z => ψ (X - Z)) := hψ.comp (contDiff_const.sub contDiff_id)
  have h2 : ∀ v w, fderiv ℝ (fderiv ℝ (fun Z => ψ (X - Z))) Z w v =
      fderiv ℝ (fderiv ℝ ψ) (X - Z) w v := by
    intro v w
    rw [← fderiv_fderiv_apply hr]
    have hk : Differentiable ℝ (fun W => fderiv ℝ ψ W v) :=
      (contDiff_fderiv_apply hψ v).differentiable (by simp)
    have h3 : (fun Y => fderiv ℝ (fun Z => ψ (X - Z)) Y v) =
        fun Y => -fderiv ℝ ψ (X - Y) v :=
      funext fun Y => fderiv_comp_const_sub hψd X Y v
    have h4 := fderiv_neg_comp_const_sub hk X Z w
    beta_reduce at h4
    rw [h3, h4, fderiv_fderiv_apply hψ]
  simp only [heatAdj, heatOp, h2, fderiv_comp_const_sub hψd]
  ring

section Convolution

theorem lsmul_flip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
  ext
  simp

theorem conv_comm (ρ g : E × ℝ → ℝ) :
    ρ ⋆[lsmul ℝ ℝ, volume] g = g ⋆[lsmul ℝ ℝ, volume] ρ := by
  rw [← convolution_flip, lsmul_flip]

theorem conv_apply (g k : E × ℝ → ℝ) (X : E × ℝ) :
    (g ⋆[lsmul ℝ ℝ, volume] k) X = ∫ t, g t * k (X - t) := by
  simp [convolution_def]

theorem integrable_conv {g k : E × ℝ → ℝ} (hg : LocallyIntegrable g) (hk : Continuous k)
    (hkc : HasCompactSupport k) (X : E × ℝ) : Integrable (fun t => g t * k (X - t)) := by
  simpa [ConvolutionExistsAt] using hkc.convolutionExists_right (lsmul ℝ ℝ) hg hk X

theorem fderiv_conv_apply {g ψ : E × ℝ → ℝ} (hg : LocallyIntegrable g) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (v X : E × ℝ) :
    fderiv ℝ (g ⋆[lsmul ℝ ℝ, volume] ψ) X v =
      (g ⋆[lsmul ℝ ℝ, volume] fun Y => fderiv ℝ ψ Y v) X := by
  rw [(hψc.hasFDerivAt_convolution_right _ hg (hψ.of_le (by simp)) X).fderiv,
    convolution_precompR_apply _ hg (hψc.fderiv ℝ) (hψ.continuous_fderiv (by simp))]

theorem fderiv_fderiv_conv_apply {g ψ : E × ℝ → ℝ} (hg : LocallyIntegrable g)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (v w X : E × ℝ) :
    fderiv ℝ (fderiv ℝ (g ⋆[lsmul ℝ ℝ, volume] ψ)) X w v =
      (g ⋆[lsmul ℝ ℝ, volume] fun Y => fderiv ℝ (fderiv ℝ ψ) Y w v) X := by
  have hθ : ContDiff ℝ ∞ (g ⋆[lsmul ℝ ℝ, volume] ψ) :=
    hψc.contDiff_convolution_right _ hg hψ
  rw [← fderiv_fderiv_apply hθ]
  have h1 : (fun Y => fderiv ℝ (g ⋆[lsmul ℝ ℝ, volume] ψ) Y v) =
      g ⋆[lsmul ℝ ℝ, volume] fun Y => fderiv ℝ ψ Y v :=
    funext fun Y => fderiv_conv_apply hg hψ hψc v Y
  rw [h1, fderiv_conv_apply hg (contDiff_fderiv_apply hψ v)
    (hasCompactSupport_fderiv_apply hψc v)]
  simp_rw [fderiv_fderiv_apply hψ]

/-- Constant coefficients: `heatOp` of `g ⋆ ψ` is `g ⋆ heatOp ψ`. -/
theorem heatOp_conv {g ψ : E × ℝ → ℝ} (hg : LocallyIntegrable g) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (d : ℝ) (X : E × ℝ) :
    heatOp d (g ⋆[lsmul ℝ ℝ, volume] ψ) X = ∫ t, g t * heatOp d ψ (X - t) := by
  have hb : ∀ i : Fin N, Integrable (fun t => g t * fderiv ℝ (fderiv ℝ ψ) (X - t)
      (EuclideanSpace.single i 1, 0) (EuclideanSpace.single i 1, 0)) := fun i =>
    integrable_conv hg (contDiff_fderiv_fderiv_apply hψ _ _).continuous
      (hasCompactSupport_fderiv_fderiv_apply hψ hψc _ _) X
  have ha : Integrable (fun t => g t * fderiv ℝ ψ (X - t) (0, 1)) :=
    integrable_conv hg (contDiff_fderiv_apply hψ _).continuous
      (hasCompactSupport_fderiv_apply hψc _) X
  simp only [heatOp, fderiv_conv_apply hg hψ hψc, fderiv_fderiv_conv_apply hg hψ hψc,
    conv_apply]
  rw [← integral_finsetSum _ fun i _ => hb i, ← integral_const_mul,
    ← integral_sub ha ((integrable_finsetSum _ fun i _ => hb i).const_mul d)]
  congr 1
  ext t
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Convolution

/-- From a uniform bound on distances to the Hölder condition. -/
theorem holderOnWith_of_dist_le {F : E × ℝ → ℝ} {K α : ℝ≥0} {s : Set (E × ℝ)}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (F x) (F y) ≤ K * dist x y ^ (α : ℝ)) :
    HolderOnWith K α F s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- Mollification preserves Hölder bounds. -/
theorem holderOnWith_conv {ρ g f : E × ℝ → ℝ} {ε : ℝ} (hρs : support ρ ⊆ ball 0 ε)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) (hρc : Continuous ρ)
    (hρcs : HasCompactSupport ρ) (hg : LocallyIntegrable g) {s T : Set (E × ℝ)}
    (hT : ∀ X ∈ s, ∀ Z ∈ ball (0 : E × ℝ) ε, X - Z ∈ T) (heq : EqOn g f T) {K α : ℝ≥0}
    (hf : HolderOnWith K α f T) : HolderOnWith K α (ρ ⋆[lsmul ℝ ℝ, volume] g) s := by
  have hρi : Integrable ρ := integrable_of_integral_eq_one hρ1
  have hint : ∀ X, Integrable (fun t => ρ t * g (X - t)) := fun X => by
    simpa [ConvolutionExistsAt] using hρcs.convolutionExists_left (lsmul ℝ ℝ) hρc hg X
  refine holderOnWith_of_dist_le fun X hX Y hY => ?_
  rw [conv_apply, conv_apply, dist_eq_norm, ← integral_sub (hint X) (hint Y)]
  calc ‖∫ t, (ρ t * g (X - t) - ρ t * g (Y - t))‖
      ≤ ∫ t, ρ t * (K * dist X Y ^ (α : ℝ)) := by
        refine norm_integral_le_of_norm_le (hρi.mul_const _) (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ ball (0 : E × ℝ) ε
        · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hρ0 t), heq (hT X hX t ht),
            heq (hT Y hY t ht), ← dist_eq_norm]
          refine mul_le_mul_of_nonneg_left ?_ (hρ0 t)
          have := hf.dist_le (hT X hX t ht) (hT Y hY t ht)
          rwa [dist_sub_right] at this
        · have : ρ t = 0 := notMem_support.1 fun h => ht (hρs h)
          simp [this]
    _ = K * dist X Y ^ (α : ℝ) := by rw [integral_mul_const, hρ1, one_mul]

/-- Mollifiers with shrinking supports converge uniformly on sets well inside the region of
continuity. -/
theorem tendstoUniformlyOn_conv {ρ : ℕ → E × ℝ → ℝ} {ε : ℕ → ℝ}
    (hρs : ∀ n, support (ρ n) ⊆ ball 0 (ε n)) (hρ0 : ∀ n x, 0 ≤ ρ n x)
    (hρ1 : ∀ n, ∫ x, ρ n x = 1) (hε : ∀ η > 0, ∀ᶠ n in atTop, ε n < η)
    {Θ g : E × ℝ → ℝ} {K s : Set (E × ℝ)} (hK : IsCompact K) (hΘ : ContinuousOn Θ K)
    (hg : AEStronglyMeasurable g) (heq : EqOn g Θ K)
    (hsK : ∀ n, ∀ X ∈ s, ball X (ε n) ⊆ K) (hs : s ⊆ K) :
    TendstoUniformlyOn (fun n => ρ n ⋆[lsmul ℝ ℝ, volume] g) Θ atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hΘ) (δ / 2) (half_pos hδ)
  filter_upwards [hε η hη] with n hn X hX
  rw [dist_comm]
  refine lt_of_le_of_lt (dist_convolution_le (half_pos hδ).le (hρs n) (hρ0 n) (hρ1 n) hg
    fun Y hY => ?_) (half_lt_self hδ)
  rw [heq (hsK n X hX hY)]
  exact (hu Y (hsK n X hX hY) X (hs hX) ((mem_ball.1 hY).trans hn)).le

end Mollify

attribute [local instance] Mollify.volume_isAddHaarMeasure_prodE

open Mollify in
/-- **Mollification of a very weak solution.** If `Θ` and `f` are continuous on the open set
`U` and `Θ` is a very weak solution of `Θ_t − dΔΘ = f` near every point of `U`, then near every
`X₀ ∈ U` there are smooth `θ n` with `∂_t θ n − dΔ θ n = F n` on `B(X₀, 2r)`, `θ n → Θ` and
`F n → f` uniformly on `B(X₀, 2r)`, and every Hölder bound of `f` on `B(X₀, 4r)` holds for all
`F n` on `B(X₀, 2r)`. -/
theorem exists_mollified {U : Set (E × ℝ)} (hU : IsOpen U) {d : ℝ} {Θ f : E × ℝ → ℝ}
    (hΘ : ContinuousOn Θ U) (hf : ContinuousOn f U) (hvw : IsLocVeryWeakHeat d U Θ f)
    {X₀ : E × ℝ} (hX₀ : X₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball X₀ (4 * r) ⊆ U ∧ ∃ θ F : ℕ → E × ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (θ n)) ∧
      (∀ n, ∀ X ∈ Metric.ball X₀ (2 * r), deriv (fun s => θ n (X.1, s)) X.2 -
        d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => θ n (y, X.2))) X.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = F n X) ∧
      TendstoUniformlyOn θ Θ Filter.atTop (Metric.ball X₀ (2 * r)) ∧
      TendstoUniformlyOn F f Filter.atTop (Metric.ball X₀ (2 * r)) ∧
      ∀ (K α : NNReal), HolderOnWith K α f (Metric.ball X₀ (4 * r)) →
        ∀ n, HolderOnWith K α (F n) (Metric.ball X₀ (2 * r)) := by
  -- openness of `U` is not needed: the ball comes from `hvw`
  have _ := hU
  obtain ⟨r₀, hr₀, hr₀U, hweak⟩ := hvw X₀ hX₀
  set r := r₀ / 8 with hr_def
  have hr : 0 < r := by positivity
  set B := closedBall X₀ (4 * r) with hB
  have hBr₀ : B ⊆ ball X₀ r₀ := closedBall_subset_ball (by linarith)
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBU : B ⊆ U := hBr₀.trans hr₀U
  refine ⟨r, hr, ball_subset_closedBall.trans hBU, ?_⟩
  -- the mollifiers
  set ε : ℕ → ℝ := fun n => r / (n + 2) with hε_def
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεr : ∀ n, ε n < r := fun n => by
    have h1 : (1 : ℝ) < n + 2 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    rw [hε_def, div_lt_iff₀ (by positivity)]
    nlinarith
  have hεlim : ∀ η > 0, ∀ᶠ n in atTop, ε n < η := by
    intro η hη
    obtain ⟨M, hM⟩ := exists_nat_gt (r / η)
    filter_upwards [eventually_ge_atTop M] with n hn
    have h1 : r < n * η := (div_lt_iff₀ hη).1 (hM.trans_le (by exact_mod_cast hn))
    rw [hε_def, div_lt_iff₀ (by positivity)]
    nlinarith
  let b : ℕ → ContDiffBump (0 : E × ℝ) := fun n =>
    ⟨ε n / 2, ε n, half_pos (hε n), half_lt_self (hε n)⟩
  set ρ : ℕ → E × ℝ → ℝ := fun n => (b n).normed volume with hρ_def
  have hρd : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n => (b n).contDiff_normed
  have hρcs : ∀ n, HasCompactSupport (ρ n) := fun n => (b n).hasCompactSupport_normed
  have hρs : ∀ n, support (ρ n) = ball 0 (ε n) := fun n => (b n).support_normed_eq
  have hρ0 : ∀ n x, 0 ≤ ρ n x := fun n x => (b n).nonneg_normed x
  have hρ1 : ∀ n, ∫ x, ρ n x = 1 := fun n => (b n).integral_normed
  -- the truncated data
  set g := B.indicator Θ with hg_def
  set fg := B.indicator f with hfg_def
  have hgi : Integrable g :=
    (integrable_indicator_iff measurableSet_closedBall).2 ((hΘ.mono hBU).integrableOn_compact hBc)
  have hfgi : Integrable fg :=
    (integrable_indicator_iff measurableSet_closedBall).2 ((hf.mono hBU).integrableOn_compact hBc)
  -- geometry
  have hball : ∀ n, ∀ X ∈ ball X₀ (2 * r), closedBall X (ε n) ⊆ ball X₀ (3 * r) :=
    fun n X hX Y hY => by
      rw [mem_ball] at hX ⊢
      rw [mem_closedBall] at hY
      linarith [dist_triangle Y X X₀, hεr n]
  have h3B : ball X₀ (3 * r) ⊆ B := (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  refine ⟨fun n => ρ n ⋆[lsmul ℝ ℝ, volume] g, fun n => ρ n ⋆[lsmul ℝ ℝ, volume] fg,
    fun n => (hρcs n).contDiff_convolution_left _ (hρd n) hgi.locallyIntegrable, ?_, ?_, ?_, ?_⟩
  · -- the equation
    intro n X hX
    rw [slice_eq_heatOp ((hρcs n).contDiff_convolution_left _ (hρd n) hgi.locallyIntegrable),
      conv_comm, heatOp_conv hgi.locallyIntegrable (hρd n) (hρcs n)]
    change _ = (ρ n ⋆[lsmul ℝ ℝ, volume] fg) X
    rw [conv_comm, conv_apply]
    set φ : E × ℝ → ℝ := fun Z => ρ n (X - Z) with hφ_def
    have hφs : ∀ Z, φ Z ≠ 0 → Z ∈ closedBall X (ε n) := fun Z hZ => by
      have h1 : X - Z ∈ ball (0 : E × ℝ) (ε n) := hρs n ▸ hZ
      rw [mem_ball_zero_iff] at h1
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact h1.le
    have hφt : tsupport φ ⊆ closedBall X (ε n) :=
      closure_minimal (fun Z hZ => hφs Z hZ) isClosed_closedBall
    have hφd : ContDiff ℝ ∞ φ := (hρd n).comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport φ :=
      HasCompactSupport.intro (isCompact_closedBall X (ε n)) fun Z hZ => by
        by_contra h
        exact hZ (hφs Z h)
    have hsub : closedBall X (ε n) ⊆ B := (hball n X hX).trans h3B
    have hw := hweak φ hφd hφc (hφt.trans (hsub.trans hBr₀))
    calc ∫ t, g t * heatOp d (ρ n) (X - t) = ∫ t, Θ t * heatAdj d φ t := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp only [hφ_def, heatAdj_reflect (hρd n)]
          by_cases h0 : heatOp d (ρ n) (X - t) = 0
          · simp [h0]
          · have ht : t ∈ tsupport φ := by
              refine support_heatAdj_subset d φ ?_
              rw [mem_support, hφ_def, heatAdj_reflect (hρd n)]
              exact h0
            rw [hg_def, indicator_of_mem (hsub (hφt ht))]
      _ = ∫ t, f t * φ t := hw
      _ = ∫ t, fg t * ρ n (X - t) := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          by_cases h0 : φ t = 0
          · simp only [hφ_def] at h0
            simp [hφ_def, h0]
          · change f t * φ t = B.indicator f t * ρ n (X - t)
            rw [indicator_of_mem (hsub (hφs t h0))]
  · exact tendstoUniformlyOn_conv (fun n => (hρs n).le) hρ0 hρ1 hεlim hBc (hΘ.mono hBU)
      hgi.aestronglyMeasurable (fun Y hY => indicator_of_mem hY Θ)
      (fun n X hX => ball_subset_closedBall.trans ((hball n X hX).trans h3B))
      (ball_subset_ball (by linarith) |>.trans ball_subset_closedBall)
  · exact tendstoUniformlyOn_conv (fun n => (hρs n).le) hρ0 hρ1 hεlim hBc (hf.mono hBU)
      hfgi.aestronglyMeasurable (fun Y hY => indicator_of_mem hY f)
      (fun n X hX => ball_subset_closedBall.trans ((hball n X hX).trans h3B))
      (ball_subset_ball (by linarith) |>.trans ball_subset_closedBall)
  · intro K α hK n
    refine holderOnWith_conv (hρs n).le (hρ0 n) (hρ1 n) (hρd n).continuous (hρcs n)
      hfgi.locallyIntegrable (T := ball X₀ (4 * r)) (fun X hX Z hZ => ?_)
      (fun Y hY => indicator_of_mem (ball_subset_closedBall hY) f) hK
    rw [mem_ball] at hX ⊢
    rw [mem_ball_zero_iff] at hZ
    have : dist (X - Z) X = ‖Z‖ := by rw [dist_eq_norm]; simp
    linarith [dist_triangle (X - Z) X X₀, hεr n]

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
