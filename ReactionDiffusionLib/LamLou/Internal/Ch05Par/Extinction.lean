/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Convergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Extinction when `μ_1 ≥ 0` (Lam–Lou, Theorem 5.2.2(1))

Let `μ_1 ≥ 0` be an eigenvalue of `Lψ = −aⁱʲDᵢⱼψ − bⁱDᵢψ − mψ = μ_1 ψ`, `Bψ = 0`, with a
classical eigenfunction `ψ > 0` on `Ω̄`. Then every classical solution `u` of the logistic
problem with nonnegative initial data tends to `0` uniformly on `Ω̄`. The supersolution is
`φ(t) ψ(x)` with `φ(t) = A / (1 + κAρ(t))`, `κ = min g · min ψ`, `ρ(t) = √(1 + t²) − 1`
(so that `φ ∈ C¹(ℝ)`, `φ' = −κρ'φ² ≥ −κφ²` and `φ(t) → 0`; the decay is algebraic, which is
needed when `μ_1 = 0`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.tendstoUniformlyOn_zero_of_eigenfunction`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Filter Set Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `ρ(t) = √(1 + t²) − 1` has derivative `t / √(1 + t²)`. -/
theorem hasDerivAt_sqrt_one_add_sq_sub_one (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2) - 1) (t / Real.sqrt (1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).const_add 1
  have h2 := (h1.sqrt (by positivity)).sub_const 1
  convert h2 using 1
  have : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- `t ≤ √(1 + t²)`. -/
theorem le_sqrt_one_add_sq (t : ℝ) : t ≤ Real.sqrt (1 + t ^ 2) :=
  (le_abs_self t).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith))

/-- The decaying profile `φ(t) = A (1 + κA(√(1 + t²) − 1))⁻¹` and its derivative. -/
theorem hasDerivAt_extinction_profile {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => A * (1 + κ * A * (Real.sqrt (1 + t ^ 2) - 1))⁻¹)
      (-(κ * (t / Real.sqrt (1 + t ^ 2))) *
        (A * (1 + κ * A * (Real.sqrt (1 + t ^ 2) - 1))⁻¹) ^ 2) t := by
  have hρ := hasDerivAt_sqrt_one_add_sq_sub_one t
  have hs : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t])
  have hD : 0 < 1 + κ * A * (Real.sqrt (1 + t ^ 2) - 1) := by
    have := mul_nonneg (mul_nonneg hκ hA) (sub_nonneg.2 hs)
    linarith
  have h := (HasDerivAt.inv ((hρ.const_mul (κ * A)).const_add 1) hD.ne').const_mul A
  convert h using 1
  field_simp

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {p0 m g : E → ℝ}

/-- **Extinction**: if `μ_1 ≥ 0` has a classical eigenfunction `ψ > 0` on `Ω̄`, every classical
supersolution of the logistic problem on `Ω̄ × [0, ∞)` with nonnegative initial data, which is
nonnegative, tends to `0` uniformly on `Ω̄`; in particular every nonnegative solution does. -/
theorem tendstoUniformlyOn_zero_of_eigenfunction
    (hset : IsObliqueEllipticSetting Ω a b (fun _ => 0) p p0)
    (hm : ContinuousOn m (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x) {μ1 : ℝ} (hμ1 : 0 ≤ μ1) {ψ : E → ℝ}
    (hψ : IsObliqueClassicalSolution Ω a b m p p0 μ1 ψ) (hψ_pos : ∀ x ∈ closure Ω, 0 < ψ x)
    {u : E × ℝ → ℝ} (hu_c : ContinuousOn u (closure Ω ×ˢ Ici 0))
    (hu : ∀ T : ℝ, 0 < T →
      IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
        (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) u ∧
      IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
        (fun X => p0 X.1) (fun _ => 0) u ∧
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
        (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) u ∧
      IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
        (fun X => p0 X.1) (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, 0 ≤ u (x, 0)) :
    TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop (closure Ω) := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hset.1).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩc : IsCompact (closure Ω) := hΩb.isBounded.isCompact_closure
  have hψc : ContinuousOn ψ (closure Ω) := hψ.2.1
  obtain ⟨ψ₀, hψ₀, hψ₀le⟩ := exists_pos_le_of_continuousOn hΩc hψc hψ_pos
  obtain ⟨Ψ, hΨ, hΨle⟩ := exists_pos_ge_of_continuousOn hΩc hψc
  obtain ⟨g₀, hg₀, hg₀le⟩ := exists_pos_le_of_continuousOn hΩc hg hg_pos
  set κ := g₀ * ψ₀ with hκdef
  have hκ : 0 < κ := mul_pos hg₀ hψ₀
  have hgψ : ∀ x ∈ closure Ω, κ ≤ g x * ψ x := fun x hx =>
    mul_le_mul (hg₀le x hx) (hψ₀le x hx) hψ₀.le (hg_pos x hx).le
  have hu0c : ContinuousOn (fun x => u (x, 0)) (closure Ω) :=
    hu_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
      ⟨hx, mem_Ici.2 le_rfl⟩
  obtain ⟨M₀, hM₀, hM₀le⟩ := exists_pos_ge_of_continuousOn hΩc hu0c
  set A := M₀ / ψ₀ with hAdef
  have hA : 0 < A := div_pos hM₀ hψ₀
  have hAψ₀ : A * ψ₀ = M₀ := by rw [hAdef]; field_simp
  have hcIcc : ∀ T : ℝ, ContinuousOn u (closure Ω ×ˢ Icc 0 T) := fun T =>
    hu_c.mono (prod_mono subset_rfl Icc_subset_Ici_self)
  set D : ℝ → ℝ := fun t => 1 + κ * A * (Real.sqrt (1 + t ^ 2) - 1) with hDdef
  have hD1 : ∀ t, 1 ≤ D t := fun t => by
    have hs : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t])
    have := mul_nonneg (mul_nonneg hκ.le hA.le) (sub_nonneg.2 hs)
    simp only [hDdef]
    linarith
  set φ : ℝ → ℝ := fun t => A * (D t)⁻¹ with hφdef
  have hφ1 : ContDiff ℝ 1 φ := by
    refine contDiff_const.mul (ContDiff.inv ?_ fun t => (lt_of_lt_of_le one_pos (hD1 t)).ne')
    refine contDiff_const.add (contDiff_const.mul (ContDiff.sub ?_ contDiff_const))
    exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity
  have hφ0 : ∀ t, 0 ≤ φ t := fun t =>
    mul_nonneg hA.le (inv_nonneg.2 (zero_le_one.trans (hD1 t)))
  have hup : ∀ T : ℝ, 0 < T → ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ φ X.2 * ψ X.1 := by
    intro T hT
    obtain ⟨-, -, hsub, hsubB⟩ := hu T hT
    have hB := isParabolicClassicalBoundary_sep hΩo hψ hφ1.continuous (Ioc 0 T)
    have hBc := (isParabolicClassicalBoundary_sep hΩo hψ hφ1.continuous (Icc 0 T)).1.1
    refine le_of_logistic hset hm hg hT.le (hcIcc T) hBc hsub hsubB ?_ hB.2 ?_
    · refine isParabolicClassicalSupersolution_sep hΩo hψ hφ1 fun x hx t _ => ?_
      have hxc := subset_closure hx
      rw [(hasDerivAt_extinction_profile hA.le hκ.le t).deriv]
      set r := t / Real.sqrt (1 + t ^ 2) with hrdef
      have hr : r ≤ 1 := by
        have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
        rw [hrdef, div_le_one hs]
        exact le_sqrt_one_add_sq t
      change -(κ * r) * φ t ^ 2 * ψ x + φ t * ((μ1 + m x) * ψ x) ≥
        φ t * ψ x * (m x - g x * (φ t * ψ x))
      have key : -(κ * r) * φ t ^ 2 * ψ x + φ t * ((μ1 + m x) * ψ x) -
          φ t * ψ x * (m x - g x * (φ t * ψ x)) =
          ψ x * (φ t ^ 2 * (g x * ψ x - κ * r) + μ1 * φ t) := by ring
      have h1 : 0 ≤ g x * ψ x - κ * r := by nlinarith [hgψ x hxc]
      have h2 : 0 ≤ ψ x * (φ t ^ 2 * (g x * ψ x - κ * r) + μ1 * φ t) :=
        mul_nonneg (hψ_pos x hxc).le
          (add_nonneg (mul_nonneg (sq_nonneg _) h1) (mul_nonneg hμ1 (hφ0 t)))
      linarith
    · intro x hx
      have hxc := subset_closure hx
      change u (x, 0) ≤ φ 0 * ψ x
      have hφ00 : φ 0 = A := by simp [hφdef, hDdef]
      rw [hφ00]
      have h1 := mul_le_mul_of_nonneg_left (hψ₀le x hxc) hA.le
      linarith [hM₀le x hxc]
  have hnn : ∀ T : ℝ, 0 < T → ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u X := fun T hT =>
    nonneg_of_logistic hset hm hg hT.le (hcIcc T) (hu T hT).1 (hu T hT).2.1 h0
  -- `φ(t) → 0`
  have hDtop : Tendsto D atTop atTop := by
    have hlin : Tendsto (fun t : ℝ => 1 + κ * A * (t - 1)) atTop atTop := by
      have : Tendsto (fun t : ℝ => κ * A * (t - 1)) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop
          (mul_pos hκ hA) |>.congr fun t => by simp [sub_eq_add_neg]
      exact tendsto_atTop_add_const_left _ 1 this
    refine tendsto_atTop_mono (fun t => ?_) hlin
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right (le_sqrt_one_add_sq t) 1)
      (mul_nonneg hκ.le hA.le)
    simp only [hDdef]
    linarith
  have hφlim : Tendsto (fun t => Ψ * φ t) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hDtop).const_mul (Ψ * A)
    simp only [mul_zero] at h
    refine h.congr fun t => ?_
    simp only [hφdef, Function.comp]
    ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [hφlim.eventually (gt_mem_nhds hη), eventually_gt_atTop (0 : ℝ)] with t ht ht0
  intro x hx
  have hU := hup t ht0 (x, t) ⟨hx, ht0.le, le_rfl⟩
  have hN := hnn t ht0 (x, t) ⟨hx, ht0.le, le_rfl⟩
  have h1 : φ t * ψ x ≤ Ψ * φ t := by
    rw [mul_comm Ψ]
    exact mul_le_mul_of_nonneg_left (hΨle x hx) (hφ0 t)
  simp only at hU hN
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hN]
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
