/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.InverseDeriv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The inverse of a time-dependent `C^{1,1}` family: spatial properties

Let `Φ` be a time-dependent `C^{1,1}` family (`IsC11Family Φ DΦ Φt K L M H`) such that every
`Φ(t, ·)` is onto `ℝ^d`. Then `Φ(t, ·)` is a bijection, with inverse `invFam Φ t`
(`apply_invFam`, `invFam_apply`), and
* `norm_invFam_sub_le`: `invFam Φ t` is `L`-Lipschitz;
* `norm_invFam_sub_time_le`: `invFam Φ` is `L H`-Lipschitz in `t`;
* `continuous_invFam`: `(t, y) ↦ invFam Φ t y` is continuous;
* `hasFDerivAt_invFam`: `D_y invFam Φ t y = (DΦ(t, invFam Φ t y))⁻¹ =: DinvFam DΦ Φ t y`;
* `norm_DinvFam_le`: `‖DinvFam‖ ≤ L`;
* `norm_DinvFam_sub_le`: `DinvFam(t, ·)` is `L³ K`-Lipschitz;
* `continuous_DinvFam`: `(t, y) ↦ DinvFam(t, y)` is continuous;
* `antilipschitz_invFam`: `invFam Φ t` is `M`-antilipschitz.

## References

* See also L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  revised ed., CRC Press, 2015.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

open Filter Topology Set Function
open scoped NNReal

variable {d : ℕ}

/-- The inverse `Φ(t, ·)⁻¹` (a junk value if `Φ(t, ·)` is not onto). -/
noncomputable def invFam (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (y : Fin d → ℝ) :
    Fin d → ℝ :=
  invFun (Φ t) y

/-- The candidate derivative `(DΦ(t, Φ(t, ·)⁻¹ y))⁻¹` of the inverse. -/
noncomputable def DinvFam (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) (y : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (DΦ t (invFam Φ t y)).inverse

/-- `‖e₁⁻¹ − e₂⁻¹‖ ≤ ‖e₁⁻¹‖ ‖e₂ − e₁‖ ‖e₂⁻¹‖`. -/
theorem norm_symm_sub_symm_le (e₁ e₂ : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ‖(e₁.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) - (e₂.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ ≤
      ‖(e₁.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ *
        ‖(e₂ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) - (e₁ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ *
        ‖(e₂.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ := by
  have h : (e₁.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) -
      (e₂.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) =
      (e₁.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).comp
        (((e₂ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) - (e₁ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))).comp
          (e₂.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) := by
    ext1 w
    simp
  rw [h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)

namespace IsC11Family

variable {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
  (h : IsC11Family Φ DΦ Φt K L M H) (hs : ∀ t, Surjective (Φ t))
include h

theorem injective (t : ℝ) : Injective (Φ t) := (h.antilipschitz t).injective

omit h in
include hs in
theorem apply_invFam (t : ℝ) (y : Fin d → ℝ) : Φ t (invFam Φ t y) = y :=
  invFun_eq (hs t y)

theorem invFam_apply (t : ℝ) (x : Fin d → ℝ) : invFam Φ t (Φ t x) = x :=
  leftInverse_invFun (h.injective t) x

include hs in
/-- `invFam Φ t` is `L`-Lipschitz. -/
theorem norm_invFam_sub_le (t : ℝ) (y y' : Fin d → ℝ) :
    ‖invFam Φ t y - invFam Φ t y'‖ ≤ L * ‖y - y'‖ := by
  have := (h.antilipschitz t).le_mul_dist (invFam Φ t y) (invFam Φ t y')
  rwa [apply_invFam hs, apply_invFam hs, dist_eq_norm, dist_eq_norm] at this

include hs in
/-- `invFam Φ` is `L H`-Lipschitz in `t`. -/
theorem norm_invFam_sub_time_le (t t' : ℝ) (y : Fin d → ℝ) :
    ‖invFam Φ t y - invFam Φ t' y‖ ≤ L * H * |t - t'| := by
  set x := invFam Φ t y
  set x' := invFam Φ t' y
  have h1 := (h.antilipschitz t).le_mul_dist x x'
  have hx : Φ t x = Φ t' x' := by rw [apply_invFam hs, apply_invFam hs]
  rw [dist_eq_norm, dist_eq_norm, hx] at h1
  have h2 := h.lip_time t' t x'
  rw [abs_sub_comm] at h2
  calc ‖x - x'‖ ≤ L * ‖Φ t' x' - Φ t x'‖ := h1
    _ ≤ L * (H * |t - t'|) := mul_le_mul_of_nonneg_left h2 L.coe_nonneg
    _ = L * H * |t - t'| := by ring

include hs in
theorem continuous_invFam : Continuous fun z : ℝ × (Fin d → ℝ) => invFam Φ z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun z : ℝ × (Fin d → ℝ) => L * H * |z.1 - t₀| + L * ‖z.2 - y₀‖)
      (𝓝 (t₀, y₀)) (𝓝 0) := by
    have h1 : Continuous fun z : ℝ × (Fin d → ℝ) => L * H * |z.1 - t₀| + L * ‖z.2 - y₀‖ := by
      fun_prop
    simpa using h1.tendsto (t₀, y₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) hb
  calc ‖invFam Φ z.1 z.2 - invFam Φ t₀ y₀‖
      ≤ ‖invFam Φ z.1 z.2 - invFam Φ t₀ z.2‖ + ‖invFam Φ t₀ z.2 - invFam Φ t₀ y₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (h.norm_invFam_sub_time_le hs _ _ _) (h.norm_invFam_sub_le hs _ _ _)

/-- `DΦ(t, x)` as a continuous linear equivalence. -/
noncomputable def derivEquiv (t : ℝ) (x : Fin d → ℝ) : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  (LinearEquiv.ofBijective (DΦ t x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    ⟨h.injective_deriv t x, h.surjective_deriv t x⟩).toContinuousLinearEquiv

theorem coe_derivEquiv (t : ℝ) (x : Fin d → ℝ) :
    ((h.derivEquiv t x : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) =
      DΦ t x := by
  ext1 v; rfl

theorem DinvFam_eq (t : ℝ) (y : Fin d → ℝ) :
    DinvFam DΦ Φ t y = ((h.derivEquiv t (invFam Φ t y)).symm : (Fin d → ℝ) →L[ℝ] _) := by
  rw [DinvFam, ← h.coe_derivEquiv, ContinuousLinearMap.inverse_equiv]

theorem norm_derivEquiv_symm_le (t : ℝ) (x : Fin d → ℝ) :
    ‖((h.derivEquiv t x).symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg fun w => ?_
  have h1 := h.norm_le_deriv t x ((h.derivEquiv t x).symm w)
  have h2 : DΦ t x ((h.derivEquiv t x).symm w) = w := by
    rw [← h.coe_derivEquiv]; exact (h.derivEquiv t x).apply_symm_apply w
  rwa [h2] at h1

/-- `‖D_y invFam‖ ≤ L`. -/
theorem norm_DinvFam_le (t : ℝ) (y : Fin d → ℝ) : ‖DinvFam DΦ Φ t y‖ ≤ L := by
  rw [h.DinvFam_eq]; exact h.norm_derivEquiv_symm_le t _

include hs in
/-- `D_y invFam Φ t y = DinvFam DΦ Φ t y`. -/
theorem hasFDerivAt_invFam (t : ℝ) (y : Fin d → ℝ) :
    HasFDerivAt (invFam Φ t) (DinvFam DΦ Φ t y) y := by
  rw [h.DinvFam_eq]
  have hc : Continuous (invFam Φ t) :=
    (h.continuous_invFam hs).comp (continuous_const.prodMk continuous_id)
  have hf : HasFDerivAt (Φ t)
      ((h.derivEquiv t (invFam Φ t y) : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
        (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (invFam Φ t y) := by
    rw [h.coe_derivEquiv]; exact h.hasFDerivAt t _
  exact HasFDerivAt.of_local_left_inverse hc.continuousAt hf
    (Eventually.of_forall fun y' => apply_invFam hs t y')

/-- `‖DinvFam(t, y) − DinvFam(t', y')‖ ≤ L² ‖DΦ(t', x') − DΦ(t, x)‖`. -/
theorem norm_DinvFam_sub_le_deriv (t t' : ℝ) (y y' : Fin d → ℝ) :
    ‖DinvFam DΦ Φ t y - DinvFam DΦ Φ t' y'‖ ≤
      L * ‖DΦ t' (invFam Φ t' y') - DΦ t (invFam Φ t y)‖ * L := by
  rw [h.DinvFam_eq, h.DinvFam_eq]
  refine (norm_symm_sub_symm_le _ _).trans ?_
  rw [h.coe_derivEquiv, h.coe_derivEquiv]
  have h1 := h.norm_derivEquiv_symm_le t (invFam Φ t y)
  have h2 := h.norm_derivEquiv_symm_le t' (invFam Φ t' y')
  gcongr

include hs in
/-- `DinvFam(t, ·)` is `L³ K`-Lipschitz. -/
theorem norm_DinvFam_sub_le (t : ℝ) (y y' : Fin d → ℝ) :
    ‖DinvFam DΦ Φ t y - DinvFam DΦ Φ t y'‖ ≤ L * K * L * L * ‖y - y'‖ := by
  refine (h.norm_DinvFam_sub_le_deriv t t y y').trans ?_
  have h1 := (h.lipschitz_deriv t).dist_le_mul (invFam Φ t y') (invFam Φ t y)
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 := h.norm_invFam_sub_le hs t y' y
  rw [norm_sub_rev y' y] at h2
  calc (L : ℝ) * ‖DΦ t (invFam Φ t y') - DΦ t (invFam Φ t y)‖ * L
      ≤ L * (K * (L * ‖y - y'‖)) * L := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    _ = L * K * L * L * ‖y - y'‖ := by ring

include hs in
theorem continuous_DinvFam : Continuous fun z : ℝ × (Fin d → ℝ) => DinvFam DΦ Φ z.1 z.2 := by
  have hB : Continuous fun z : ℝ × (Fin d → ℝ) => DΦ z.1 (invFam Φ z.1 z.2) :=
    h.continuous_deriv.comp (continuous_fst.prodMk (h.continuous_invFam hs))
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun z : ℝ × (Fin d → ℝ) =>
      (L : ℝ) * ‖DΦ z₀.1 (invFam Φ z₀.1 z₀.2) - DΦ z.1 (invFam Φ z.1 z.2)‖ * L)
      (𝓝 z₀) (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hB.tendsto z₀))
    have h2 : Tendsto (fun z : ℝ × (Fin d → ℝ) =>
        ‖DΦ z₀.1 (invFam Φ z₀.1 z₀.2) - DΦ z.1 (invFam Φ z.1 z.2)‖) (𝓝 z₀) (𝓝 0) := by
      simpa only [norm_sub_rev] using h1
    simpa using (h2.const_mul (L : ℝ)).mul_const (L : ℝ)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun z => h.norm_DinvFam_sub_le_deriv z.1 z₀.1 z.2 z₀.2) hb

include hs in
/-- `invFam Φ t` is `M`-antilipschitz. -/
theorem antilipschitz_invFam (t : ℝ) : AntilipschitzWith M.toNNReal (invFam Φ t) := by
  refine AntilipschitzWith.of_le_mul_dist fun y y' => ?_
  have h1 := h.norm_sub_le t (invFam Φ t y) (invFam Φ t y')
  rw [apply_invFam hs, apply_invFam hs] at h1
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ h.M_nonneg]
  exact h1

end IsC11Family

end ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
