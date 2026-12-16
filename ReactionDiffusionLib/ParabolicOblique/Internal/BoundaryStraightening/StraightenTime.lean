/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.StraightenInverse
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The straightening map: the time derivative (Lemma S, (S3))

Boundary-straightening argument, Lemma S, (S3). Off the boundary (`x¹ ≠ 0`) the map `t ↦ Φ(t, X)` is
differentiable with derivative `x¹ ∂_t EV(t, X)` (`hasDerivAt_straighten_time`), and for `θ ≥ ½`,
`0 < |x¹| ≤ 1` each component satisfies `|x¹ ∂_t E_ψ V^α| ≤ H ∫ |s|^θ |∂_s ψ|`
(`abs_mul_timeDeriv_ext_le`); this is where `θ ≥ ½` enters (`|∂_t Φ| ≤ C (x¹)^{2θ−1}`). Hence
`Φ` is Lipschitz in `t`, uniformly on `{|x¹| ≤ 1}` (`norm_straighten_sub_time_le`; on the
boundary `Φ(t, 0, y) = (0, y)` does not depend on `t`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set

variable {n : ℕ}

variable {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- The time derivative of `EV` at `X` with `x¹ ≠ 0`. -/
noncomputable def extCoeffTime (ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (X : ℝ × EuclideanSpace ℝ (Fin n)) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  ((|X.1| ^ 2)⁻¹ * scaleMollify (timeKernel ψ) V1 t |X.1| X.2,
    toEuc fun j => (|X.1| ^ 2)⁻¹ * scaleMollify (timeKernel ψ) (V' j) t |X.1| X.2)

/-- (S3) `∂_t Φ(t, X) = x¹ ∂_t EV(t, X)` for `x¹ ≠ 0`. -/
theorem hasDerivAt_straighten_time {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {X : ℝ × EuclideanSpace ℝ (Fin n)} (hX : X.1 ≠ 0) (t : ℝ) :
    HasDerivAt (fun t' => straighten ψ V1 V' t' X) (X.1 • extCoeffTime ψ V1 V' t X) t := by
  have hρ : |X.1| ≠ 0 := abs_ne_zero.2 hX
  have h1 := hasDerivAt_scaleMollify_time hV hθ hψ hψc hρ t X.2
  have h2 : HasDerivAt (fun t' => fun j => scaleMollify ψ (V' j) t' |X.1| X.2)
      (fun j => (|X.1| ^ 2)⁻¹ * scaleMollify (timeKernel ψ) (V' j) t |X.1| X.2) t :=
    hasDerivAt_pi.2 fun j => hasDerivAt_scaleMollify_time (hV' j) hθ hψ hψc hρ t X.2
  have h3 := ((EuclideanSpace.equiv (Fin n) ℝ).symm :
    (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp_hasDerivAt t h2
  have h4 := ((h1.prodMk h3).const_smul X.1).const_add X
  exact h4

/-- (S3) Each component of `x¹ ∂_t EV` is bounded by `H ∫ |s|^θ |∂_s ψ|` (`θ ≥ ½`,
`0 < |x¹| ≤ 1`). -/
theorem abs_mul_timeDeriv_ext_le {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {X : ℝ × EuclideanSpace ℝ (Fin n)} (hX : X.1 ≠ 0)
    (hX1 : |X.1| ≤ 1) (t : ℝ) :
    |X.1 * ((|X.1| ^ 2)⁻¹ * scaleMollify (timeKernel ψ) m t |X.1| X.2)| ≤
      H * ∫ q : ℝ × EuclideanSpace ℝ (Fin n), |q.1| ^ θ * |timeKernel ψ q| := by
  have h := abs_mul_timeDeriv_scaleMollify_le_of_half_le hm hθ hH hψ hψc
    (abs_pos.2 hX) hX1 t X.2
  rw [abs_mul, abs_abs] at h
  rwa [abs_mul]

/-- The time-Lipschitz constant of `Φ` near the boundary. -/
noncomputable def straightenTimeLip (ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (θ H : ℝ) : ℝ :=
  (1 + toEucNorm n) * (H * ∫ q : ℝ × EuclideanSpace ℝ (Fin n), |q.1| ^ θ * |timeKernel ψ q|)

theorem norm_straighten_timeDeriv_le {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {X : ℝ × EuclideanSpace ℝ (Fin n)}
    (hX : X.1 ≠ 0) (hX1 : |X.1| ≤ 1) (t : ℝ) :
    ‖X.1 • extCoeffTime ψ V1 V' t X‖ ≤ straightenTimeLip ψ θ H := by
  set B := H * ∫ q : ℝ × EuclideanSpace ℝ (Fin n), |q.1| ^ θ * |timeKernel ψ q|
  have hB : 0 ≤ B := mul_nonneg hH (integral_nonneg fun q =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  rw [Prod.norm_def, straightenTimeLip]
  refine max_le ?_ ?_
  · simp only [extCoeffTime, Prod.smul_fst, smul_eq_mul, Real.norm_eq_abs]
    exact (abs_mul_timeDeriv_ext_le hV hθ hH hψ hψc hX hX1 t).trans
      (le_mul_of_one_le_left hB (by linarith))
  · simp only [extCoeffTime, Prod.smul_snd, toEuc, ← map_smul]
    refine (norm_toEuc_le _).trans ?_
    have hf : ‖X.1 • fun j => (|X.1| ^ 2)⁻¹ *
        scaleMollify (timeKernel ψ) (V' j) t |X.1| X.2‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg hB).2 fun j => ?_
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      exact abs_mul_timeDeriv_ext_le (hV' j) hθ hH hψ hψc hX hX1 t
    calc toEucNorm n * _ ≤ toEucNorm n * B := mul_le_mul_of_nonneg_left hf hT
      _ ≤ (1 + toEucNorm n) * B := mul_le_mul_of_nonneg_right (by linarith) hB

/-- (S3) `Φ` is Lipschitz in `t` on `{|x¹| ≤ 1}` (`θ ≥ ½`). -/
theorem norm_straighten_sub_time_le {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {X : ℝ × EuclideanSpace ℝ (Fin n)}
    (hX1 : |X.1| ≤ 1) (t₁ t₂ : ℝ) :
    ‖straighten ψ V1 V' t₁ X - straighten ψ V1 V' t₂ X‖ ≤
      straightenTimeLip ψ θ H * |t₁ - t₂| := by
  have hθ0 : 0 < θ := by linarith
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  have hC : 0 ≤ straightenTimeLip ψ θ H := mul_nonneg (by linarith) (mul_nonneg hH
    (integral_nonneg fun q => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
  rcases eq_or_ne X.1 0 with hX | hX
  · have : ∀ t, straighten ψ V1 V' t X = X := fun t => by simp [straighten, hX]
    rw [this, this, sub_self, norm_zero]
    exact mul_nonneg hC (abs_nonneg _)
  · have hd : ∀ t, HasDerivAt (fun t' => straighten ψ V1 V' t' X)
        (X.1 • extCoeffTime ψ V1 V' t X) t := fun t =>
      hasDerivAt_straighten_time hV hV' hθ0 hψ hψc hX t
    have hlip : LipschitzWith (Real.toNNReal (straightenTimeLip ψ θ H))
        fun t' => straighten ψ V1 V' t' X := by
      refine lipschitzWith_of_nnNorm_deriv_le (fun t => (hd t).differentiableAt) fun t => ?_
      rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC]
      exact norm_straighten_timeDeriv_le hV hV' hθ hH hψ hψc hX hX1 t
    have := hlip.dist_le_mul t₁ t₂
    rwa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hC] at this

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
