/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenCoord
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.GlobalExtensionFamily

/-!
# The straightening map as a global time-dependent `C^{1,1}` family, uniformly in the base point

The boundary-straightening map, prepared for the time-dependent change of variables. Fix boundary
coefficients `V¹, V′_j ∈ M_θ(K, L, H)` with `θ ≥ ½` and `1 + V¹ ≥ c > 0`, and a `C²` probability
kernel `ψ`. For a base point `(t₀, y₀)` let `x₀ = e⁻¹(0, y₀)` and `A₀ = D_xΦ(t₀, x₀)
= e⁻¹(I + V(t₀, y₀) e₁ᵀ) e`. Freeze the time outside `[t₀ − τ, t₀ + τ]` (`straightenCl`) and
modify the map outside the ball `B(x₀, r)` into the affine map `x₀ + A₀(x − x₀)`
(`straightenGlob`, built from `ChangeOfVariables.globalExt`).

This file contains the definitions, `IsC11Family.mono`, the bound `‖(I + v e₁ᵀ)⁻¹‖ ≤ 1 + K/c`
(`norm_le_boundaryJac`), and the fact that `Φ̃` preserves the sign of the normal coordinate,
`0 < Φ̃(t, x) 0 ↔ 0 < x 0`, for every `r` and `τ` (`straightenGlob_zero_pos_iff`). The
`IsC11Family` property with constants independent of `(t₀, y₀)` and the agreement with the
straightening map are proved in `StraightenUnif`.

The localisation in time uses short cylinders: `A₀` depends on `t₀`, and
`‖V(t) − V(t₀)‖ ≤ H|t − t₀|^θ` is absorbed into the smallness `ε` of `‖D_xΦ − A₀‖` on the
cylinder.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, §8.3 (domains of class `C^k`; flattening of the
  boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Metric ChangeOfVariables
open scoped NNReal

variable {n : ℕ}

section Mono

variable {d : ℕ} {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}

/-- Monotonicity of `IsC11Family` in its constants. -/
theorem _root_.ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables.IsC11Family.mono
    {K L K' L' : ℝ≥0} {M H M' H' : ℝ} (h : IsC11Family Φ DΦ Φt K L M H) (hK : K ≤ K')
    (hL : L ≤ L') (hM : M ≤ M') (hH : H ≤ H') : IsC11Family Φ DΦ Φt K' L' M' H' where
  hasFDerivAt := h.hasFDerivAt
  lipschitz_deriv t := (h.lipschitz_deriv t).weaken hK
  norm_deriv_le t x := (h.norm_deriv_le t x).trans hM
  continuous_deriv := h.continuous_deriv
  antilipschitz t := fun x y =>
    ((h.antilipschitz t) x y).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hL) _)
  lip_time t t' x := (h.lip_time t t' x).trans (mul_le_mul_of_nonneg_right hH (abs_nonneg _))
  hasDerivAt_time := h.hasDerivAt_time
  measurable_time := h.measurable_time
  norm_time_le t x := (h.norm_time_le t x).trans hH

end Mono

/-- `‖X‖ ≤ (1 + K/c) ‖(I + v e₁ᵀ) X‖` when `1 + v¹ ≥ c > 0` and `‖v‖ ≤ K`. -/
theorem norm_le_boundaryJac {v : ℝ × EuclideanSpace ℝ (Fin n)} {c Kv : ℝ} (hc : 0 < c)
    (hv : c ≤ 1 + v.1) (hKv : ‖v‖ ≤ Kv) (X : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖X‖ ≤ (1 + Kv / c) * ‖boundaryJac v X‖ := by
  have h1 : 0 < 1 + v.1 := hc.trans_le hv
  set w := -(1 + v.1)⁻¹ • v
  have hX : boundaryJac w (boundaryJac v X) = X :=
    (boundaryJacEquiv v h1.ne').symm_apply_apply X
  have hw : ‖w‖ ≤ Kv / c := by
    rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos h1, inv_mul_eq_div]
    calc ‖v‖ / (1 + v.1) ≤ Kv / (1 + v.1) := div_le_div_of_nonneg_right hKv h1.le
      _ ≤ Kv / c := div_le_div_of_nonneg_left ((norm_nonneg _).trans hKv) hc hv
  calc ‖X‖ = ‖boundaryJac w (boundaryJac v X)‖ := by rw [hX]
    _ ≤ ‖boundaryJac w‖ * ‖boundaryJac v X‖ := (boundaryJac w).le_opNorm _
    _ ≤ (1 + Kv / c) * ‖boundaryJac v X‖ :=
        mul_le_mul_of_nonneg_right ((norm_boundaryJac_le w).trans (by linarith))
          (norm_nonneg _)

variable (ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
  (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)

/-- The frozen Jacobian `A₀ = D_xΦ(t₀, x₀)`. -/
noncomputable def straightenA (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  straightenFinD ψ V1 V' t₀ (finBdry y₀)

/-- The global modification `Φ̃` of the time-frozen straightening map. -/
noncomputable def straightenGlob (r τ t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
  globalExt (straightenCl ψ V1 V' t₀ τ) (straightenA ψ V1 V' t₀ y₀) (finBdry y₀) r

/-- The spatial derivative of `Φ̃`. -/
noncomputable def straightenGlobD (r τ t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  globalExtD (straightenCl ψ V1 V' t₀ τ) (straightenClD ψ V1 V' t₀ τ)
    (straightenA ψ V1 V' t₀ y₀) (finBdry y₀) r

/-- The time derivative of `Φ̃`. -/
noncomputable def straightenGlobT (r τ t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
  globalExtT (straightenClT ψ V1 V' t₀ τ) (finBdry y₀) r

variable {ψ V1 V'}

theorem finBdry_zero (y₀ : EuclideanSpace ℝ (Fin n)) : finBdry y₀ 0 = 0 := by
  have h := finToProd_fst (finBdry y₀)
  rw [finToProd_finBdry] at h
  exact h.symm

theorem eLi_apply_zero (X : ℝ × EuclideanSpace ℝ (Fin n)) : eLi n X 0 = X.1 := by
  have h := finToProd_fst (eLi n X)
  simp only [eLi, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  rfl

theorem abs_zero_le_of_mem_ball {y₀ : EuclideanSpace ℝ (Fin n)} {x : Fin (n + 1) → ℝ} {ρ : ℝ}
    (hx : x ∈ ball (finBdry y₀) ρ) : |x 0| < ρ := by
  rw [mem_ball, dist_eq_norm] at hx
  have := norm_le_pi_norm (x - finBdry y₀) 0
  rw [Pi.sub_apply, finBdry_zero, sub_zero, Real.norm_eq_abs] at this
  linarith

/-- The normal component of `Φ̃`: a convex combination of `1 + V¹(t₀, y₀)` and `1 + E_ψ V¹`. -/
theorem straightenGlob_zero (hψ1 : ∫ q, ψ q = 1) {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (r τ t₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    straightenGlob ψ V1 V' r τ t₀ y₀ t x 0 =
      x 0 * ((1 - cutoffAt (finBdry y₀) r x) * (1 + V1 (t₀, y₀)) +
        cutoffAt (finBdry y₀) r x *
          (1 + scaleMollify ψ V1 (tclamp t₀ τ t) |x 0| (finToProd n x).2)) := by
  have hA : ∀ w : Fin (n + 1) → ℝ, straightenA ψ V1 V' t₀ y₀ w 0 = w 0 * (1 + V1 (t₀, y₀)) := by
    intro w
    simp only [straightenA, straightenFinD, finToProd_finBdry,
      straightenD_boundary hV hV' hθ hψ hψc hψ1, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
    rw [eLi_apply_zero, boundaryJac_apply]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ContinuousLinearEquiv.coe_coe]
    rw [finToProd_fst]
    ring
  simp only [straightenGlob, globalExt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    hA, finBdry_zero, straightenCl_zero, sub_zero, zero_add]
  ring

/-- `Φ̃` preserves the sign of the normal coordinate. -/
theorem straightenGlob_zero_pos_iff (hψ1 : ∫ q, ψ q = 1) (hψ0 : ∀ q, 0 ≤ ψ q) {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ q, c ≤ 1 + V1 q) (r τ t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : Fin (n + 1) → ℝ) : 0 < straightenGlob ψ V1 V' r τ t₀ y₀ t x 0 ↔ 0 < x 0 := by
  rw [straightenGlob_zero hψ1 hV hV' hθ hψ hψc]
  set χ := cutoffAt (finBdry y₀) r x
  have hχ0 : 0 ≤ χ := cutoffAt_nonneg _ _ _
  have hχ1 : χ ≤ 1 := cutoffAt_le_one _ _ _
  have h1 := hc (t₀, y₀)
  have h2 := le_one_add_extNormal hV hθ hψ.continuous hψc hψ0 hψ1 hc (tclamp t₀ τ t) |x 0|
    (finToProd n x).2
  have hF : c ≤ (1 - χ) * (1 + V1 (t₀, y₀)) +
      χ * (1 + scaleMollify ψ V1 (tclamp t₀ τ t) |x 0| (finToProd n x).2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - χ),
      mul_le_mul_of_nonneg_left h2 hχ0]
  have hFp : 0 < (1 - χ) * (1 + V1 (t₀, y₀)) +
      χ * (1 + scaleMollify ψ V1 (tclamp t₀ τ t) |x 0| (finToProd n x).2) := hc0.trans_le hF
  refine ⟨fun h => ?_, fun h => mul_pos h hFp⟩
  by_contra hx
  have hx' := not_lt.1 hx
  nlinarith

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
