/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Lagrangian
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Lagrangian (1.5): subgradient inequality and derivatives along lines

For `H ∈ 𝒞²` satisfying (H1) and `L = lagrangian H` (Calvez–Lam (1.5)), this file records the
facts about `L` used by the existence of minimising curves and by the Euler–Lagrange equation
(2.4), with `p*(I, x, v) = momentum H I x v = dᵥL(I, x, v)`:

* `lagrangian_add_inner_momentum_le`: `L(I, x, v) + p*(I, x, v) · (v' − v) ≤ L(I, x, v')`
  (convexity of `L` in `v`, from the Fenchel–Young inequality);
* `gradX`, `continuous_gradX`: the gradient `∇ₓL(I, x, v)` and its joint continuity;
* `hasDerivAt_lagrangian_line`: the derivative of `ε ↦ L(I, x + ε a, v + ε b)` at `0` is
  `∇ₓL(I, x, v) · a + p*(I, x, v) · b`;
* `continuous_momentum`, `differentiable_lagrangian_x`.
-/

public section

namespace CalvezLam.Internal

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {H : ℝ → 𝔼 → 𝔼 → ℝ}

/-- The gradient `∇ₓL(I, x, v)` of the Lagrangian in the space variable. -/
@[expose] noncomputable def gradX (H : ℝ → 𝔼 → 𝔼 → ℝ) (I : ℝ) (x v : 𝔼) : 𝔼 :=
  gradient (fun y ↦ lagrangian H I y v) x

variable (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)

include hH hH1

/-- Convexity of `L` in the velocity, in subgradient form. -/
theorem lagrangian_add_inner_momentum_le (I : ℝ) (x v v' : 𝔼) :
    lagrangian H I x v + ⟪momentum H I x v, v' - v⟫_ℝ ≤ lagrangian H I x v' := by
  have h1 := lagrangian_eq_inner_sub hH hH1 I x v
  have h2 := inner_le_add_lagrangian hH hH1 I x (momentum H I x v) v'
  rw [inner_sub_right]
  linarith

theorem continuous_momentum :
    Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ momentum H z.1 z.2.1 z.2.2) :=
  (contDiff_momentum hH hH1).continuous

theorem differentiable_lagrangian_x (I : ℝ) (v : 𝔼) :
    Differentiable ℝ (fun y ↦ lagrangian H I y v) :=
  ((contDiff_lagrangian hH hH1).comp
    (by fun_prop : ContDiff ℝ 2 (fun y : 𝔼 ↦ (I, y, v)))).differentiable (by norm_num)

/-- `dₓL(I, x, v)` is the restriction of the total derivative of `L`. -/
theorem fderiv_lagrangian_x (I : ℝ) (x v : 𝔼) :
    fderiv ℝ (fun y ↦ lagrangian H I y v) x =
      (fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2) (I, x, v)).comp
        ((0 : 𝔼 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ 𝔼).prod (0 : 𝔼 →L[ℝ] 𝔼))) := by
  have h1 : HasFDerivAt (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2) (I, x, v)) (I, x, v) :=
    ((contDiff_lagrangian hH hH1).differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : 𝔼 ↦ (I, y, v))
      ((0 : 𝔼 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ 𝔼).prod (0 : 𝔼 →L[ℝ] 𝔼))) x :=
    (hasFDerivAt_const I x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  exact (h1.comp x h2).fderiv

/-- `∇ₓL` is jointly continuous. -/
theorem continuous_gradX : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ gradX H z.1 z.2.1 z.2.2) := by
  have h1 : Continuous (fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2)) :=
    (contDiff_lagrangian hH hH1).continuous_fderiv (by norm_num)
  have h2 : (fun z : ℝ × 𝔼 × 𝔼 ↦ gradX H z.1 z.2.1 z.2.2) = fun z ↦ (toDual ℝ 𝔼).symm
      ((fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2) z).comp
        ((0 : 𝔼 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ 𝔼).prod (0 : 𝔼 →L[ℝ] 𝔼)))) := by
    funext z
    rw [gradX, gradient, fderiv_lagrangian_x hH hH1]
  rw [h2]
  exact (toDual ℝ 𝔼).symm.continuous.comp (h1.clm_comp continuous_const)

/-- The derivative of `ε ↦ L(I, x + ε a, v + ε b)` at `ε = 0`. -/
theorem hasDerivAt_lagrangian_line (I : ℝ) (x v a b : 𝔼) :
    HasDerivAt (fun ε : ℝ ↦ lagrangian H I (x + ε • a) (v + ε • b))
      (⟪gradX H I x v, a⟫_ℝ + ⟪momentum H I x v, b⟫_ℝ) 0 := by
  set D := fderiv ℝ (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2) (I, x, v) with hD
  have h1 : HasFDerivAt (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2) D
      (I, x + (0 : ℝ) • a, v + (0 : ℝ) • b) := by
    rw [zero_smul, zero_smul, add_zero, add_zero]
    exact ((contDiff_lagrangian hH hH1).differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasDerivAt (fun ε : ℝ ↦ (I, x + ε • a, v + ε • b)) ((0 : ℝ), a, b) 0 := by
    have ha : HasDerivAt (fun ε : ℝ ↦ x + ε • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    have hb : HasDerivAt (fun ε : ℝ ↦ v + ε • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add v
    exact (hasDerivAt_const (0 : ℝ) I).prodMk (ha.prodMk hb)
  have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
  have hx : ⟪gradX H I x v, a⟫_ℝ = D ((0 : ℝ), a, (0 : 𝔼)) := by
    rw [gradX, gradient, toDual_symm_apply, fderiv_lagrangian_x hH hH1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply]
    rfl
  have hv : ⟪momentum H I x v, b⟫_ℝ = D ((0 : ℝ), (0 : 𝔼), b) := by
    have h4 : HasFDerivAt (fun w : 𝔼 ↦ (I, x, w))
        ((0 : 𝔼 →L[ℝ] ℝ).prod ((0 : 𝔼 →L[ℝ] 𝔼).prod (ContinuousLinearMap.id ℝ 𝔼))) v :=
      (hasFDerivAt_const I v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
    have h5 : HasFDerivAt (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2) D (I, x, v) :=
      ((contDiff_lagrangian hH hH1).differentiable (by norm_num) _).hasFDerivAt
    have h5'' := h5.comp v h4
    have h5' : HasFDerivAt (lagrangian H I x) (D.comp
        ((0 : 𝔼 →L[ℝ] ℝ).prod ((0 : 𝔼 →L[ℝ] 𝔼).prod (ContinuousLinearMap.id ℝ 𝔼)))) v := h5''
    have h6 := h5'.unique (hasFDerivAt_lagrangian_v hH hH1 I x v)
    have h7 := congrArg (fun T : 𝔼 →L[ℝ] ℝ ↦ T b) h6
    simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply] at h7
    exact h7.symm
  have hsum : D ((0 : ℝ), a, b) = D ((0 : ℝ), a, (0 : 𝔼)) + D ((0 : ℝ), (0 : 𝔼), b) := by
    rw [← map_add]
    simp
  rw [hx, hv, ← hsum]
  exact h3

end CalvezLam.Internal
