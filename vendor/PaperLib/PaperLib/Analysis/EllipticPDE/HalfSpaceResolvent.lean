/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
public import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import PaperLib.Analysis.PDE.HalfSpaceLift
import PaperLib.Analysis.EllipticPDE.WholeSpaceResolvent
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Half-space `C^{2,α}` Dirichlet resolvent `(Δ - 1)⁻¹`

Constructs the bounded linear solution operator
`halfSpaceResolventL` from `HolderSpace α (HalfSpace m) ℝ` to
`DirichletC2AlphaSpace α (isOpen_sdHalf m)` solving `Δ u - u = g` on
`HalfSpace m = {x : ℝ^{m+1} | 0 < x 0}` with `u = 0` on `frontier (HalfSpace m)`,
for `0 < α < 1`.

## Proof architecture

1. **Bilinear Leibniz rule and boundary lift `u₂ = p * v`**: combines `normalProfile` and
   `mollifyBoundary` from `HalfSpaceLift` via a third-derivative Leibniz bound and
   `holderOnWith_of_norm_fderiv_le_rpow_halfSpace` to produce a bounded linear lift
   `L_lift : HolderSpace α (HalfSpace m) ℝ →L[ℝ]`
   `DirichletC2AlphaSpace α (isOpen_sdHalf m)`
   such that `|(Δ - 1) (L_lift g) x - g x| ≤ C ‖g‖ (x 0)^α`.
2. **Odd reflection + whole-space resolvent**: the remainder `r = g - (Δ - 1) (L_lift g)`
   satisfies `|r x| ≤ A_r (x 0)^α`, so its direct odd extension `r_odd` lies in
   `HolderSpace α ℝ^{m+1} ℝ`. Applying `wholeSpaceResolventL` yields an odd solution `u₁`
   vanishing on `frontier (HalfSpace m)`, and `u = u₁ + L_lift g` solves `Δ u - u = g`.

## Main declarations

* `TauCeti.PDE.halfSpaceResolventL`: bounded linear Dirichlet resolvent for `Δ - 1` on
  `HalfSpace m`.
* `TauCeti.PDE.laplacian_sub_halfSpaceResolventL`: pointwise PDE identity `Δ u x - u x = g x`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Set Filter Topology Real InnerProductSpace Laplacian Metric
open PaperLib.Analysis.PDE
open scoped NNReal ENNReal BoundedContinuousFunction

section HalfSpaceResolvent

variable {m : ℕ} {α : ℝ≥0}

/-! ### Step 1: Bilinear Leibniz rule and boundary lift `u₂ = p * v` -/

private theorem norm_fderiv_bilinear_le {E F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {a : E → F₁} {b : E → F₂} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    ‖fderiv ℝ (fun y ↦ B (a y) (b y)) x‖ ≤
      ‖B‖ * (‖a x‖ * ‖fderiv ℝ b x‖ + ‖fderiv ℝ a x‖ * ‖b x‖) := by
  have h1 : HasFDerivAt (fun y ↦ B (a y)) (B.comp (fderiv ℝ a x)) x :=
    B.hasFDerivAt.comp x ha.hasFDerivAt
  have h2 := h1.clm_apply hb.hasFDerivAt
  rw [h2.fderiv]
  calc ‖(B (a x)).comp (fderiv ℝ b x) + (B.comp (fderiv ℝ a x)).flip (b x)‖
      ≤ ‖(B (a x)).comp (fderiv ℝ b x)‖ +
          ‖(B.comp (fderiv ℝ a x)).flip (b x)‖ := norm_add_le _ _
    _ ≤ ‖B (a x)‖ * ‖fderiv ℝ b x‖ + ‖(B.comp (fderiv ℝ a x)).flip‖ * ‖b x‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          ((B.comp (fderiv ℝ a x)).flip.le_opNorm _)
    _ ≤ (‖B‖ * ‖a x‖) * ‖fderiv ℝ b x‖ +
          (‖B‖ * ‖fderiv ℝ a x‖) * ‖b x‖ := by
        rw [ContinuousLinearMap.opNorm_flip]
        gcongr
        · exact B.le_opNorm _
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖B‖ * (‖a x‖ * ‖fderiv ℝ b x‖ + ‖fderiv ℝ a x‖ * ‖b x‖) := by ring

private theorem opNorm_smulRightL_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖ContinuousLinearMap.smulRightL ℝ E F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun f ↦ ?_
  rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.norm_smulRight_apply]

/-- Second derivative product rule `fderiv (fderiv (p * v))` in terms of `lsmul` and
`smulRightL`. -/
private theorem fderiv2_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hp : ContDiffOn ℝ 2 p U) (hv : ContDiffOn ℝ 2 v U) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fderiv ℝ (fun y ↦ p y * v y)) x =
      ContinuousLinearMap.lsmul ℝ ℝ (p x) (fderiv ℝ (fderiv ℝ v) x) +
      ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (fderiv ℝ p x) (fderiv ℝ v x) +
      ContinuousLinearMap.lsmul ℝ ℝ (v x) (fderiv ℝ (fderiv ℝ p) x) +
      ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (fderiv ℝ v x) (fderiv ℝ p x) := by
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] ℝ)
  have hev : fderiv ℝ (fun y ↦ p y * v y) =ᶠ[𝓝 x]
      fun y ↦ B (p y) (fderiv ℝ v y) + B (v y) (fderiv ℝ p y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
      have hp_d := (hp.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
      have hv_d := (hv.contDiffAt (hU.mem_nhds hy)).differentiableAt two_ne_zero
      rw [fderiv_fun_mul hp_d hv_d]
      rfl
  rw [hev.fderiv_eq]
  have hp0 := (hp.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero
  have hv0 := (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero
  have hp1 := ((hp.fderiv_of_isOpen hU (m := 1) le_rfl).contDiffAt
    (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hv1 := ((hv.fderiv_of_isOpen hU (m := 1) le_rfl).contDiffAt
    (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hterm1 : HasFDerivAt (fun y ↦ B (p y) (fderiv ℝ v y))
      (ContinuousLinearMap.lsmul ℝ ℝ (p x) (fderiv ℝ (fderiv ℝ v) x) +
        ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (fderiv ℝ p x)
          (fderiv ℝ v x)) x := by
    have h1 : HasFDerivAt (fun y ↦ B (p y)) (B.comp (fderiv ℝ p x)) x :=
      B.hasFDerivAt.comp x hp0.hasFDerivAt
    have h := h1.clm_apply hv1.hasFDerivAt
    convert h using 1
    ext h₁ h₂
    simp [B]
  have hterm2 : HasFDerivAt (fun y ↦ B (v y) (fderiv ℝ p y))
      (ContinuousLinearMap.lsmul ℝ ℝ (v x) (fderiv ℝ (fderiv ℝ p) x) +
        ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) (fderiv ℝ v x)
          (fderiv ℝ p x)) x := by
    have h1 : HasFDerivAt (fun y ↦ B (v y)) (B.comp (fderiv ℝ v x)) x :=
      B.hasFDerivAt.comp x hv0.hasFDerivAt
    have h := h1.clm_apply hp1.hasFDerivAt
    convert h using 1
    ext h₁ h₂
    simp [B]
  have hsum : HasFDerivAt (fun y ↦ B (p y) (fderiv ℝ v y) + B (v y) (fderiv ℝ p y)) _ x :=
    hterm1.add hterm2
  rw [hsum.fderiv]
  abel

/-- Third-derivative Leibniz norm bound
`‖D³(p * v) x‖ ≤ |p|‖D³v‖ + 3‖Dp‖‖D²v‖ + 3‖D²p‖‖Dv‖ + |v|‖D³p‖`. -/
private theorem norm_fderiv3_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hp : ContDiffOn ℝ 2 p U) (hv : ContDiffOn ℝ 2 v U)
    {x : E} (hx : x ∈ U)
    (hp3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ p)) x)
    (hv3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ p y * v y))) x ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ p y * v y))) x‖ ≤
        |p x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ +
        3 * ‖fderiv ℝ p x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
        3 * ‖fderiv ℝ (fderiv ℝ p) x‖ * ‖fderiv ℝ v x‖ +
        |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p)) x‖ := by
  let B₁ := ContinuousLinearMap.lsmul ℝ ℝ (E := E →L[ℝ] E →L[ℝ] ℝ)
  let B₂ := ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)
  have hB₁ : ‖B₁‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have hB₂ : ‖B₂‖ ≤ 1 := opNorm_smulRightL_le
  have hev : fderiv ℝ (fderiv ℝ (fun y ↦ p y * v y)) =ᶠ[𝓝 x]
      fun y ↦ B₁ (p y) (fderiv ℝ (fderiv ℝ v) y) +
        B₂ (fderiv ℝ p y) (fderiv ℝ v y) +
        B₁ (v y) (fderiv ℝ (fderiv ℝ p) y) +
        B₂ (fderiv ℝ v y) (fderiv ℝ p y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ fderiv2_mul_eq hU hp hv hy
  have hp0 := (hp.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero
  have hv0 := (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero
  have hp1 := ((hp.fderiv_of_isOpen hU (m := 1) le_rfl).contDiffAt
    (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hv1 := ((hv.fderiv_of_isOpen hU (m := 1) le_rfl).contDiffAt
    (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun y ↦ B₁ (p y) (fderiv ℝ (fderiv ℝ v) y)) x :=
    (B₁.differentiableAt.comp x hp0).clm_apply hv3
  have hd2 : DifferentiableAt ℝ (fun y ↦ B₂ (fderiv ℝ p y) (fderiv ℝ v y)) x :=
    (B₂.differentiableAt.comp x hp1).clm_apply hv1
  have hd3 : DifferentiableAt ℝ (fun y ↦ B₁ (v y) (fderiv ℝ (fderiv ℝ p) y)) x :=
    (B₁.differentiableAt.comp x hv0).clm_apply hp3
  have hd4 : DifferentiableAt ℝ (fun y ↦ B₂ (fderiv ℝ v y) (fderiv ℝ p y)) x :=
    (B₂.differentiableAt.comp x hv1).clm_apply hp1
  refine ⟨(((hd1.fun_add hd2).fun_add hd3).fun_add hd4).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.fderiv_eq, fderiv_fun_add ((hd1.fun_add hd2).fun_add hd3) hd4,
    fderiv_fun_add (hd1.fun_add hd2) hd3, fderiv_fun_add hd1 hd2]
  have hb1 : ‖fderiv ℝ (fun y ↦ B₁ (p y) (fderiv ℝ (fderiv ℝ v) y)) x‖ ≤
      |p x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ +
        ‖fderiv ℝ p x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ := by
    refine (norm_fderiv_bilinear_le B₁ hp0 hv3).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) hB₁
  have hb2 : ‖fderiv ℝ (fun y ↦ B₂ (fderiv ℝ p y) (fderiv ℝ v y)) x‖ ≤
      ‖fderiv ℝ p x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ +
        ‖fderiv ℝ (fderiv ℝ p) x‖ * ‖fderiv ℝ v x‖ :=
    (norm_fderiv_bilinear_le B₂ hp1 hv1).trans (mul_le_of_le_one_left (by positivity) hB₂)
  have hb3 : ‖fderiv ℝ (fun y ↦ B₁ (v y) (fderiv ℝ (fderiv ℝ p) y)) x‖ ≤
      |v x| * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p)) x‖ +
        ‖fderiv ℝ v x‖ * ‖fderiv ℝ (fderiv ℝ p) x‖ := by
    refine (norm_fderiv_bilinear_le B₁ hv0 hp3).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) hB₁
  have hb4 : ‖fderiv ℝ (fun y ↦ B₂ (fderiv ℝ v y) (fderiv ℝ p y)) x‖ ≤
      ‖fderiv ℝ v x‖ * ‖fderiv ℝ (fderiv ℝ p) x‖ +
        ‖fderiv ℝ (fderiv ℝ v) x‖ * ‖fderiv ℝ p x‖ :=
    (norm_fderiv_bilinear_le B₂ hv1 hp1).trans (mul_le_of_le_one_left (by positivity) hB₂)
  have htri1 := norm_add_le
    (fderiv ℝ (fun y ↦ B₁ (p y) (fderiv ℝ (fderiv ℝ v) y)) x +
      fderiv ℝ (fun y ↦ B₂ (fderiv ℝ p y) (fderiv ℝ v y)) x +
      fderiv ℝ (fun y ↦ B₁ (v y) (fderiv ℝ (fderiv ℝ p) y)) x)
    (fderiv ℝ (fun y ↦ B₂ (fderiv ℝ v y) (fderiv ℝ p y)) x)
  have htri2 := norm_add_le
    (fderiv ℝ (fun y ↦ B₁ (p y) (fderiv ℝ (fderiv ℝ v) y)) x +
      fderiv ℝ (fun y ↦ B₂ (fderiv ℝ p y) (fderiv ℝ v y)) x)
    (fderiv ℝ (fun y ↦ B₁ (v y) (fderiv ℝ (fderiv ℝ p) y)) x)
  have htri3 := norm_add_le
    (fderiv ℝ (fun y ↦ B₁ (p y) (fderiv ℝ (fderiv ℝ v) y)) x)
    (fderiv ℝ (fun y ↦ B₂ (fderiv ℝ p y) (fderiv ℝ v y)) x)
  linarith

/-- Raw boundary lift function `u₂(x) = p(x) * v(x)` on `HalfSpace m` and `0` elsewhere. -/
private def boundaryLiftFun (g : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if 0 < x 0 then normalProfile m x * mollifyBoundary g x else 0

private lemma boundaryLift_norm_fderiv3_le {α : ℝ≥0} (hα1 : α < 1)
    {A₁ A₂ A₃ C₁ C₂ C₃ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hp_cd2 : ContDiffOn ℝ 2 (normalProfile m) (HalfSpace m))
    (hp_d3 : ∀ x, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x)
    (hp_b0 : ∀ x, |normalProfile m x| ≤ (x 0) ^ 2 / 2)
    (hp_b1 : ∀ x, 0 ≤ x 0 → ‖fderiv ℝ (normalProfile m) x‖ ≤ A₁ * x 0)
    (hp_b2 : ∀ x, 0 ≤ x 0 → ‖fderiv ℝ (fderiv ℝ (normalProfile m)) x‖ ≤ A₂)
    (hp_b3 : ∀ x, 0 ≤ x 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x‖ ≤ A₃)
    (hp_in : ∀ x, 0 < x 0 → x 0 < 1 →
      fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x = 0)
    (hp_out : ∀ x, 2 ≤ x 0 →
      normalProfile m x = 0 ∧ fderiv ℝ (normalProfile m) x = 0 ∧
      fderiv ℝ (fderiv ℝ (normalProfile m)) x = 0 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x = 0)
    {g : HolderSpace α (HalfSpace m) ℝ}
    (hv_cd : ContDiffOn ℝ 2 (mollifyBoundary g) (HalfSpace m))
    (hv_d3 : ∀ x ∈ HalfSpace m,
      DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (mollifyBoundary g))) x)
    (hv_b0 : ∀ x ∈ HalfSpace m, |mollifyBoundary g x| ≤ ‖g‖)
    (hv_b1 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (mollifyBoundary g) x‖ ≤ C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1))
    (hv_b2 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x‖ ≤
        C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2))
    (hv_b3 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (mollifyBoundary g))) x‖ ≤
        C₃ * ‖g‖ * (x 0) ^ ((α : ℝ) - 3))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ HalfSpace m) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ
        (fun y ↦ normalProfile m y * mollifyBoundary g y))) x‖ ≤
      ((C₃ / 2 + 3 * A₁ * C₂ + 3 * A₂ * C₁ + 2 * A₃) * ‖g‖) *
        (x 0) ^ ((α : ℝ) - 1) := by
  have hx0 : 0 < x 0 := mem_sdHalf.mp hx
  refine (norm_fderiv3_mul_le (isOpen_sdHalf m) hp_cd2 hv_cd hx (hp_d3 x)
    (hv_d3 x hx)).2.trans ?_
  by_cases hx2 : x 0 < 2
  · have hs1 :
        |normalProfile m x| *
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (mollifyBoundary g))) x‖ ≤
        (C₃ / 2) * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by
      calc |normalProfile m x| *
              ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (mollifyBoundary g))) x‖
          ≤ ((x 0) ^ 2 / 2) * (C₃ * ‖g‖ * (x 0) ^ ((α : ℝ) - 3)) :=
            mul_le_mul (hp_b0 x) (hv_b3 x hx) (norm_nonneg _) (by positivity)
        _ = (C₃ / 2) * ‖g‖ * ((x 0) ^ (2 : ℝ) * (x 0) ^ ((α : ℝ) - 3)) := by
            rw [Real.rpow_two]; ring
        _ = (C₃ / 2) * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by
            rw [← Real.rpow_add hx0]; ring_nf
    have hs2 : 3 * ‖fderiv ℝ (normalProfile m) x‖ *
        ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x‖ ≤
        (3 * A₁ * C₂) * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by
      calc 3 * ‖fderiv ℝ (normalProfile m) x‖ *
              ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x‖
          ≤ 3 * (A₁ * x 0) * (C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2)) := by
            have h1 := hp_b1 x hx0.le
            have h2 := hv_b2 x hx
            gcongr
        _ = (3 * A₁ * C₂) * ‖g‖ * ((x 0) ^ (1 : ℝ) * (x 0) ^ ((α : ℝ) - 2)) := by
            rw [Real.rpow_one]; ring
        _ = (3 * A₁ * C₂) * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by
            rw [← Real.rpow_add hx0]; ring_nf
    have hs3 : 3 * ‖fderiv ℝ (fderiv ℝ (normalProfile m)) x‖ *
        ‖fderiv ℝ (mollifyBoundary g) x‖ ≤
        (3 * A₂ * C₁) * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by
      calc 3 * ‖fderiv ℝ (fderiv ℝ (normalProfile m)) x‖ *
              ‖fderiv ℝ (mollifyBoundary g) x‖
          ≤ 3 * A₂ * (C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1)) := by
            have h1 := hp_b2 x hx0.le
            have h2 := hv_b1 x hx
            gcongr
        _ = (3 * A₂ * C₁) * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by ring
    have hs4 : |mollifyBoundary g x| *
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x‖ ≤
        (2 * A₃) * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by
      by_cases hx1 : x 0 < 1
      · rw [hp_in x hx0 hx1, norm_zero, mul_zero]; positivity
      · push Not at hx1
        have hpow : 1 ≤ 2 * (x 0) ^ ((α : ℝ) - 1) := by
          have h1 : (2 : ℝ) ^ ((α : ℝ) - 1) ≤ (x 0) ^ ((α : ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos hx0 hx2.le (by
              have : (α : ℝ) < 1 := hα1; linarith)
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (α : ℝ) :=
            Real.one_le_rpow (by norm_num) α.coe_nonneg
          have h3 : (2 : ℝ) * (2 : ℝ) ^ ((α : ℝ) - 1) = (2 : ℝ) ^ (α : ℝ) := by
            calc (2 : ℝ) * (2 : ℝ) ^ ((α : ℝ) - 1)
                = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((α : ℝ) - 1) := by rw [Real.rpow_one]
              _ = (2 : ℝ) ^ (1 + ((α : ℝ) - 1)) := (Real.rpow_add two_pos _ _).symm
              _ = (2 : ℝ) ^ (α : ℝ) := by ring_nf
          linarith
        calc |mollifyBoundary g x| *
                ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x‖
            ≤ ‖g‖ * A₃ := mul_le_mul (hv_b0 x hx) (hp_b3 x hx0.le)
              (norm_nonneg _) (norm_nonneg g)
          _ = A₃ * ‖g‖ * 1 := by ring
          _ ≤ A₃ * ‖g‖ * (2 * (x 0) ^ ((α : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (2 * A₃) * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by ring
    linarith
  · push Not at hx2
    obtain ⟨hp0, hp1, hp2, hp3'⟩ := hp_out x hx2
    simp only [hp0, hp1, hp2, hp3', abs_zero, norm_zero, zero_mul, mul_zero, add_zero]
    positivity

private lemma boundaryLift_laplacian_sub_le {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {C₁ C₂ : ℝ}
    (hp_cd2 : ContDiffOn ℝ 2 (normalProfile m) (HalfSpace m))
    {g : HolderSpace α (HalfSpace m) ℝ}
    (hv_cd : ContDiffOn ℝ 2 (mollifyBoundary g) (HalfSpace m))
    (hv_b0 : ∀ x ∈ HalfSpace m, |mollifyBoundary g x| ≤ ‖g‖)
    (hv_tr : ∀ x ∈ HalfSpace m,
      |mollifyBoundary g x - boundaryTrace g x| ≤ ‖g‖ * (x 0) ^ (α : ℝ))
    (hv_b1 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (mollifyBoundary g) x‖ ≤ C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1))
    (hv_b2 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x‖ ≤
        C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2))
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_eq : ∀ y ∈ HalfSpace m, u y = normalProfile m y * mollifyBoundary g y)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ HalfSpace m) (hx1 : x 0 < 1)
    (hp_eq : normalProfile m x = (x 0) ^ 2 / 2)
    (hdp_eq : fderiv ℝ (normalProfile m) x = (x 0) • coordZeroL m)
    (hd2p_eq : fderiv ℝ (fderiv ℝ (normalProfile m)) x =
      (coordZeroL m).smulRight (coordZeroL m)) :
    |Δ u x - u x - g ⟨x, hx⟩| ≤
      (((m + 1 : ℝ) * C₂ / 2 + 2 * C₁ + 3) * ‖g‖) * (x 0) ^ (α : ℝ) := by
  have hx0 : 0 < x 0 := mem_sdHalf.mp hx
  have hlap_eq : Δ u x =
      ∑ i : Fin (m + 1),
        fderiv ℝ (fderiv ℝ (fun y ↦ normalProfile m y * mollifyBoundary g y)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
    rw [laplacian_eq_sum_single]
    have hev1 : fderiv ℝ u =ᶠ[𝓝 x]
        fderiv ℝ (fun y ↦ normalProfile m y * mollifyBoundary g y) :=
      Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y hy ↦ by
        have hev0 : u =ᶠ[𝓝 y] fun z ↦ normalProfile m z * mollifyBoundary g z :=
          Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hy) hu_eq
        exact hev0.fderiv_eq
    rw [hev1.fderiv_eq]
  rw [hlap_eq, fderiv2_mul_eq (isOpen_sdHalf m) hp_cd2 hv_cd hx]
  have hux : u x = ((x 0) ^ 2 / 2) * mollifyBoundary g x := by rw [hu_eq x hx, hp_eq]
  have hsum_d2p : ∑ i : Fin (m + 1),
      coordZeroL m (EuclideanSpace.single i (1 : ℝ)) *
        coordZeroL m (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin m,
        coordZeroL m (EuclideanSpace.single i.succ (1 : ℝ)) *
          coordZeroL m (EuclideanSpace.single i.succ (1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Fin.succ_ne_zero]
    rw [hrest, add_zero]
    simp
  have hsum_dp : ∑ i : Fin (m + 1),
      x 0 * coordZeroL m (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single i (1 : ℝ)) =
      (x 0) * fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ)) := by
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin m,
        x 0 * coordZeroL m (EuclideanSpace.single i.succ (1 : ℝ)) *
          fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single i.succ (1 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Fin.succ_ne_zero]
    rw [hrest, add_zero]
    simp
  have hexpand : ∑ i : Fin (m + 1),
      (ContinuousLinearMap.lsmul ℝ ℝ (normalProfile m x)
          (fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x) +
        ContinuousLinearMap.smulRightL ℝ _ _
          (fderiv ℝ (normalProfile m) x) (fderiv ℝ (mollifyBoundary g) x) +
        ContinuousLinearMap.lsmul ℝ ℝ (mollifyBoundary g x)
          (fderiv ℝ (fderiv ℝ (normalProfile m)) x) +
        ContinuousLinearMap.smulRightL ℝ _ _
          (fderiv ℝ (mollifyBoundary g) x) (fderiv ℝ (normalProfile m) x))
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) =
      ((x 0) ^ 2 / 2) * ∑ i : Fin (m + 1),
        fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) +
      2 * ((x 0) * fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ))) +
      mollifyBoundary g x := by
    simp only [add_apply, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hp_eq, hdp_eq, hd2p_eq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_d2p, mul_one]
    have hcomm : ∑ i : Fin (m + 1),
        fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single i (1 : ℝ)) *
          (x 0 * coordZeroL m (EuclideanSpace.single i (1 : ℝ))) =
        ∑ i : Fin (m + 1),
          x 0 * coordZeroL m (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single i (1 : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm, hsum_dp]
    ring
  rw [hexpand, hux]
  have hterm_d2v : |((x 0) ^ 2 / 2) * ∑ i : Fin (m + 1),
      fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| ≤
      ((m + 1 : ℝ) * C₂ / 2) * ‖g‖ * (x 0) ^ (α : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x 0) ^ 2 / 2)]
    have hsum_le : |∑ i : Fin (m + 1),
        fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| ≤
        (m + 1 : ℝ) * (C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2)) := by
      calc |∑ i : Fin (m + 1),
              fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
                (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))|
          ≤ ∑ i : Fin (m + 1),
              ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
                (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))‖ := by
            simpa only [Real.norm_eq_abs] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m + 1), C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := ((fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x)
              (EuclideanSpace.single i (1 : ℝ))).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            have h2 := (fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x).le_opNorm
              (EuclideanSpace.single i (1 : ℝ))
            have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
            rw [he, mul_one] at h1 h2
            exact (h1.trans h2).trans (hv_b2 x hx)
        _ = (m + 1 : ℝ) * (C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2)) := by
            simp [Finset.sum_const, Finset.card_univ]
    calc ((x 0) ^ 2 / 2) * |∑ i : Fin (m + 1),
            fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))|
        ≤ ((x 0) ^ 2 / 2) * ((m + 1 : ℝ) * (C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((m + 1 : ℝ) * C₂ / 2) * ‖g‖ *
            ((x 0) ^ (2 : ℝ) * (x 0) ^ ((α : ℝ) - 2)) := by
          rw [Real.rpow_two]; ring
      _ = ((m + 1 : ℝ) * C₂ / 2) * ‖g‖ * (x 0) ^ (α : ℝ) := by
          rw [← Real.rpow_add hx0]; ring_nf
  have hterm_dv : |2 * ((x 0) *
      fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ)))| ≤
      2 * C₁ * ‖g‖ * (x 0) ^ (α : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hx0]
    have h1 : |fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ))| ≤
        C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1) := by
      have he : ‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by simp
      simpa [Real.norm_eq_abs, he] using
        ((fderiv ℝ (mollifyBoundary g) x).le_opNorm
          (EuclideanSpace.single 0 (1 : ℝ))).trans (by rw [he, mul_one]; exact hv_b1 x hx)
    calc 2 * (x 0 * |fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ))|)
        ≤ 2 * (x 0 * (C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1))) := by gcongr
      _ = 2 * C₁ * ‖g‖ * ((x 0) ^ (1 : ℝ) * (x 0) ^ ((α : ℝ) - 1)) := by
          rw [Real.rpow_one]; ring
      _ = 2 * C₁ * ‖g‖ * (x 0) ^ (α : ℝ) := by
          rw [← Real.rpow_add hx0]; ring_nf
  have hterm_vg :
      |mollifyBoundary g x - g ⟨x, hx⟩| ≤ 2 * ‖g‖ * (x 0) ^ (α : ℝ) := by
    have h1 := hv_tr x hx
    have h2 := abs_apply_sub_boundaryTrace_le hα g hx
    have htri := abs_add_le (mollifyBoundary g x - boundaryTrace g x)
      (boundaryTrace g x - g ⟨x, hx⟩)
    rw [abs_sub_comm (boundaryTrace g x)] at htri
    have hsub : mollifyBoundary g x - g ⟨x, hx⟩ =
        (mollifyBoundary g x - boundaryTrace g x) + (boundaryTrace g x - g ⟨x, hx⟩) := by
      ring
    rw [hsub]
    linarith
  have hterm_u : |((x 0) ^ 2 / 2) * mollifyBoundary g x| ≤ ‖g‖ * (x 0) ^ (α : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x 0) ^ 2 / 2)]
    have hpow : (x 0) ^ 2 ≤ (x 0) ^ (α : ℝ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by
        have : (α : ℝ) < 1 := hα1; linarith)
    calc ((x 0) ^ 2 / 2) * |mollifyBoundary g x|
        ≤ ((x 0) ^ (α : ℝ) / 2) * ‖g‖ :=
          mul_le_mul (by linarith) (hv_b0 x hx) (abs_nonneg _) (by positivity)
      _ ≤ ‖g‖ * (x 0) ^ (α : ℝ) := by
          have : 0 ≤ ‖g‖ * (x 0) ^ (α : ℝ) := by positivity
          linarith
  have hsplit : ((x 0) ^ 2 / 2) * ∑ i : Fin (m + 1),
        fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) +
      2 * (x 0 * fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ))) +
      mollifyBoundary g x - ((x 0) ^ 2 / 2) * mollifyBoundary g x - g ⟨x, hx⟩ =
      (((x 0) ^ 2 / 2) * ∑ i : Fin (m + 1),
        fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) +
      (2 * (x 0 * fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ)))) +
      (mollifyBoundary g x - g ⟨x, hx⟩) +
      (-(((x 0) ^ 2 / 2) * mollifyBoundary g x)) := by ring
  rw [hsplit]
  have ha1 := abs_add_le
    (((x 0) ^ 2 / 2) * ∑ i : Fin (m + 1),
        fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) +
      2 * (x 0 * fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ))) +
      (mollifyBoundary g x - g ⟨x, hx⟩))
    (-(((x 0) ^ 2 / 2) * mollifyBoundary g x))
  have ha2 := abs_add_le
    (((x 0) ^ 2 / 2) * ∑ i : Fin (m + 1),
        fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) +
      2 * (x 0 * fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ))))
    (mollifyBoundary g x - g ⟨x, hx⟩)
  have ha3 := abs_add_le
    (((x 0) ^ 2 / 2) * ∑ i : Fin (m + 1),
        fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)))
    (2 * (x 0 * fderiv ℝ (mollifyBoundary g) x (EuclideanSpace.single 0 (1 : ℝ))))
  rw [abs_neg] at ha1
  linarith

private lemma boundaryLift_norm_fderiv2_le {α : ℝ≥0} (hα1 : α < 1)
    {A₁ A₂ C₁ C₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hp_cd2 : ContDiffOn ℝ 2 (normalProfile m) (HalfSpace m))
    (hp_b0 : ∀ x, |normalProfile m x| ≤ (x 0) ^ 2 / 2)
    (hp_b1 : ∀ x, 0 ≤ x 0 → ‖fderiv ℝ (normalProfile m) x‖ ≤ A₁ * x 0)
    (hp_b2 : ∀ x, 0 ≤ x 0 → ‖fderiv ℝ (fderiv ℝ (normalProfile m)) x‖ ≤ A₂)
    (hp_out : ∀ x, 2 ≤ x 0 →
      normalProfile m x = 0 ∧ fderiv ℝ (normalProfile m) x = 0 ∧
      fderiv ℝ (fderiv ℝ (normalProfile m)) x = 0)
    {g : HolderSpace α (HalfSpace m) ℝ}
    (hv_cd : ContDiffOn ℝ 2 (mollifyBoundary g) (HalfSpace m))
    (hv_b0 : ∀ x ∈ HalfSpace m, |mollifyBoundary g x| ≤ ‖g‖)
    (hv_b1 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (mollifyBoundary g) x‖ ≤ C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1))
    (hv_b2 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x‖ ≤
        C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ HalfSpace m) :
    ‖fderiv ℝ (fderiv ℝ (boundaryLiftFun g)) x‖ ≤ (C₂ + 4 * A₁ * C₁ + A₂) * ‖g‖ := by
  have hx0 : 0 < x 0 := mem_sdHalf.mp hx
  have hu_ev : ∀ y ∈ HalfSpace m, boundaryLiftFun g =ᶠ[𝓝 y]
      fun z ↦ normalProfile m z * mollifyBoundary g z := fun y hy ↦
    Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hy) fun z hz ↦ by
      simp only [boundaryLiftFun, mem_sdHalf.mp hz, ↓reduceIte]
  have hev1 : fderiv ℝ (boundaryLiftFun g) =ᶠ[𝓝 x]
      fderiv ℝ (fun y ↦ normalProfile m y * mollifyBoundary g y) :=
    Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y hy ↦
      (hu_ev y hy).fderiv_eq
  rw [hev1.fderiv_eq, fderiv2_mul_eq (isOpen_sdHalf m) hp_cd2 hv_cd hx]
  by_cases hx2 : x 0 < 2
  · have hpowα : (x 0) ^ (α : ℝ) ≤ 2 := by
      have h1 : (x 0) ^ (α : ℝ) ≤ (2 : ℝ) ^ (α : ℝ) :=
        Real.rpow_le_rpow hx0.le hx2.le α.coe_nonneg
      have h2 : (2 : ℝ) ^ (α : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
      linarith [Real.rpow_one (2 : ℝ)]
    have ht1 : ‖ContinuousLinearMap.lsmul ℝ ℝ (normalProfile m x)
        (fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x)‖ ≤ C₂ * ‖g‖ := by
      calc ‖ContinuousLinearMap.lsmul ℝ ℝ (normalProfile m x)
              (fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x)‖
          ≤ |normalProfile m x| * ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x‖ := by
            simpa [Real.norm_eq_abs] using
              (ContinuousLinearMap.lsmul ℝ ℝ (normalProfile m x)).le_opNorm
                (fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x) |>.trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_lsmul_apply_le _)
                  (norm_nonneg _))
        _ ≤ ((x 0) ^ 2 / 2) * (C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2)) :=
            mul_le_mul (hp_b0 x) (hv_b2 x hx) (norm_nonneg _) (by positivity)
        _ = (C₂ * ‖g‖ / 2) * ((x 0) ^ (2 : ℝ) * (x 0) ^ ((α : ℝ) - 2)) := by
            rw [Real.rpow_two]; ring
        _ = (C₂ * ‖g‖ / 2) * (x 0) ^ (α : ℝ) := by
            rw [← Real.rpow_add hx0]; ring_nf
        _ ≤ (C₂ * ‖g‖ / 2) * 2 := by gcongr
        _ = C₂ * ‖g‖ := by ring
    have ht2 : ‖ContinuousLinearMap.smulRightL ℝ _ _
        (fderiv ℝ (normalProfile m) x) (fderiv ℝ (mollifyBoundary g) x)‖ ≤
        2 * A₁ * C₁ * ‖g‖ := by
      rw [ContinuousLinearMap.smulRightL_apply_apply,
        ContinuousLinearMap.norm_smulRight_apply]
      calc ‖fderiv ℝ (normalProfile m) x‖ * ‖fderiv ℝ (mollifyBoundary g) x‖
          ≤ (A₁ * x 0) * (C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1)) :=
            mul_le_mul (hp_b1 x hx0.le) (hv_b1 x hx) (norm_nonneg _) (by positivity)
        _ = A₁ * C₁ * ‖g‖ * ((x 0) ^ (1 : ℝ) * (x 0) ^ ((α : ℝ) - 1)) := by
            rw [Real.rpow_one]; ring
        _ = A₁ * C₁ * ‖g‖ * (x 0) ^ (α : ℝ) := by
            rw [← Real.rpow_add hx0]; ring_nf
        _ ≤ A₁ * C₁ * ‖g‖ * 2 := by gcongr
        _ = 2 * A₁ * C₁ * ‖g‖ := by ring
    have ht3 : ‖ContinuousLinearMap.lsmul ℝ ℝ (mollifyBoundary g x)
        (fderiv ℝ (fderiv ℝ (normalProfile m)) x)‖ ≤ A₂ * ‖g‖ := by
      calc ‖ContinuousLinearMap.lsmul ℝ ℝ (mollifyBoundary g x)
              (fderiv ℝ (fderiv ℝ (normalProfile m)) x)‖
          ≤ |mollifyBoundary g x| * ‖fderiv ℝ (fderiv ℝ (normalProfile m)) x‖ := by
            simpa [Real.norm_eq_abs] using
              (ContinuousLinearMap.lsmul ℝ ℝ (mollifyBoundary g x)).le_opNorm
                (fderiv ℝ (fderiv ℝ (normalProfile m)) x) |>.trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_lsmul_apply_le _)
                  (norm_nonneg _))
        _ ≤ ‖g‖ * A₂ :=
            mul_le_mul (hv_b0 x hx) (hp_b2 x hx0.le) (norm_nonneg _) (norm_nonneg g)
        _ = A₂ * ‖g‖ := mul_comm _ _
    have ht4 : ‖ContinuousLinearMap.smulRightL ℝ _ _
        (fderiv ℝ (mollifyBoundary g) x) (fderiv ℝ (normalProfile m) x)‖ ≤
        2 * A₁ * C₁ * ‖g‖ := by
      rw [ContinuousLinearMap.smulRightL_apply_apply,
        ContinuousLinearMap.norm_smulRight_apply, mul_comm]
      simpa [ContinuousLinearMap.smulRightL_apply_apply,
        ContinuousLinearMap.norm_smulRight_apply] using ht2
    have htri := norm_add_le
      (ContinuousLinearMap.lsmul ℝ ℝ (normalProfile m x)
          (fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x) +
        ContinuousLinearMap.smulRightL ℝ _ _
          (fderiv ℝ (normalProfile m) x) (fderiv ℝ (mollifyBoundary g) x) +
        ContinuousLinearMap.lsmul ℝ ℝ (mollifyBoundary g x)
          (fderiv ℝ (fderiv ℝ (normalProfile m)) x))
      (ContinuousLinearMap.smulRightL ℝ _ _
        (fderiv ℝ (mollifyBoundary g) x) (fderiv ℝ (normalProfile m) x))
    have htri2 := norm_add_le
      (ContinuousLinearMap.lsmul ℝ ℝ (normalProfile m x)
          (fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x) +
        ContinuousLinearMap.smulRightL ℝ _ _
          (fderiv ℝ (normalProfile m) x) (fderiv ℝ (mollifyBoundary g) x))
      (ContinuousLinearMap.lsmul ℝ ℝ (mollifyBoundary g x)
        (fderiv ℝ (fderiv ℝ (normalProfile m)) x))
    have htri3 := norm_add_le
      (ContinuousLinearMap.lsmul ℝ ℝ (normalProfile m x)
        (fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x))
      (ContinuousLinearMap.smulRightL ℝ _ _
        (fderiv ℝ (normalProfile m) x) (fderiv ℝ (mollifyBoundary g) x))
    linarith
  · push Not at hx2
    obtain ⟨hp0, hp1, hp2⟩ := hp_out x hx2
    simp only [hp0, hp1, hp2, map_zero, zero_apply, add_zero, norm_zero]
    positivity

private lemma exists_boundaryLift_elem {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {A₁ A₂ A₃ C₁ C₂ C₃ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hp_cd : ContDiff ℝ 4 (normalProfile m))
    (hp_b0 : ∀ x, |normalProfile m x| ≤ (x 0) ^ 2 / 2)
    (hp_b1 : ∀ x, 0 ≤ x 0 → ‖fderiv ℝ (normalProfile m) x‖ ≤ A₁ * x 0)
    (hp_b2 : ∀ x, 0 ≤ x 0 → ‖fderiv ℝ (fderiv ℝ (normalProfile m)) x‖ ≤ A₂)
    (hp_b3 : ∀ x, 0 ≤ x 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x‖ ≤ A₃)
    (hp_in : ∀ x, 0 < x 0 → x 0 < 1 →
      normalProfile m x = (x 0) ^ 2 / 2 ∧
      fderiv ℝ (normalProfile m) x = (x 0) • coordZeroL m ∧
      fderiv ℝ (fderiv ℝ (normalProfile m)) x = (coordZeroL m).smulRight (coordZeroL m) ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x = 0)
    (hp_out : ∀ x, 2 ≤ x 0 →
      normalProfile m x = 0 ∧ fderiv ℝ (normalProfile m) x = 0 ∧
      fderiv ℝ (fderiv ℝ (normalProfile m)) x = 0 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x = 0)
    (g : HolderSpace α (HalfSpace m) ℝ)
    (hv_cd : ContDiffOn ℝ 2 (mollifyBoundary g) (HalfSpace m))
    (hv_d3 : ∀ x ∈ HalfSpace m,
      DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (mollifyBoundary g))) x)
    (hv_b0 : ∀ x ∈ HalfSpace m, |mollifyBoundary g x| ≤ ‖g‖)
    (hv_tr : ∀ x ∈ HalfSpace m,
      |mollifyBoundary g x - boundaryTrace g x| ≤ ‖g‖ * (x 0) ^ (α : ℝ))
    (hv_b1 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (mollifyBoundary g) x‖ ≤ C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1))
    (hv_b2 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (fderiv ℝ (mollifyBoundary g)) x‖ ≤
        C₂ * ‖g‖ * (x 0) ^ ((α : ℝ) - 2))
    (hv_b3 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (mollifyBoundary g))) x‖ ≤
        C₃ * ‖g‖ * (x 0) ^ ((α : ℝ) - 3)) :
    let B₃ : ℝ := C₃ / 2 + 3 * A₁ * C₂ + 3 * A₂ * C₁ + 2 * A₃
    let Hc : ℝ := (2 * (2 : ℝ) ^ (α : ℝ) / (α : ℝ) + 1) * B₃
    let M₀c : ℝ := 2
    let M₁c : ℝ := 2 * C₁ + 2 * A₁
    let M₂c : ℝ := C₂ + 4 * A₁ * C₁ + A₂
    ∃ u : DirichletC2AlphaSpace α (isOpen_sdHalf m),
      (∀ x ∈ closure (HalfSpace m), u x = boundaryLiftFun g x) ∧
      ‖u‖ ≤ max M₀c (max M₁c (M₂c + Hc)) * ‖g‖ ∧
      ∀ x (hx : x ∈ HalfSpace m), x 0 < 1 →
        |Δ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - u x - g ⟨x, hx⟩| ≤
          (((m + 1 : ℝ) * C₂ / 2 + 2 * C₁ + 3) * ‖g‖) * (x 0) ^ (α : ℝ) := by
  intro B₃ Hc M₀c M₁c M₂c
  have hB₃ : 0 ≤ B₃ := by positivity
  have hHc : 0 ≤ Hc := by have : (0 : ℝ) < (α : ℝ) := hα; positivity
  have hM₁c : 0 ≤ M₁c := by positivity
  have hM₂c : 0 ≤ M₂c := by positivity
  have hp_cd2 : ContDiffOn ℝ 2 (normalProfile m) (HalfSpace m) :=
    hp_cd.contDiffOn.of_le (by norm_num)
  have hp_d3 : ∀ x,
      DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (normalProfile m))) x := fun x ↦
    ((hp_cd.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
      (by norm_num)).differentiable (by norm_num) x
  have hu_eq_on : ∀ x ∈ HalfSpace m,
      boundaryLiftFun g x = normalProfile m x * mollifyBoundary g x :=
    fun x hx ↦ by simp only [boundaryLiftFun, mem_sdHalf.mp hx, ↓reduceIte]
  have hu_ev : ∀ x ∈ HalfSpace m, boundaryLiftFun g =ᶠ[𝓝 x]
      fun y ↦ normalProfile m y * mollifyBoundary g y := fun x hx ↦
    Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) hu_eq_on
  have hu_cd : ContDiffOn ℝ 2 (boundaryLiftFun g) (HalfSpace m) :=
    (hp_cd2.mul hv_cd).congr hu_eq_on
  have hu_bdry : ∀ z ∈ frontier (HalfSpace m), boundaryLiftFun g z = 0 := fun z hz ↦ by
    rw [mem_frontier_halfSpace] at hz
    simp [boundaryLiftFun, hz]
  have hu_cont : ContinuousOn (boundaryLiftFun g) (closure (HalfSpace m)) := by
    intro x hx
    by_cases hx0 : 0 < x 0
    · exact ((hu_cd.contDiffAt ((isOpen_sdHalf m).mem_nhds
        (mem_sdHalf.mpr hx0))).continuousAt).continuousWithinAt
    · have hzero : x 0 = 0 := le_antisymm (not_lt.mp hx0) (mem_closure_halfSpace.mp hx)
      have hux : boundaryLiftFun g x = 0 := by simp [boundaryLiftFun, hzero]
      rw [ContinuousWithinAt, hux, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min 1 (√(2 * ε / (‖g‖ + 1))), lt_min zero_lt_one
        (Real.sqrt_pos.mpr (by positivity)), fun y _ hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      by_cases hy0 : 0 < y 0
      · rw [hu_eq_on y (mem_sdHalf.mpr hy0), abs_mul]
        have hy_le : y 0 ≤ ‖y - x‖ := by
          have h1 : |y 0 - x 0| ≤ ‖y - x‖ := by
            simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
          rw [hzero, sub_zero, abs_of_pos hy0] at h1
          exact h1
        have hy_lt : y 0 < √(2 * ε / (‖g‖ + 1)) :=
          hy_le.trans_lt ((dist_eq_norm y x ▸ hdist).trans_le (min_le_right _ _))
        have hy_sq : (y 0) ^ 2 < 2 * ε / (‖g‖ + 1) := by
          have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * ε / (‖g‖ + 1))]) hy_lt
          rwa [Real.sq_sqrt (by positivity)] at hsq
        calc |normalProfile m y| * |mollifyBoundary g y|
            ≤ ((y 0) ^ 2 / 2) * ‖g‖ :=
              mul_le_mul (hp_b0 y) (hv_b0 y (mem_sdHalf.mpr hy0)) (abs_nonneg _)
                (by positivity)
          _ ≤ ((y 0) ^ 2 / 2) * (‖g‖ + 1) := by gcongr; linarith
          _ < ((2 * ε / (‖g‖ + 1)) / 2) * (‖g‖ + 1) := by gcongr
          _ = ε := by field_simp [(by positivity : 0 < ‖g‖ + 1).ne']
      · simp [boundaryLiftFun, hy0, hε]
  have hb0 : ∀ x ∈ closure (HalfSpace m), |boundaryLiftFun g x| ≤ M₀c * ‖g‖ := fun x _ ↦ by
    by_cases hx0 : 0 < x 0
    · rw [hu_eq_on x (mem_sdHalf.mpr hx0), abs_mul]
      by_cases hx2 : x 0 < 2
      · calc |normalProfile m x| * |mollifyBoundary g x|
            ≤ ((x 0) ^ 2 / 2) * ‖g‖ :=
              mul_le_mul (hp_b0 x) (hv_b0 x (mem_sdHalf.mpr hx0)) (abs_nonneg _)
                (by positivity)
          _ ≤ M₀c * ‖g‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg g)
              simp only [M₀c]; nlinarith
      · rw [(hp_out x (not_lt.mp hx2)).1, abs_zero, zero_mul]
        positivity
    · simp only [boundaryLiftFun, hx0, ↓reduceIte, abs_zero]
      positivity
  have hb1 : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (boundaryLiftFun g) x‖ ≤ M₁c * ‖g‖ := fun x hx ↦ by
    have hx0 : 0 < x 0 := mem_sdHalf.mp hx
    rw [(hu_ev x hx).fderiv_eq,
      fderiv_fun_mul (hp_cd.differentiable (by norm_num) x)
        ((hv_cd.contDiffAt ((isOpen_sdHalf m).mem_nhds hx)).differentiableAt two_ne_zero)]
    by_cases hx2 : x 0 < 2
    · have hpow : (x 0) ^ ((α : ℝ) + 1) ≤ 4 := by
        have h1 : (x 0) ^ ((α : ℝ) + 1) ≤ (2 : ℝ) ^ ((α : ℝ) + 1) :=
          Real.rpow_le_rpow hx0.le hx2.le (by positivity)
        have h2 : (2 : ℝ) ^ ((α : ℝ) + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : (α : ℝ) < 1 := hα1; linarith)
        linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      have h1 : ‖normalProfile m x • fderiv ℝ (mollifyBoundary g) x‖ ≤
          2 * C₁ * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |normalProfile m x| * ‖fderiv ℝ (mollifyBoundary g) x‖
            ≤ ((x 0) ^ 2 / 2) * (C₁ * ‖g‖ * (x 0) ^ ((α : ℝ) - 1)) :=
              mul_le_mul (hp_b0 x) (hv_b1 x hx) (norm_nonneg _) (by positivity)
          _ = (C₁ * ‖g‖ / 2) * ((x 0) ^ (2 : ℝ) * (x 0) ^ ((α : ℝ) - 1)) := by
              rw [Real.rpow_two]; ring
          _ = (C₁ * ‖g‖ / 2) * (x 0) ^ ((α : ℝ) + 1) := by
              rw [← Real.rpow_add hx0]; ring_nf
          _ ≤ (C₁ * ‖g‖ / 2) * 4 := by gcongr
          _ = 2 * C₁ * ‖g‖ := by ring
      have h2 :
          ‖mollifyBoundary g x • fderiv ℝ (normalProfile m) x‖ ≤
            2 * A₁ * ‖g‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |mollifyBoundary g x| * ‖fderiv ℝ (normalProfile m) x‖
            ≤ ‖g‖ * (A₁ * x 0) :=
              mul_le_mul (hv_b0 x hx) (hp_b1 x hx0.le) (norm_nonneg _) (norm_nonneg g)
          _ ≤ ‖g‖ * (A₁ * 2) := by gcongr
          _ = 2 * A₁ * ‖g‖ := by ring
      calc ‖normalProfile m x • fderiv ℝ (mollifyBoundary g) x +
              mollifyBoundary g x • fderiv ℝ (normalProfile m) x‖
          ≤ ‖normalProfile m x • fderiv ℝ (mollifyBoundary g) x‖ +
              ‖mollifyBoundary g x • fderiv ℝ (normalProfile m) x‖ := norm_add_le _ _
        _ ≤ 2 * C₁ * ‖g‖ + 2 * A₁ * ‖g‖ := add_le_add h1 h2
        _ = M₁c * ‖g‖ := by simp only [M₁c]; ring
    · push Not at hx2
      obtain ⟨hp0, hp1, _, _⟩ := hp_out x hx2
      simp only [hp0, hp1, zero_smul, smul_zero, add_zero, norm_zero]
      positivity
  have hb2 : ∀ x ∈ HalfSpace m,
      ‖iteratedFDeriv ℝ 2 (boundaryLiftFun g) x‖ ≤ M₂c * ‖g‖ := fun x hx ↦ by
    rw [← (continuousMultilinearCurryFin2 ℝ _ ℝ).norm_map,
      continuousMultilinearCurryFin2_iteratedFDeriv_two]
    exact boundaryLift_norm_fderiv2_le hα1 hA₁ hA₂ hC₁ hC₂ hp_cd2 hp_b0 hp_b1 hp_b2
      (fun y hy ↦ ⟨(hp_out y hy).1, (hp_out y hy).2.1, (hp_out y hy).2.2.1⟩)
      hv_cd hv_b0 hv_b1 hv_b2 hx
  have hD3_diff : ∀ x ∈ HalfSpace m,
      DifferentiableAt ℝ
        (fderiv ℝ (fderiv ℝ (fun y ↦ normalProfile m y * mollifyBoundary g y))) x :=
    fun x hx ↦
      (norm_fderiv3_mul_le (isOpen_sdHalf m) hp_cd2 hv_cd hx (hp_d3 x) (hv_d3 x hx)).1
  have hD3_bound : ∀ x ∈ HalfSpace m,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ
          (fun y ↦ normalProfile m y * mollifyBoundary g y))) x‖ ≤
        (B₃ * ‖g‖) * (x 0) ^ ((α : ℝ) - 1) := fun x hx ↦
    boundaryLift_norm_fderiv3_le hα1 hA₁ hA₂ hA₃ hC₁ hC₂ hC₃ hp_cd2 hp_d3 hp_b0 hp_b1
      hp_b2 hp_b3 (fun y hy0 hy1 ↦ (hp_in y hy0 hy1).2.2.2) hp_out hv_cd hv_d3 hv_b0 hv_b1
      hv_b2 hv_b3 hx
  have hH2_prod : HolderOnWith ((Hc * ‖g‖).toNNReal) α
      (fderiv ℝ (fderiv ℝ (fun y ↦ normalProfile m y * mollifyBoundary g y)))
      (HalfSpace m) := by
    have h := holderOnWith_of_norm_fderiv_le_rpow_halfSpace hα hα1
      (mul_nonneg hB₃ (norm_nonneg g)) hD3_diff hD3_bound
    have hEq : ((2 * (2 : ℝ) ^ (α : ℝ) / (α : ℝ) + 1) * (B₃ * ‖g‖)).toNNReal =
        (Hc * ‖g‖).toNNReal := by
      congr 1; simp only [Hc]; ring
    rwa [hEq] at h
  have hH2_fderiv : HolderOnWith ((Hc * ‖g‖).toNNReal) α
      (fderiv ℝ (fderiv ℝ (boundaryLiftFun g))) (HalfSpace m) := by
    have heq2 : ∀ x ∈ HalfSpace m,
        fderiv ℝ (fderiv ℝ (boundaryLiftFun g)) x =
          fderiv ℝ (fderiv ℝ (fun y ↦ normalProfile m y * mollifyBoundary g y)) x := by
      intro x hx
      have hev1 : fderiv ℝ (boundaryLiftFun g) =ᶠ[𝓝 x]
          fderiv ℝ (fun y ↦ normalProfile m y * mollifyBoundary g y) :=
        Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y hy ↦
          (hu_ev y hy).fderiv_eq
      exact hev1.fderiv_eq
    intro x hx y hy
    rw [heq2 x hx, heq2 y hy]
    exact hH2_prod x hx y hy
  have hH2 :
      HolderOnWith ((Hc * ‖g‖).toNNReal) α (iteratedFDeriv ℝ 2 (boundaryLiftFun g))
        (HalfSpace m) := by
    intro x hx y hy
    rw [← (continuousMultilinearCurryFin2 ℝ _ ℝ).isometry.edist_eq,
      continuousMultilinearCurryFin2_iteratedFDeriv_two,
      continuousMultilinearCurryFin2_iteratedFDeriv_two]
    exact hH2_fderiv x hx y hy
  let u : DirichletC2AlphaSpace α (isOpen_sdHalf m) :=
    DirichletC2AlphaSpace.mkOfContDiffOn hα hu_cont hu_cd hu_bdry hb0 hb1 hb2 hH2
  refine ⟨u, fun x hx ↦ DirichletC2AlphaSpace.mkOfContDiffOn_apply hα hu_cont hu_cd hu_bdry
    hb0 hb1 hb2 hH2 hx, ?_, ?_⟩
  · refine (DirichletC2AlphaSpace.norm_mkOfContDiffOn_le hα hu_cont hu_cd hu_bdry
      (by positivity) (by positivity) (by positivity) hb0 hb1 hb2 hH2).trans ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    refine max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g))
      (max_le (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (norm_nonneg g)) ?_)
    have h1 : M₂c * ‖g‖ + Hc * ‖g‖ = (M₂c + Hc) * ‖g‖ := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (norm_nonneg g)
  · intro x hx hx1
    obtain ⟨hp_eq, hdp_eq, hd2p_eq, _⟩ := hp_in x (mem_sdHalf.mp hx) hx1
    exact boundaryLift_laplacian_sub_le hα hα1 hp_cd2 hv_cd hv_b0 hv_tr hv_b1 hv_b2
      (fun y hy ↦ by
        rw [DirichletC2AlphaSpace.mkOfContDiffOn_apply hα hu_cont hu_cd hu_bdry
          hb0 hb1 hb2 hH2 (subset_closure hy), hu_eq_on y hy])
      hx hx1 hp_eq hdp_eq hd2p_eq

/-- Existence of the bounded linear boundary lift `g ↦ u₂` into `DirichletC2AlphaSpace` such
that `(Δ - 1) u₂ - g` vanishes at rate `(x 0)^α` at the boundary. -/
private theorem exists_boundaryLiftL (m : ℕ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ (L : HolderSpace α (HalfSpace m) ℝ →L[ℝ]
        DirichletC2AlphaSpace α (isOpen_sdHalf m))
      (C_rem : ℝ), 0 ≤ C_rem ∧ ∀ (g : HolderSpace α (HalfSpace m) ℝ)
        {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ HalfSpace m),
        |Δ (L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - L g x - g ⟨x, hx⟩| ≤
          C_rem * ‖g‖ * (x 0) ^ (α : ℝ) := by
  obtain ⟨hp_cd, ⟨A₁, A₂, A₃, hA₁, hA₂, hA₃, hp_b0, hp_b1, hp_b2, hp_b3⟩,
    hp_in, hp_out⟩ := exists_normalProfile_props m
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hmol⟩ := exists_mollifyBoundary_bounds m hα
  set B₃ : ℝ := C₃ / 2 + 3 * A₁ * C₂ + 3 * A₂ * C₁ + 2 * A₃
  set Hc : ℝ := (2 * (2 : ℝ) ^ (α : ℝ) / (α : ℝ) + 1) * B₃
  set M₀c : ℝ := 2
  set M₁c : ℝ := 2 * C₁ + 2 * A₁
  set M₂c : ℝ := C₂ + 4 * A₁ * C₁ + A₂
  have hmk : ∀ g : HolderSpace α (HalfSpace m) ℝ,
      ∃ u : DirichletC2AlphaSpace α (isOpen_sdHalf m),
        (∀ x ∈ closure (HalfSpace m), u x = boundaryLiftFun g x) ∧
        ‖u‖ ≤ max M₀c (max M₁c (M₂c + Hc)) * ‖g‖ ∧
        ∀ x (hx : x ∈ HalfSpace m), x 0 < 1 →
          |Δ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - u x - g ⟨x, hx⟩| ≤
            (((m + 1 : ℝ) * C₂ / 2 + 2 * C₁ + 3) * ‖g‖) * (x 0) ^ (α : ℝ) := fun g ↦ by
    obtain ⟨hv_cd, hv_d3, hv_b0, hv_tr, hv_b1, hv_b2, hv_b3⟩ := hmol g
    exact exists_boundaryLift_elem hα hα1 hA₁ hA₂ hA₃ hC₁ hC₂ hC₃ hp_cd hp_b0 hp_b1 hp_b2
      hp_b3 hp_in hp_out g hv_cd hv_d3 hv_b0 hv_tr hv_b1 hv_b2 hv_b3
  choose lift hlift_apply hlift_norm hlift_rem using hmk
  set KL : ℝ := max M₀c (max M₁c (M₂c + Hc))
  have hKL : 0 ≤ KL := le_trans (by norm_num : (0 : ℝ) ≤ M₀c) (le_max_left _ _)
  let L : HolderSpace α (HalfSpace m) ℝ →L[ℝ]
      DirichletC2AlphaSpace α (isOpen_sdHalf m) :=
    LinearMap.mkContinuous
      { toFun := lift
        map_add' := fun g₁ g₂ ↦ by
          apply DirichletC2AlphaSpace.ext
          intro x hx
          rw [DirichletC2AlphaSpace.add_apply, hlift_apply _ x hx, hlift_apply _ x hx,
            hlift_apply _ x hx]
          by_cases hx0 : 0 < x 0
          · simp only [boundaryLiftFun, hx0, ↓reduceIte,
              mollifyBoundary_add hα g₁ g₂ (mem_sdHalf.mpr hx0)]
            ring
          · simp [boundaryLiftFun, hx0]
        map_smul' := fun c g ↦ by
          apply DirichletC2AlphaSpace.ext
          intro x hx
          rw [RingHom.id_apply, DirichletC2AlphaSpace.smul_apply, hlift_apply _ x hx,
            hlift_apply _ x hx]
          by_cases hx0 : 0 < x 0
          · simp only [boundaryLiftFun, hx0, ↓reduceIte, mollifyBoundary_smul hα c g x]
            ring
          · simp [boundaryLiftFun, hx0] }
      KL hlift_norm
  set C_rem : ℝ := ((m + 1 : ℝ) * C₂ / 2 + 2 * C₁ + 3) + ((m + 2 : ℝ) * KL + 1)
  refine ⟨L, C_rem, by positivity, fun g x hx ↦ ?_⟩
  by_cases hx1 : x 0 < 1
  · refine (hlift_rem g x hx hx1).trans ?_
    have hpow0 : 0 ≤ ‖g‖ * (x 0) ^ (α : ℝ) := by
      have : 0 < x 0 := mem_sdHalf.mp hx; positivity
    have hcoeff : ((m + 1 : ℝ) * C₂ / 2 + 2 * C₁ + 3) ≤ C_rem := by
      simp only [C_rem]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (m + 2 : ℝ)) hKL]
    nlinarith
  · push Not at hx1
    have h1pow : (1 : ℝ) ≤ (x 0) ^ (α : ℝ) := Real.one_le_rpow hx1 α.coe_nonneg
    have hLu_norm : ‖L g‖ ≤ KL * ‖g‖ := hlift_norm g
    have hlap :
        |Δ (L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x| ≤ (m + 1 : ℝ) * ‖L g‖ := by
      rw [laplacian_eq_sum_single]
      calc |∑ i : Fin (m + 1),
              fderiv ℝ (fderiv ℝ (L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))|
          ≤ ∑ i : Fin (m + 1),
              ‖fderiv ℝ (fderiv ℝ (L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))‖ := by
            simpa only [Real.norm_eq_abs] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m + 1), ‖L g‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
            rw [(L g).fderiv_fderiv_eq hx]
            have h1 := ((L g).hess ⟨x, hx⟩ (EuclideanSpace.single i (1 : ℝ))).le_opNorm
              (EuclideanSpace.single i (1 : ℝ))
            have h2 := ((L g).hess ⟨x, hx⟩).le_opNorm (EuclideanSpace.single i (1 : ℝ))
            rw [he, mul_one] at h1 h2
            exact (h1.trans h2).trans
              (((L g).hess.norm_apply_le ⟨x, hx⟩).trans (L g).norm_hess_le)
        _ = (m + 1 : ℝ) * ‖L g‖ := by simp [Finset.sum_const, Finset.card_univ]
    have hu_le : |L g x| ≤ ‖L g‖ := (L g).abs_le_norm (subset_closure hx)
    have hg_le : |g ⟨x, hx⟩| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using g.norm_apply_le ⟨x, hx⟩
    have htri1 :=
      abs_sub (Δ (L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - L g x) (g ⟨x, hx⟩)
    have htri2 := abs_sub (Δ (L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (L g x)
    have htot : |Δ (L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - L g x - g ⟨x, hx⟩| ≤
        ((m + 2 : ℝ) * KL + 1) * ‖g‖ := by
      have hm1 : (m + 1 : ℝ) * ‖L g‖ + ‖L g‖ = (m + 2 : ℝ) * ‖L g‖ := by ring
      nlinarith
    have hleC : ((m + 2 : ℝ) * KL + 1) * ‖g‖ ≤ C_rem * ‖g‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg g)
      simp only [C_rem]
      linarith [show 0 ≤ (m + 1 : ℝ) * C₂ / 2 + 2 * C₁ + 3 by positivity]
    exact (htot.trans hleC).trans (le_mul_of_one_le_right (by positivity) h1pow)

/-! ### Step 2: Bounded linear `Δ - 1`, direct odd extension, and half-space resolvent -/

/-- Embedding `u ↦ u|_H` from `DirichletC2AlphaSpace α (isOpen_sdHalf m)` into
`HolderSpace α (HalfSpace m) ℝ`. -/
private def halfSpaceValHolderL (hα : 0 < α) (hα1 : α < 1) :
    DirichletC2AlphaSpace α (isOpen_sdHalf m) →L[ℝ] HolderSpace α (HalfSpace m) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        holderSpaceOfHolderOnWith hα (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (M := ‖u‖)
          (K := (2 * ‖u‖).toNNReal)
          (fun x hx ↦ by rw [Real.norm_eq_abs]; exact u.abs_le_norm (subset_closure hx))
          (HolderOnWith.of_dist_le fun x hx y hy ↦ by
            rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
            by_cases h1 : ‖x - y‖ ≤ 1
            · have hlip : |u x - u y| ≤ ‖u‖ * ‖x - y‖ := by
                have hdiff : ∀ z ∈ HalfSpace m,
                    DifferentiableAt ℝ
                      (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z := fun z hz ↦
                  (u.contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds hz)).differentiableAt
                    two_ne_zero
                have hbd : ∀ z ∈ HalfSpace m,
                    ‖fderiv ℝ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z‖ ≤ ‖u‖ :=
                  fun z hz ↦ u.norm_fderiv_le_norm hz
                simpa only [Real.norm_eq_abs] using
                  (convex_sdHalf m).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hy hx
              have hpow : ‖x - y‖ ≤ ‖x - y‖ ^ (α : ℝ) := by
                rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
                · rw [← h0, Real.zero_rpow (by exact_mod_cast hα.ne')]
                · calc ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
                    _ ≤ ‖x - y‖ ^ (α : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_ge hpos h1 hα1.le
              have hle2 : ‖u‖ * ‖x - y‖ ≤ 2 * ‖u‖ * ‖x - y‖ ^ (α : ℝ) := by
                have h2 : ‖u‖ * ‖x - y‖ ≤ ‖u‖ * ‖x - y‖ ^ (α : ℝ) :=
                  mul_le_mul_of_nonneg_left hpow (norm_nonneg u)
                have h3 : 0 ≤ ‖u‖ * ‖x - y‖ ^ (α : ℝ) := by positivity
                linarith
              exact hlip.trans hle2
            · push Not at h1
              have hpow : (1 : ℝ) ≤ ‖x - y‖ ^ (α : ℝ) :=
                Real.one_le_rpow h1.le α.coe_nonneg
              have htri := abs_sub (u x) (u y)
              have hux := u.abs_le_norm (subset_closure hx)
              have huy := u.abs_le_norm (subset_closure hy)
              calc |u x - u y| ≤ 2 * ‖u‖ := by linarith
                _ = 2 * ‖u‖ * 1 := (mul_one _).symm
                _ ≤ 2 * ‖u‖ * ‖x - y‖ ^ (α : ℝ) :=
                    mul_le_mul_of_nonneg_left hpow (by positivity))
      map_add' := fun u v ↦ by
        ext x
        simp [holderSpaceOfHolderOnWith_apply, DirichletC2AlphaSpace.add_apply]
      map_smul' := fun c u ↦ by
        ext x
        simp [holderSpaceOfHolderOnWith_apply, DirichletC2AlphaSpace.smul_apply] }
    3
    (fun u ↦ by
      refine (norm_holderSpaceOfHolderOnWith_le hα _ (norm_nonneg u) _ _).trans ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith)

private theorem halfSpaceValHolderL_apply (hα : 0 < α) (hα1 : α < 1)
    (u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) (x : HalfSpace m) :
    halfSpaceValHolderL hα hα1 u x = u x.1 :=
  holderSpaceOfHolderOnWith_apply hα _ _ _ x

/-- The operator `Δ - 1` as a bounded linear map from `DirichletC2AlphaSpace` to `HolderSpace`
on `HalfSpace m`. -/
private def halfSpaceLapSubIdL (hα : 0 < α) (hα1 : α < 1) :
    DirichletC2AlphaSpace α (isOpen_sdHalf m) →L[ℝ] HolderSpace α (HalfSpace m) ℝ :=
  (∑ i : Fin (m + 1), DirichletC2AlphaSpace.secondPartialHolderL i i) -
    halfSpaceValHolderL hα hα1

private theorem halfSpaceLapSubIdL_apply (hα : 0 < α) (hα1 : α < 1)
    (u : DirichletC2AlphaSpace α (isOpen_sdHalf m)) (x : HalfSpace m) :
    halfSpaceLapSubIdL hα hα1 u x =
      Δ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x.1 - u x.1 := by
  simp only [halfSpaceLapSubIdL, sub_apply, FunLike.coe_sum,
    Finset.sum_apply, HolderSpace.sub_apply, HolderSpace.sum_apply,
    DirichletC2AlphaSpace.secondPartialHolderL_apply, halfSpaceValHolderL_apply]
  rw [laplacian_eq_sum_single]

/-- Direct odd extension of `r : HolderSpace α (HalfSpace m) ℝ` across `{x 0 = 0}`. -/
private def oddExtendFun (r : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if hx : 0 < x 0 then r ⟨x, mem_sdHalf.mpr hx⟩
  else if hx' : x 0 < 0 then -r ⟨reflectZero m x, mem_sdHalf.mpr (by simp [hx'])⟩
  else 0

private theorem oddExtendFun_reflectZero (r : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    oddExtendFun r (reflectZero m x) = -oddExtendFun r x := by
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · have hpos : 0 < (reflectZero m x) 0 := by simp [hlt]
    have hnot : ¬(0 < x 0) := not_lt.mpr hlt.le
    simp only [oddExtendFun, hpos, ↓reduceDIte, hnot, hlt, neg_neg]
  · have h0 : (reflectZero m x) 0 = 0 := by simp [heq]
    simp [oddExtendFun, heq, h0]
  · have hneg : (reflectZero m x) 0 < 0 := by simp [hgt]
    have hnot : ¬(0 < (reflectZero m x) 0) := not_lt.mpr hneg.le
    simp only [oddExtendFun, hgt, ↓reduceDIte, hnot, hneg, reflectZero_involutive]

private theorem abs_oddExtendFun_le (r : HolderSpace α (HalfSpace m) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    |oddExtendFun r x| ≤ ‖r‖ := by
  unfold oddExtendFun
  split_ifs with hx hx'
  · simpa only [Real.norm_eq_abs] using r.norm_apply_le ⟨x, mem_sdHalf.mpr hx⟩
  · rw [abs_neg]
    simpa only [Real.norm_eq_abs] using r.norm_apply_le _
  · rw [abs_zero]; exact norm_nonneg r

private theorem holderWith_oddExtendFun {A : ℝ} (hA : 0 ≤ A)
    (r : HolderSpace α (HalfSpace m) ℝ)
    (hvan : ∀ x (hx : x ∈ HalfSpace m), |r ⟨x, hx⟩| ≤ A * (x 0) ^ (α : ℝ)) :
    HolderWith ((‖r‖ + 2 * A).toNNReal) α (oddExtendFun r) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hsub_pos : ∀ (u v : EuclideanSpace ℝ (Fin (m + 1))) (hu : 0 < u 0) (hv : 0 < v 0),
      |r ⟨u, mem_sdHalf.mpr hu⟩ - r ⟨v, mem_sdHalf.mpr hv⟩| ≤
        (‖r‖ + 2 * A) * ‖u - v‖ ^ (α : ℝ) := fun u v hu hv ↦ by
    have hH :=
      r.holderWith_nnnorm.dist_le ⟨u, mem_sdHalf.mpr hu⟩ ⟨v, mem_sdHalf.mpr hv⟩
    have h1 : |r ⟨u, mem_sdHalf.mpr hu⟩ - r ⟨v, mem_sdHalf.mpr hv⟩| ≤
        ‖r‖ * ‖u - v‖ ^ (α : ℝ) := by
      simpa only [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs, coe_nnNorm]
        using hH
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hcross : ∀ (u v : EuclideanSpace ℝ (Fin (m + 1))) (hu : 0 < u 0) (hv : v 0 < 0),
      |r ⟨u, mem_sdHalf.mpr hu⟩ +
        r ⟨reflectZero m v, mem_sdHalf.mpr (by simp [hv])⟩| ≤
        (‖r‖ + 2 * A) * ‖u - v‖ ^ (α : ℝ) := fun u v hu hv ↦ by
    have huv : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    have hdiff : u 0 - v 0 ≤ ‖u - v‖ := (le_abs_self _).trans huv
    have hu_le : u 0 ≤ ‖u - v‖ := by linarith
    have hv_le : -v 0 ≤ ‖u - v‖ := by linarith
    have h1 : |r ⟨u, mem_sdHalf.mpr hu⟩| ≤ A * ‖u - v‖ ^ (α : ℝ) :=
      (hvan u (mem_sdHalf.mpr hu)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu.le hu_le α.coe_nonneg) hA)
    have h2 : |r ⟨reflectZero m v, mem_sdHalf.mpr (by simp [hv])⟩| ≤
        A * ‖u - v‖ ^ (α : ℝ) := by
      have h := hvan (reflectZero m v) (mem_sdHalf.mpr (by simp [hv]))
      have hrp : ((reflectZero m v) 0) ^ (α : ℝ) = (-v 0) ^ (α : ℝ) := by
        rw [reflectZero_apply_zero]
      rw [hrp] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hv_le α.coe_nonneg) hA)
    have htri := abs_add_le (r ⟨u, mem_sdHalf.mpr hu⟩)
      (r ⟨reflectZero m v, mem_sdHalf.mpr (by simp [hv])⟩)
    have hnn : 0 ≤ ‖r‖ * ‖u - v‖ ^ (α : ℝ) := by positivity
    linarith
  have hbdry : ∀ (u v : EuclideanSpace ℝ (Fin (m + 1))) (hu : 0 < u 0) (hv : v 0 = 0),
      |r ⟨u, mem_sdHalf.mpr hu⟩| ≤
        (‖r‖ + 2 * A) * ‖u - v‖ ^ (α : ℝ) := fun u v hu hv ↦ by
    have huv : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    rw [hv, sub_zero, abs_of_pos hu] at huv
    calc |r ⟨u, mem_sdHalf.mpr hu⟩| ≤ A * (u 0) ^ (α : ℝ) :=
          hvan u (mem_sdHalf.mpr hu)
      _ ≤ A * ‖u - v‖ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le huv α.coe_nonneg) hA
      _ ≤ (‖r‖ + 2 * A) * ‖u - v‖ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg r]) (by positivity)
  rcases lt_trichotomy (x 0) 0 with hxlt | hxeq | hxgt <;>
    rcases lt_trichotomy (y 0) 0 with hylt | hyeq | hygt
  · have hnx : ¬(0 < x 0) := not_lt.mpr hxlt.le
    have hny : ¬(0 < y 0) := not_lt.mpr hylt.le
    simp only [oddExtendFun, hnx, hny, hxlt, hylt, ↓reduceDIte]
    rw [show -r ⟨reflectZero m x, _⟩ - -r ⟨reflectZero m y, _⟩ =
        -(r ⟨reflectZero m x, _⟩ - r ⟨reflectZero m y, _⟩) by ring, abs_neg]
    have hnorm : ‖reflectZero m x - reflectZero m y‖ = ‖x - y‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    simpa only [hnorm] using hsub_pos (reflectZero m x) (reflectZero m y)
      (by simp [hxlt]) (by simp [hylt])
  · have hnx : ¬(0 < x 0) := not_lt.mpr hxlt.le
    simp only [oddExtendFun, hnx, hxlt, hyeq, lt_self_iff_false, ↓reduceDIte, sub_zero, abs_neg]
    have hnorm : ‖reflectZero m x - y‖ = ‖x - y‖ := by
      calc ‖reflectZero m x - y‖ = ‖reflectZero m x - reflectZero m y‖ := by
            rw [reflectZero_eq_self_of_zero hyeq]
        _ = ‖x - y‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
    simpa only [hnorm] using hbdry (reflectZero m x) y (by simp [hxlt]) hyeq
  · have hnx : ¬(0 < x 0) := not_lt.mpr hxlt.le
    simp only [oddExtendFun, hnx, hxlt, hygt, ↓reduceDIte]
    rw [show -r ⟨reflectZero m x, _⟩ - r ⟨y, _⟩ =
        -(r ⟨y, _⟩ + r ⟨reflectZero m x, _⟩) by ring, abs_neg, norm_sub_rev]
    exact hcross y x hygt hxlt
  · have hny : ¬(0 < y 0) := not_lt.mpr hylt.le
    simp only [oddExtendFun, hxeq, lt_self_iff_false, hny, hylt, ↓reduceDIte, zero_sub, neg_neg]
    have hnorm : ‖reflectZero m y - x‖ = ‖x - y‖ := by
      calc ‖reflectZero m y - x‖ = ‖reflectZero m y - reflectZero m x‖ := by
            rw [reflectZero_eq_self_of_zero hxeq]
        _ = ‖y - x‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
        _ = ‖x - y‖ := norm_sub_rev y x
    simpa only [hnorm] using hbdry (reflectZero m y) x (by simp [hylt]) hxeq
  · simp only [oddExtendFun, hxeq, hyeq, lt_self_iff_false, ↓reduceDIte, sub_self, abs_zero]
    positivity
  · simp only [oddExtendFun, hxeq, lt_self_iff_false, hygt, ↓reduceDIte, zero_sub, abs_neg]
    rw [norm_sub_rev]
    exact hbdry y x hygt hxeq
  · have hny : ¬(0 < y 0) := not_lt.mpr hylt.le
    simp only [oddExtendFun, hxgt, hny, hylt, ↓reduceDIte]
    rw [sub_neg_eq_add]
    exact hcross x y hxgt hylt
  · simp only [oddExtendFun, hxgt, hyeq, lt_self_iff_false, ↓reduceDIte, sub_zero]
    exact hbdry x y hxgt hyeq
  · simp only [oddExtendFun, hxgt, hygt, ↓reduceDIte]
    exact hsub_pos x y hxgt hygt

/-- Bundled `HolderSpace` odd extension of `r : HolderSpace α (HalfSpace m) ℝ` vanishing at rate
`(x 0)^α` at the boundary. -/
private def oddExtendHolder (hα : 0 < α) {A : ℝ} (hA : 0 ≤ A)
    (r : HolderSpace α (HalfSpace m) ℝ)
    (hvan : ∀ x (hx : x ∈ HalfSpace m), |r ⟨x, hx⟩| ≤ A * (x 0) ^ (α : ℝ)) :
    HolderSpace α (EuclideanSpace ℝ (Fin (m + 1))) ℝ :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (oddExtendFun r)
      ((holderWith_oddExtendFun hA r hvan).continuous hα) ‖r‖ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_oddExtendFun_le r x)
    (holderWith_oddExtendFun hA r hvan).memHolder

private theorem oddExtendHolder_apply (hα : 0 < α) {A : ℝ} (hA : 0 ≤ A)
    (r : HolderSpace α (HalfSpace m) ℝ)
    (hvan : ∀ x (hx : x ∈ HalfSpace m), |r ⟨x, hx⟩| ≤ A * (x 0) ^ (α : ℝ))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    oddExtendHolder hα hA r hvan x = oddExtendFun r x :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

private theorem norm_oddExtendHolder_le (hα : 0 < α) {A : ℝ} (hA : 0 ≤ A)
    (r : HolderSpace α (HalfSpace m) ℝ)
    (hvan : ∀ x (hx : x ∈ HalfSpace m), |r ⟨x, hx⟩| ≤ A * (x 0) ^ (α : ℝ)) :
    ‖oddExtendHolder hα hA r hvan‖ ≤ 2 * ‖r‖ + 2 * A := by
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg r)
    (fun x ↦ by rw [oddExtendHolder_apply, Real.norm_eq_abs]; exact abs_oddExtendFun_le r x)
    (fun x y ↦ by
      rw [oddExtendHolder_apply, oddExtendHolder_apply]
      exact holderWith_oddExtendFun hA r hvan x y)).trans ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith

/-- Restrict an odd whole-space `C_b^{2,α}` function to `DirichletC2AlphaSpace` on
`HalfSpace m`. -/
private def restrictOddToHalfSpace (hα : 0 < α)
    (w : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (hodd : ∀ x, w (reflectZero m x) = -w x) :
    DirichletC2AlphaSpace α (isOpen_sdHalf m) :=
  DirichletC2AlphaSpace.mkOfContDiffOn hα
    w.contDiff.continuous.continuousOn
    w.contDiff.contDiffOn
    (fun z hz ↦ by
      have hz0 : z 0 = 0 := mem_frontier_halfSpace.mp hz
      have h := hodd z
      rw [reflectZero_eq_self_of_zero hz0] at h
      linarith)
    (fun x _ ↦ by
      simpa only [Real.norm_eq_abs] using w.norm_apply_le x)
    (fun x _ ↦ by
      have h := w.norm_iteratedFDeriv_apply_le (by decide : 1 ≤ 2) x
      rwa [norm_iteratedFDeriv_one] at h)
    (fun x _ ↦ w.norm_iteratedFDeriv_apply_le le_rfl x)
    (K := ‖w‖₊)
    (fun x _ y _ ↦
      (w.memHolder_iteratedFDeriv.holderWith.mono
        (show nnHolderNorm α
            (iteratedFDeriv ℝ 2 (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) ≤ ‖w‖₊
          from NNReal.coe_le_coe.mp (by simpa [coe_nnNorm] using
            w.nnHolderNorm_iteratedFDeriv_le))) x y)

private theorem restrictOddToHalfSpace_apply (hα : 0 < α)
    (w : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (hodd : ∀ x, w (reflectZero m x) = -w x)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure (HalfSpace m)) :
    restrictOddToHalfSpace hα w hodd x = w x :=
  DirichletC2AlphaSpace.mkOfContDiffOn_apply hα _ _ _ _ _ _ _ hx

private theorem norm_restrictOddToHalfSpace_le (hα : 0 < α)
    (w : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (hodd : ∀ x, w (reflectZero m x) = -w x) :
    ‖restrictOddToHalfSpace hα w hodd‖ ≤ 2 * ‖w‖ := by
  refine (DirichletC2AlphaSpace.norm_mkOfContDiffOn_le hα _ _ _
    (norm_nonneg w) (norm_nonneg w) (norm_nonneg w) _ _ _ _).trans ?_
  have h1 : ‖w‖ ≤ 2 * ‖w‖ := by linarith [norm_nonneg w]
  have h2 : ‖w‖ + (‖w‖₊ : ℝ) ≤ 2 * ‖w‖ := by simp only [coe_nnNorm]; linarith
  exact max_le h1 (max_le h1 h2)

/-- Existence of the bounded linear half-space Dirichlet resolvent `(Δ - 1)⁻¹`. -/
private theorem exists_halfSpaceResolventL (m : ℕ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ R : HolderSpace α (HalfSpace m) ℝ →L[ℝ]
        DirichletC2AlphaSpace α (isOpen_sdHalf m),
      ∀ (g : HolderSpace α (HalfSpace m) ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
        (hx : x ∈ HalfSpace m),
        Δ (R g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - R g x = g ⟨x, hx⟩ := by
  obtain ⟨L_lift, C_rem, hC_rem, hrem⟩ := exists_boundaryLiftL m hα hα1
  let W_res := wholeSpaceResolventL (m := m + 1) hα hα1
  let L_op := halfSpaceLapSubIdL (m := m) hα hα1
  let R_rem : HolderSpace α (HalfSpace m) ℝ →L[ℝ] HolderSpace α (HalfSpace m) ℝ :=
    ContinuousLinearMap.id ℝ _ - L_op.comp L_lift
  have hR_rem_van : ∀ (g : HolderSpace α (HalfSpace m) ℝ)
      (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ HalfSpace m),
      |R_rem g ⟨x, hx⟩| ≤ C_rem * ‖g‖ * (x 0) ^ (α : ℝ) := by
    intro g x hx
    have hval : R_rem g ⟨x, hx⟩ =
        -(Δ (L_lift g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
          L_lift g x - g ⟨x, hx⟩) := by
      simp only [R_rem, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, HolderSpace.sub_apply, L_op, halfSpaceLapSubIdL_apply]
      ring
    rw [hval, abs_neg]
    exact hrem g hx
  set K_odd : ℝ := 2 * ‖R_rem‖ + 2 * C_rem
  have hK_odd : 0 ≤ K_odd := by positivity
  let oddExtL : HolderSpace α (HalfSpace m) ℝ →L[ℝ]
      HolderSpace α (EuclideanSpace ℝ (Fin (m + 1))) ℝ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ oddExtendHolder hα (mul_nonneg hC_rem (norm_nonneg g)) (R_rem g)
          (hR_rem_van g)
        map_add' := fun g₁ g₂ ↦ by
          ext x
          rw [HolderSpace.add_apply, oddExtendHolder_apply, oddExtendHolder_apply,
            oddExtendHolder_apply, map_add]
          by_cases hx : 0 < x 0
          · simp [oddExtendFun, hx]
          · by_cases hx' : x 0 < 0
            · simp [oddExtendFun, hx, hx']; ring
            · simp [oddExtendFun, hx, hx']
        map_smul' := fun c g ↦ by
          ext x
          rw [RingHom.id_apply, HolderSpace.smul_apply, oddExtendHolder_apply,
            oddExtendHolder_apply, map_smul, smul_eq_mul]
          by_cases hx : 0 < x 0
          · simp [oddExtendFun, hx]
          · by_cases hx' : x 0 < 0
            · simp [oddExtendFun, hx, hx']
            · simp [oddExtendFun, hx, hx'] }
      K_odd
      (fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine (norm_oddExtendHolder_le hα _ _ _).trans ?_
        have hr : ‖R_rem g‖ ≤ ‖R_rem‖ * ‖g‖ := R_rem.le_opNorm g
        simp only [K_odd]
        nlinarith)
  have hodd_ext_apply : ∀ g x, oddExtL g x = oddExtendFun (R_rem g) x := fun g x ↦
    oddExtendHolder_apply hα (mul_nonneg hC_rem (norm_nonneg g)) (R_rem g) (hR_rem_van g) x
  have hodd_ext : ∀ g x, oddExtL g (reflectZero m x) = -oddExtL g x := fun g x ↦ by
    rw [hodd_ext_apply, hodd_ext_apply]
    exact oddExtendFun_reflectZero (R_rem g) x
  have hodd_w : ∀ g x, W_res (oddExtL g) (reflectZero m x) = -W_res (oddExtL g) x := fun g x ↦
    wholeSpaceResolventL_comp_linearIsometryEquiv_neg hα hα1 (reflectZero m)
      (hodd_ext g) x
  let sol1L : HolderSpace α (HalfSpace m) ℝ →L[ℝ]
      DirichletC2AlphaSpace α (isOpen_sdHalf m) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ restrictOddToHalfSpace hα (W_res (oddExtL g)) (hodd_w g)
        map_add' := fun g₁ g₂ ↦ by
          apply DirichletC2AlphaSpace.ext
          intro x hx
          rw [DirichletC2AlphaSpace.add_apply, restrictOddToHalfSpace_apply _ _ _ hx,
            restrictOddToHalfSpace_apply _ _ _ hx, restrictOddToHalfSpace_apply _ _ _ hx,
            map_add, map_add, CkHolderSpace.coe_add, Pi.add_apply]
        map_smul' := fun c g ↦ by
          apply DirichletC2AlphaSpace.ext
          intro x hx
          rw [RingHom.id_apply, DirichletC2AlphaSpace.smul_apply,
            restrictOddToHalfSpace_apply _ _ _ hx, restrictOddToHalfSpace_apply _ _ _ hx,
            map_smul, map_smul, CkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul] }
      (2 * ‖W_res‖ * ‖oddExtL‖)
      (fun g ↦ by
        calc ‖restrictOddToHalfSpace hα (W_res (oddExtL g)) (hodd_w g)‖
            ≤ 2 * ‖W_res (oddExtL g)‖ := norm_restrictOddToHalfSpace_le hα _ _
          _ ≤ 2 * (‖W_res‖ * ‖oddExtL g‖) := by gcongr; exact W_res.le_opNorm _
          _ ≤ 2 * (‖W_res‖ * (‖oddExtL‖ * ‖g‖)) := by
              gcongr; exact oddExtL.le_opNorm _
          _ = 2 * ‖W_res‖ * ‖oddExtL‖ * ‖g‖ := by ring)
  have hsol1_apply : ∀ g {z}, z ∈ closure (HalfSpace m) →
      sol1L g z = W_res (oddExtL g) z := fun g {_} hz ↦
    restrictOddToHalfSpace_apply hα (W_res (oddExtL g)) (hodd_w g) hz
  refine ⟨sol1L + L_lift, fun g x hx ↦ ?_⟩
  have hlap1 : Δ (sol1L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
      Δ (W_res (oddExtL g) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    rw [laplacian_eq_sum_single, laplacian_eq_sum_single]
    have hfd1 : fderiv ℝ (sol1L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x]
        fderiv ℝ (W_res (oddExtL g) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
      Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hx) fun y hy ↦ by
        have h0 : (sol1L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 y]
            (W_res (oddExtL g) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
          Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hy) fun z hz ↦
            hsol1_apply g (subset_closure hz)
        exact h0.fderiv_eq
    rw [hfd1.fderiv_eq]
  have hlap_add : Δ ((sol1L + L_lift) g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
      Δ (sol1L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
        Δ (L_lift g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    have hfun : ((sol1L + L_lift) g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =
        (sol1L g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) +
          (L_lift g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      funext y
      simp only [add_apply, DirichletC2AlphaSpace.add_apply, Pi.add_apply]
    rw [hfun]
    exact ((sol1L g).contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds hx)).laplacian_add
      ((L_lift g).contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds hx))
  have hpde1 : Δ (W_res (oddExtL g) : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
      W_res (oddExtL g) x = oddExtL g x :=
    laplacian_sub_wholeSpaceResolventL hα hα1 (oddExtL g) x
  have hodd_pos : oddExtL g x = R_rem g ⟨x, hx⟩ := by
    rw [hodd_ext_apply]
    simp [oddExtendFun, mem_sdHalf.mp hx]
  have hR_val : R_rem g ⟨x, hx⟩ =
      g ⟨x, hx⟩ -
        (Δ (L_lift g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - L_lift g x) := by
    simp [R_rem, L_op, halfSpaceLapSubIdL_apply]
  have h1x : sol1L g x = W_res (oddExtL g) x := hsol1_apply g (subset_closure hx)
  have haddx : (sol1L + L_lift) g x = sol1L g x + L_lift g x := by
    simp [add_apply, DirichletC2AlphaSpace.add_apply]
  rw [hlap_add, hlap1, haddx, h1x]
  linarith [hpde1, hodd_pos, hR_val]

/-- **Half-space `C^{2,α}` Dirichlet resolvent** `(Δ - 1)⁻¹` as a bounded linear map
`HolderSpace α (HalfSpace m) ℝ →L[ℝ] DirichletC2AlphaSpace α (isOpen_sdHalf m)`. -/
def halfSpaceResolventL (hα : 0 < α) (hα1 : α < 1) :
    HolderSpace α (HalfSpace m) ℝ →L[ℝ] DirichletC2AlphaSpace α (isOpen_sdHalf m) :=
  Classical.choose (exists_halfSpaceResolventL m hα hα1)

/-- Pointwise PDE identity: `u = halfSpaceResolventL hα hα1 g` solves `Δ u - u = g` on
`HalfSpace m`. -/
theorem laplacian_sub_halfSpaceResolventL (hα : 0 < α) (hα1 : α < 1)
    (g : HolderSpace α (HalfSpace m) ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ HalfSpace m) :
    Δ (halfSpaceResolventL hα hα1 g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x -
      halfSpaceResolventL hα hα1 g x = g ⟨x, hx⟩ :=
  Classical.choose_spec (exists_halfSpaceResolventL m hα hα1) g hx

end HalfSpaceResolvent

end TauCeti.PDE
