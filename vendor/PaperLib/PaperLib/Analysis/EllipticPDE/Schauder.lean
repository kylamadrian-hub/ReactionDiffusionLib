module

public import TauCeti.Analysis.Holder.Bilinear
public import TauCeti.Analysis.Holder.Two
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Analysis.EllipticPDE.MaximumPrinciple
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.LowerOrder
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-!
# Bundled `C^{2,α}` Elliptic Operators and Global Coercive Schauder Estimates

This module constructs continuous linear coordinate-derivative embeddings and the bundled
second-order elliptic operator `TauCeti.PDE.c2HolderEllipticOperatorL` on the Banach space
`C2HolderSpace α (EuclideanSpace ℝ ι) ℝ`, establishes explicit operator norm and Lipschitz
coefficient perturbation bounds, proves uncoerced and coercive global `C^{2,α}` Schauder estimates
and injectivity on `ℝ^{n+1}`, derives the boundary-controlled interior `C^{2,α}` Schauder estimate
on bounded open domains, and exhibits active coercive and sharpness witnesses.

## Main declarations

* `TauCeti.PDE.valueHolderL`, `TauCeti.PDE.fderivHolderL`,
  `TauCeti.PDE.partialFDerivHolderL`, `TauCeti.PDE.secondPartialFDerivHolderL`: continuous linear
  embeddings from `C2HolderSpace` into `HolderSpace` with explicit operator norm bounds
  (`≤ 3`, `≤ 3`, `≤ 3`, and `≤ 1`).
* `TauCeti.PDE.c2HolderEllipticOperatorL`: bundled continuous linear second-order elliptic operator
  from `C2HolderSpace α (EuclideanSpace ℝ ι) ℝ` to `HolderSpace α (EuclideanSpace ℝ ι) ℝ`, together
  with operator norm and Lipschitz coefficient perturbation bounds.
* `TauCeti.PDE.exists_norm_c2HolderSpace_le_of_uniformlyEllipticOn`: uncoerced global
  `C2HolderSpace` Schauder a priori estimate on `ℝ^{n+1}`.
* `TauCeti.PDE.exists_norm_c2HolderSpace_le_c2HolderEllipticOperatorL`: coercive global
  `C2HolderSpace` Schauder estimate without lower-order solution norms, implying injectivity and
  global Lipschitz stability (`TauCeti.PDE.injective_c2HolderEllipticOperatorL`).
* `TauCeti.PDE.exists_abs_le_and_holderOnWith_iteratedFDeriv_two_closedBall`: boundary-controlled
  interior `C^{2,α}` Schauder estimate on bounded open domains.
* `TauCeti.PDE.norm_const_one_and_c2HolderEllipticOperatorL_neg_one`,
  `TauCeti.PDE.not_exists_norm_le_mul_norm_c2HolderEllipticOperatorL_zero`: active coercive witness
  at `c = -1` and sharpness counterexample at `c = 0`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Matrix Metric Set RealInnerProductSpace
open scoped NNReal BoundedContinuousFunction

/-! ### Bundled continuous linear elliptic operator on `C2HolderSpace` -/

section C2HolderOperator

/-- A differentiable map on a normed space bounded by `M` with derivative bounded by `M` is
globally `α`-Hölder with constant `2 * M` for every `α ≤ 1`. -/
private theorem holderWith_two_mul_of_norm_le_of_norm_fderiv_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {M α : ℝ≥0} (hα : α ≤ 1) (hg : Differentiable ℝ g)
    (hg0 : ∀ x, ‖g x‖ ≤ M) (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ M) :
    HolderWith (2 * M) α g := by
  have hlip : LipschitzWith M g := lipschitzWith_of_nnNorm_fderiv_le hg fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact hg1 x
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rcases le_or_gt (dist x y) 1 with hxy | hxy
  · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
    · have hgx : dist (g x) (g y) ≤ (M : ℝ) * dist x y := hlip.dist_le_mul x y
      rw [← hd0, mul_zero] at hgx
      exact hgx.trans (by positivity)
    · calc dist (g x) (g y) ≤ (M : ℝ) * dist x y := hlip.dist_le_mul x y
        _ ≤ (M : ℝ) * dist x y ^ (α : ℝ) := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_ge hdpos hxy (NNReal.coe_le_coe.mpr hα)
        _ ≤ ((2 * M : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast
          gcongr
          linarith [M.coe_nonneg]
  · calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm (g x) (g y)
      _ ≤ (M : ℝ) + M := add_le_add (hg0 x) (hg0 y)
      _ = ((2 * M : ℝ≥0) : ℝ) * 1 := by push_cast; ring
      _ ≤ ((2 * M : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        gcongr
        exact Real.one_le_rpow hxy.le α.coe_nonneg

section GeneralEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}

private theorem holderWith_toBoundedContinuousFunction (hα : α ≤ 1) (u : C2HolderSpace α E F) :
    HolderWith (2 * ‖u‖₊) α (u.toBoundedContinuousFunction : E → F) := by
  have hcoe : (u.toBoundedContinuousFunction : E → F) = u :=
    funext u.toBoundedContinuousFunction_apply
  rw [hcoe]
  exact holderWith_two_mul_of_norm_le_of_norm_fderiv_le hα u.differentiable
    (fun x ↦ by
      rw [← u.toBoundedContinuousFunction_apply x, coe_nnNorm]
      exact (u.toBoundedContinuousFunction.norm_coe_le_norm x).trans
        u.norm_toBoundedContinuousFunction_le)
    (fun x ↦ by
      rw [u.fderiv_eq x, coe_nnNorm]
      exact (u.fderiv.norm_coe_le_norm x).trans u.norm_fderiv_le)

/-- Continuous linear embedding of `C2HolderSpace α E F` into `HolderSpace α E F` for `α ≤ 1`,
with operator norm at most `3`. -/
def valueHolderL (hα : α ≤ 1) : C2HolderSpace α E F →L[ℝ] HolderSpace α E F :=
  LinearMap.mkContinuous
    { toFun u := HolderSpace.ofBoundedContinuousFunction u.toBoundedContinuousFunction
        (holderWith_toBoundedContinuousFunction hα u).memHolder
      map_add' u v := HolderSpace.ext fun x ↦ by simp
      map_smul' r u := HolderSpace.ext fun x ↦ by simp }
    3 fun u ↦ by
      have hH := holderWith_toBoundedContinuousFunction hα u
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖u‖) (K := 2 * ‖u‖₊)
        (norm_nonneg u) (fun x ↦ ?_) ?_).trans ?_
      · rw [HolderSpace.ofBoundedContinuousFunction_apply]
        exact (u.toBoundedContinuousFunction.norm_coe_le_norm x).trans
          u.norm_toBoundedContinuousFunction_le
      · convert hH using 1
        funext x
        exact HolderSpace.ofBoundedContinuousFunction_apply _ _ x
      · push_cast
        linarith

/-- Composing `valueHolderL` with the forgetful map to bounded continuous functions recovers
`C2HolderSpace.valueL`. -/
theorem valueHolderL_def (hα : α ≤ 1) :
    HolderSpace.toBoundedContinuousFunctionCLM.comp (valueHolderL (E := E) (F := F) hα) =
      C2HolderSpace.valueL := by
  ext u x
  simp [valueHolderL]

/-- The underlying bounded continuous function of `valueHolderL hα u` is
`u.toBoundedContinuousFunction`. -/
@[simp, grind =]
theorem toBoundedContinuousFunction_valueHolderL (hα : α ≤ 1) (u : C2HolderSpace α E F) :
    (valueHolderL hα u).toBoundedContinuousFunction = u.toBoundedContinuousFunction := by
  simp [valueHolderL]

/-- Pointwise evaluation of `valueHolderL hα u` agrees with `u`. -/
@[simp, grind =]
theorem valueHolderL_apply (hα : α ≤ 1) (u : C2HolderSpace α E F) (x : E) :
    valueHolderL hα u x = u x := by
  simp [valueHolderL]

/-- The value embedding `C2HolderSpace α E F →L[ℝ] HolderSpace α E F` has operator norm at most
`3`. -/
theorem norm_valueHolderL_le (hα : α ≤ 1) :
    ‖valueHolderL (E := E) (F := F) hα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Every `u : C2HolderSpace α E F` (`α ≤ 1`) has `HolderSpace` norm at most `3 * ‖u‖`. -/
theorem norm_valueHolderL_apply_le (hα : α ≤ 1) (u : C2HolderSpace α E F) :
    ‖valueHolderL hα u‖ ≤ 3 * ‖u‖ :=
  (valueHolderL hα).le_of_opNorm_le (norm_valueHolderL_le hα) u

private theorem holderWith_fderiv (hα : α ≤ 1) (u : C2HolderSpace α E F) :
    HolderWith (2 * ‖u‖₊) α (u.fderiv : E → E →L[ℝ] F) :=
  holderWith_two_mul_of_norm_le_of_norm_fderiv_le hα
    (fun x ↦ (u.hasFDerivAt_fderiv x).differentiableAt)
    (fun x ↦ by
      rw [coe_nnNorm]
      exact (u.fderiv.norm_coe_le_norm x).trans u.norm_fderiv_le)
    (fun x ↦ by
      rw [u.fderiv_fderiv_eq x, coe_nnNorm]
      exact (u.secondFDeriv.norm_apply_le x).trans u.norm_secondFDeriv_le)

/-- Continuous linear map sending `u : C2HolderSpace α E F` to its first Fréchet derivative in
`HolderSpace α E (E →L[ℝ] F)` for `α ≤ 1`, with operator norm at most `3`. -/
def fderivHolderL (hα : α ≤ 1) :
    C2HolderSpace α E F →L[ℝ] HolderSpace α E (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun u := HolderSpace.ofBoundedContinuousFunction u.fderiv
        (holderWith_fderiv hα u).memHolder
      map_add' u v := HolderSpace.ext fun x ↦ by simp
      map_smul' r u := HolderSpace.ext fun x ↦ by simp }
    3 fun u ↦ by
      have hH := holderWith_fderiv hα u
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖u‖) (K := 2 * ‖u‖₊)
        (norm_nonneg u) (fun x ↦ ?_) ?_).trans ?_
      · rw [HolderSpace.ofBoundedContinuousFunction_apply]
        exact (u.fderiv.norm_coe_le_norm x).trans u.norm_fderiv_le
      · convert hH using 1
        funext x
        exact HolderSpace.ofBoundedContinuousFunction_apply _ _ x
      · push_cast
        linarith

/-- Composing `fderivHolderL` with the forgetful map to bounded continuous functions recovers
`C2HolderSpace.fderivL`. -/
theorem fderivHolderL_def (hα : α ≤ 1) :
    HolderSpace.toBoundedContinuousFunctionCLM.comp (fderivHolderL (E := E) (F := F) hα) =
      C2HolderSpace.fderivL := by
  ext u x
  simp [fderivHolderL]

/-- The underlying bounded continuous function of `fderivHolderL hα u` is `u.fderiv`. -/
@[simp, grind =]
theorem toBoundedContinuousFunction_fderivHolderL (hα : α ≤ 1) (u : C2HolderSpace α E F) :
    (fderivHolderL hα u).toBoundedContinuousFunction = u.fderiv := by
  simp [fderivHolderL]

/-- Pointwise evaluation of `fderivHolderL hα u` agrees with `u.fderiv`. -/
@[simp, grind =]
theorem fderivHolderL_apply (hα : α ≤ 1) (u : C2HolderSpace α E F) (x : E) :
    fderivHolderL hα u x = u.fderiv x := by
  simp [fderivHolderL]

/-- The first-derivative map `fderivHolderL hα` has operator norm at most `3`. -/
theorem norm_fderivHolderL_le (hα : α ≤ 1) :
    ‖fderivHolderL (E := E) (F := F) hα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end GeneralEmbeddings

section EuclideanOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ≥0}

/-- First partial derivative `x ↦ Du(x)(eᵢ)` as a continuous linear map from
`C2HolderSpace α (EuclideanSpace ℝ ι) ℝ` to `HolderSpace α (EuclideanSpace ℝ ι) ℝ` (`α ≤ 1`). -/
def partialFDerivHolderL (hα : α ≤ 1) (i : ι) :
    C2HolderSpace α (EuclideanSpace ℝ ι) ℝ →L[ℝ] HolderSpace α (EuclideanSpace ℝ ι) ℝ :=
  (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))).comp
    (fderivHolderL hα)

/-- Definitional equation for `TauCeti.PDE.partialFDerivHolderL`. -/
theorem partialFDerivHolderL_def (hα : α ≤ 1) (i : ι) :
    partialFDerivHolderL (ι := ι) hα i =
      (HolderSpace.compLeftL
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))).comp
          (fderivHolderL hα) := by
  rfl

/-- Pointwise evaluation of `partialFDerivHolderL hα i u` equals the `i`-th partial derivative
`Du(x)(eᵢ)`. -/
@[simp, grind =]
theorem partialFDerivHolderL_apply (hα : α ≤ 1) (i : ι)
    (u : C2HolderSpace α (EuclideanSpace ℝ ι) ℝ) (x : EuclideanSpace ℝ ι) :
    partialFDerivHolderL hα i u x =
      fderiv ℝ (u : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single i 1) := by
  simp [partialFDerivHolderL]

/-- Each first partial derivative map `partialFDerivHolderL hα i` has operator norm at most `3`. -/
theorem norm_partialFDerivHolderL_le (hα : α ≤ 1) (i : ι) :
    ‖partialFDerivHolderL (ι := ι) hα i‖ ≤ 3 := by
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i
  have hev : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simpa [h1] using L.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  have hcomp : ‖HolderSpace.compLeftL (α := α) (X := EuclideanSpace ℝ ι)
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))‖ ≤ 1 :=
    (HolderSpace.norm_compLeftL_le _).trans hev
  calc ‖partialFDerivHolderL (ι := ι) hα i‖
      ≤ ‖HolderSpace.compLeftL (α := α) (X := EuclideanSpace ℝ ι)
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))‖ *
          ‖fderivHolderL (E := EuclideanSpace ℝ ι) (F := ℝ) hα‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 3 := mul_le_mul hcomp (norm_fderivHolderL_le hα) (norm_nonneg _) zero_le_one
    _ = 3 := one_mul 3

/-- Every partial derivative `partialFDerivHolderL hα i u` has `HolderSpace` norm at most
`3 * ‖u‖`. -/
theorem norm_partialFDerivHolderL_apply_le (hα : α ≤ 1) (i : ι)
    (u : C2HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    ‖partialFDerivHolderL hα i u‖ ≤ 3 * ‖u‖ :=
  (partialFDerivHolderL hα i).le_of_opNorm_le (norm_partialFDerivHolderL_le hα i) u

/-- Second partial derivative `x ↦ D²u(x)(eᵢ, eⱼ)` as a continuous linear map from
`C2HolderSpace α (EuclideanSpace ℝ ι) ℝ` to `HolderSpace α (EuclideanSpace ℝ ι) ℝ`. -/
def secondPartialFDerivHolderL (i j : ι) :
    C2HolderSpace α (EuclideanSpace ℝ ι) ℝ →L[ℝ] HolderSpace α (EuclideanSpace ℝ ι) ℝ :=
  (HolderSpace.compLeftL
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ))))).comp C2HolderSpace.secondFDerivL

/-- Definitional equation for `TauCeti.PDE.secondPartialFDerivHolderL`. -/
theorem secondPartialFDerivHolderL_def (i j : ι) :
    secondPartialFDerivHolderL (α := α) i j =
      (HolderSpace.compLeftL
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
            (EuclideanSpace.single i (1 : ℝ))))).comp C2HolderSpace.secondFDerivL := by
  rfl

/-- Pointwise evaluation of `secondPartialFDerivHolderL i j u` equals the `(i, j)`-th second
partial derivative `D²u(x)(eᵢ, eⱼ)`. -/
@[simp, grind =]
theorem secondPartialFDerivHolderL_apply (i j : ι)
    (u : C2HolderSpace α (EuclideanSpace ℝ ι) ℝ) (x : EuclideanSpace ℝ ι) :
    secondPartialFDerivHolderL i j u x =
      fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ ι → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp only [secondPartialFDerivHolderL, ContinuousLinearMap.comp_apply,
    HolderSpace.compLeftL_apply, C2HolderSpace.secondFDerivL_apply,
    ContinuousLinearMap.apply_apply]
  rw [u.fderiv_eq_fderiv, u.fderiv_fderiv_eq x]

/-- Each second partial derivative map `secondPartialFDerivHolderL i j` has operator norm at most
`1`. -/
theorem norm_secondPartialFDerivHolderL_le (i j : ι) :
    ‖secondPartialFDerivHolderL (α := α) i j‖ ≤ 1 := by
  have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i
  have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 j
  set ev : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
        (EuclideanSpace.single i (1 : ℝ)))
  have hev : ‖ev‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ by
      simpa [ev, hi, hj] using
        B.le_opNorm₂ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hsec : ‖C2HolderSpace.secondFDerivL (α := α) (E := EuclideanSpace ℝ ι) (F := ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simpa using u.norm_secondFDeriv_le
  calc ‖secondPartialFDerivHolderL (α := α) i j‖
      ≤ ‖HolderSpace.compLeftL (α := α) (X := EuclideanSpace ℝ ι) ev‖ *
          ‖C2HolderSpace.secondFDerivL (α := α) (E := EuclideanSpace ℝ ι) (F := ℝ)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul ((HolderSpace.norm_compLeftL_le ev).trans hev) hsec (norm_nonneg _)
        zero_le_one
    _ = 1 := one_mul 1

/-- Bundled continuous linear second-order elliptic operator on `C2HolderSpace`:
`L_{a,b,c} u (x) = ∑ i, ∑ j, aᵢⱼ(x) D²u(x)(eᵢ, eⱼ) + ∑ i, bᵢ(x) Du(x)(eᵢ) + c(x) u(x)`. -/
def c2HolderEllipticOperatorL (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    C2HolderSpace α (EuclideanSpace ℝ ι) ℝ →L[ℝ] HolderSpace α (EuclideanSpace ℝ ι) ℝ :=
  ∑ i, ∑ j, ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (a i j)).comp
      (secondPartialFDerivHolderL i j) +
    ∑ i, ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (b i)).comp (partialFDerivHolderL hα i) +
    ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c).comp (valueHolderL hα)

/-- Definitional equation for `TauCeti.PDE.c2HolderEllipticOperatorL`. -/
theorem c2HolderEllipticOperatorL_def (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    c2HolderEllipticOperatorL hα a b c =
      ∑ i, ∑ j, ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (a i j)).comp
          (secondPartialFDerivHolderL i j) +
        ∑ i, ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (b i)).comp (partialFDerivHolderL hα i) +
        ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c).comp (valueHolderL hα) := by
  rfl

/-- Pointwise evaluation of `c2HolderEllipticOperatorL hα a b c u` as a classical non-divergence
second-order differential expression. -/
@[simp, grind =]
theorem c2HolderEllipticOperatorL_apply (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (u : C2HolderSpace α (EuclideanSpace ℝ ι) ℝ) (x : EuclideanSpace ℝ ι) :
    c2HolderEllipticOperatorL hα a b c u x =
      ∑ i, ∑ j, a i j x * fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ ι → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      ∑ i, b i x * fderiv ℝ (u : EuclideanSpace ℝ ι → ℝ) x (EuclideanSpace.single i 1) +
      c x * u x := by
  simp [c2HolderEllipticOperatorL, HolderSpace.sum_apply]

/-- Additivity of `c2HolderEllipticOperatorL` in the coefficient tuple `(a, b, c)`. -/
theorem c2HolderEllipticOperatorL_add (hα : α ≤ 1)
    (a a' : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b b' : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c c' : HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    c2HolderEllipticOperatorL hα (a + a') (b + b') (c + c') =
      c2HolderEllipticOperatorL hα a b c + c2HolderEllipticOperatorL hα a' b' c' := by
  ext u x
  simp only [c2HolderEllipticOperatorL_apply, _root_.add_apply, Pi.add_apply,
    HolderSpace.add_apply, add_mul, Finset.sum_add_distrib]
  abel

/-- Scalar homogeneity of `c2HolderEllipticOperatorL` in the coefficient tuple `(a, b, c)`. -/
theorem c2HolderEllipticOperatorL_smul (hα : α ≤ 1) (r : ℝ)
    (a : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    c2HolderEllipticOperatorL hα (r • a) (r • b) (r • c) =
      r • c2HolderEllipticOperatorL hα a b c := by
  ext u x
  simp only [c2HolderEllipticOperatorL_apply, _root_.smul_apply, Pi.smul_apply,
    HolderSpace.smul_apply, smul_eq_mul, mul_add, mul_assoc, Finset.mul_sum]

/-- Subtractivity of `c2HolderEllipticOperatorL` in the coefficient tuple `(a, b, c)`. -/
theorem c2HolderEllipticOperatorL_sub (hα : α ≤ 1)
    (a a' : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b b' : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c c' : HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    c2HolderEllipticOperatorL hα (a - a') (b - b') (c - c') =
      c2HolderEllipticOperatorL hα a b c - c2HolderEllipticOperatorL hα a' b' c' := by
  ext u x
  simp only [c2HolderEllipticOperatorL_apply, _root_.sub_apply, Pi.sub_apply,
    HolderSpace.sub_apply, sub_mul, Finset.sum_sub_distrib]
  abel

/-- Operator norm bound for `c2HolderEllipticOperatorL`:
`‖L_{a,b,c}‖ ≤ ∑ i, ∑ j, ‖a i j‖ + 3 * ∑ i, ‖b i‖ + 3 * ‖c‖`. -/
theorem norm_c2HolderEllipticOperatorL_le (hα : α ≤ 1)
    (a : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    ‖c2HolderEllipticOperatorL hα a b c‖ ≤
      ∑ i, ∑ j, ‖a i j‖ + 3 * ∑ i, ‖b i‖ + 3 * ‖c‖ := by
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [c2HolderEllipticOperatorL_def]
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
  have hA : ‖∑ i, ∑ j, (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (a i j)
      (secondPartialFDerivHolderL i j u)‖ ≤ (∑ i, ∑ j, ‖a i j‖) * ‖u‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    calc ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (a i j) (secondPartialFDerivHolderL i j u)‖
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖a i j‖ * ‖secondPartialFDerivHolderL i j u‖ :=
          ContinuousLinearMap.norm_compHolder₂_apply_le _ _ _
      _ ≤ 1 * ‖a i j‖ * (1 * ‖u‖) := by
          gcongr
          exact (secondPartialFDerivHolderL i j).le_of_opNorm_le
            (norm_secondPartialFDerivHolderL_le i j) u
      _ = ‖a i j‖ * ‖u‖ := by ring
  have hB : ‖∑ i, (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (b i) (partialFDerivHolderL hα i u)‖ ≤
      (3 * ∑ i, ‖b i‖) * ‖u‖ := by
    rw [mul_comm 3, mul_assoc, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    calc ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (b i) (partialFDerivHolderL hα i u)‖
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖b i‖ * ‖partialFDerivHolderL hα i u‖ :=
          ContinuousLinearMap.norm_compHolder₂_apply_le _ _ _
      _ ≤ 1 * ‖b i‖ * (3 * ‖u‖) := by
          gcongr
          exact norm_partialFDerivHolderL_apply_le hα i u
      _ = ‖b i‖ * (3 * ‖u‖) := by ring
  have hC : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c (valueHolderL hα u)‖ ≤
      (3 * ‖c‖) * ‖u‖ := by
    calc ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c (valueHolderL hα u)‖
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖c‖ * ‖valueHolderL hα u‖ :=
          ContinuousLinearMap.norm_compHolder₂_apply_le _ _ _
      _ ≤ 1 * ‖c‖ * (3 * ‖u‖) := by
          gcongr
          exact norm_valueHolderL_apply_le hα u
      _ = (3 * ‖c‖) * ‖u‖ := by ring
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ (_ + _) + _ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (∑ i, ∑ j, ‖a i j‖) * ‖u‖ + (3 * ∑ i, ‖b i‖) * ‖u‖ + (3 * ‖c‖) * ‖u‖ :=
        add_le_add (add_le_add hA hB) hC
    _ = (∑ i, ∑ j, ‖a i j‖ + 3 * ∑ i, ‖b i‖ + 3 * ‖c‖) * ‖u‖ := by ring

/-- Lipschitz perturbation bound for `c2HolderEllipticOperatorL` in operator norm with respect to
the `HolderSpace` norms of the coefficients. -/
theorem norm_c2HolderEllipticOperatorL_sub_le (hα : α ≤ 1)
    (a a' : ι → ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (b b' : ι → HolderSpace α (EuclideanSpace ℝ ι) ℝ)
    (c c' : HolderSpace α (EuclideanSpace ℝ ι) ℝ) :
    ‖c2HolderEllipticOperatorL hα a b c - c2HolderEllipticOperatorL hα a' b' c'‖ ≤
      ∑ i, ∑ j, ‖a i j - a' i j‖ + 3 * ∑ i, ‖b i - b' i‖ + 3 * ‖c - c'‖ := by
  rw [← c2HolderEllipticOperatorL_sub]
  exact norm_c2HolderEllipticOperatorL_le hα (a - a') (b - b') (c - c')

end EuclideanOperator

end C2HolderOperator

/-! ### Global `C2HolderSpace` and coercive whole-space Schauder estimates -/

section GlobalSchauder

variable {n : ℕ}

private theorem norm_sum_smul_single_le {α : ℝ≥0} {M_coeff : ℝ}
    {b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (hb : ∀ i, ‖b i‖ ≤ M_coeff) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖∑ i : Fin (n + 1), b i x • EuclideanSpace.single i (1 : ℝ)‖ ≤ (n + 1 : ℝ) * M_coeff := by
  calc ‖∑ i : Fin (n + 1), b i x • EuclideanSpace.single i (1 : ℝ)‖
      ≤ ∑ i : Fin (n + 1), ‖b i x • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n + 1), M_coeff := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i, mul_one]
        exact ((b i).norm_apply_le x).trans (hb i)
    _ = (n + 1 : ℝ) * M_coeff := by simp

/-- Uncoerced global `C2HolderSpace` Schauder estimate on `ℝ^{n+1}` (`0 < α < 1`): for uniformly
elliptic coefficients `aᵢⱼ` and lower-order coefficients `bᵢ, c` bounded in `HolderSpace` norm by
`M_coeff ≥ 0`, there exists `C > 0` depending only on `n, α, lam, Lam, M_coeff` such that
`‖u‖ ≤ C * (‖c2HolderEllipticOperatorL hα1.le a b c u‖ + ‖u.toBoundedContinuousFunction‖)`. -/
theorem exists_norm_c2HolderSpace_le_of_uniformlyEllipticOn
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) {M_coeff : ℝ} (hM : 0 ≤ M_coeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Fin (n + 1) → Fin (n + 1) →
          HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ),
        UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
          ‖u‖ ≤ C * (‖c2HolderEllipticOperatorL hα1.le a b c u‖ +
            ‖u.toBoundedContinuousFunction‖) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  set L : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) * M_coeff.toNNReal
  have hM_le_L : M_coeff.toNNReal ≤ L := by
    simpa [L] using le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.succ_pos n)
  obtain ⟨C₁, hC₁⟩ :=
    exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := n) hα hα1 lam Lam L L
  refine ⟨2 * (C₁ : ℝ) + 1, by positivity, fun a b c hEll ha hb hc u ↦ ?_⟩
  have hM_coe : (M_coeff.toNNReal : ℝ) = M_coeff := Real.coe_toNNReal M_coeff hM
  have hL_coe : (L : ℝ) = (n + 1 : ℝ) * M_coeff := by simp [L, hM_coe]
  set bVec : E → E := fun x ↦ ∑ i : Fin (n + 1), b i x • EuclideanSpace.single i 1
  have ha_hol : ∀ i j, HolderWith L α (fun x ↦ Matrix.of (fun i' j' ↦ a i' j' x) i j) :=
    fun i j ↦ by
      have hnn : ‖a i j‖₊ ≤ M_coeff.toNNReal := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, hM_coe]; exact ha i j
      simpa using (a i j).holderWith_nnnorm.mono (hnn.trans hM_le_L)
  have hb_hol : HolderWith L α bVec := by
    have hsum := HolderWith.sum (s := Finset.univ) (C := fun _ : Fin (n + 1) ↦ M_coeff.toNNReal)
      (r := α) (f := fun i (x : E) ↦ b i x • EuclideanSpace.single i (1 : ℝ)) fun i _ ↦ by
        have hnn : ‖b i‖₊ ≤ M_coeff.toNNReal := by
          rw [← NNReal.coe_le_coe, coe_nnNorm, hM_coe]; exact hb i
        have hsmul : LipschitzWith 1 (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) := by
          refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
          rw [dist_eq_norm, ← sub_smul, norm_smul,
            (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i, mul_one, NNReal.coe_one, one_mul,
            Real.dist_eq, Real.norm_eq_abs]
        have hcomp := (holderWith_one.mpr hsmul).comp ((b i).holderWith_nnnorm.mono hnn)
        rw [NNReal.coe_one, NNReal.rpow_one, one_mul, one_mul] at hcomp
        exact hcomp
    simpa [bVec, L] using hsum
  have hb_norm : ∀ x, ‖bVec x‖ ≤ L := fun x ↦ by
    rw [hL_coe]
    exact norm_sum_smul_single_le hb x
  have hc_nn : ‖c‖₊ ≤ M_coeff.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, hM_coe]; exact hc
  have hc_hol : HolderWith L α c := c.holderWith_nnnorm.mono (hc_nn.trans hM_le_L)
  have hc_norm : ∀ x, |c x| ≤ L := fun x ↦ by
    rw [← Real.norm_eq_abs]
    exact (c.norm_apply_le x).trans (hc.trans (by
      rw [hL_coe]
      exact le_mul_of_one_le_left hM (by exact_mod_cast Nat.succ_pos n)))
  have hcur_eq : ∀ x, continuousMultilinearCurryFin2 ℝ E ℝ
      (iteratedFDeriv ℝ 2 (u : E → ℝ) x) = u.secondFDeriv x := fun x ↦ by
    rw [continuousMultilinearCurryFin2_iteratedFDeriv_two, u.fderiv_eq_fderiv,
      u.fderiv_fderiv_eq x]
  have hcur_norm : ∀ x, ‖iteratedFDeriv ℝ 2 (u : E → ℝ) x‖ = ‖u.secondFDeriv x‖ := fun x ↦ by
    rw [← hcur_eq x, LinearIsometryEquiv.norm_map]
  set Lu := c2HolderEllipticOperatorL hα1.le a b c u
  have hLu_eq : (fun x ↦ ∑ i, ∑ j, Matrix.of (fun i' j' ↦ a i' j' x) i j •
      fderiv ℝ (fderiv ℝ (u : E → ℝ)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (u : E → ℝ) x (bVec x) + c x * u x) = (Lu : E → ℝ) := by
    funext x
    simp only [Lu, c2HolderEllipticOperatorL_apply, of_apply, smul_eq_mul, bVec, map_sum, map_smul]
  obtain ⟨hH2, hD1, hD2⟩ := hC₁ hEll ha_hol hb_hol hb_norm hc_hol hc_norm u.contDiff_two
    (N := ‖u.toBoundedContinuousFunction‖₊) (K := ‖Lu‖₊)
    (fun x ↦ by simpa [Real.norm_eq_abs] using u.toBoundedContinuousFunction.norm_coe_le_norm x)
    u.memHolder_iteratedFDeriv_two (by rw [hLu_eq]; exact Lu.holderWith_nnnorm)
  have hH_sec : HolderWith (C₁ * (‖Lu‖₊ + ‖u.toBoundedContinuousFunction‖₊)) α u.secondFDeriv := by
    have hcomp := (continuousMultilinearCurryFin2 ℝ E ℝ).isometry.comp_holderWith hH2
    convert hcomp using 1
    funext x
    exact (hcur_eq x).symm
  set B : ℝ := (C₁ : ℝ) * (‖Lu‖ + ‖u.toBoundedContinuousFunction‖)
  have hB_nonneg : 0 ≤ B := by positivity
  have hnorm_fderiv : ‖u.fderiv‖ ≤ B :=
    (BoundedContinuousFunction.norm_le hB_nonneg).mpr fun x ↦ by
      rw [← u.fderiv_eq x]
      simpa [B] using hD1 x
  have hnorm_sec : ‖u.secondFDeriv‖ ≤ 2 * B := by
    refine (HolderSpace.norm_le_of_norm_le_of_holderWith hB_nonneg (fun x ↦ ?_) hH_sec).trans ?_
    · rw [← hcur_norm x]
      simpa [B] using hD2 x
    · push_cast
      simp only [B]
      linarith
  rw [u.norm_eq_max]
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith [norm_nonneg Lu, norm_nonneg u.toBoundedContinuousFunction, C₁.coe_nonneg]
  · nlinarith [norm_nonneg Lu, norm_nonneg u.toBoundedContinuousFunction, C₁.coe_nonneg]
  · nlinarith [norm_nonneg Lu, norm_nonneg u.toBoundedContinuousFunction, C₁.coe_nonneg]

/-- Coercive global `C2HolderSpace` Schauder estimate on `ℝ^{n+1}` (`0 < α < 1`): when in addition
`c(x) ≤ -γ₀ < 0` everywhere, the zeroth-order norm on the right-hand side is eliminated, yielding
`‖u‖ ≤ C_coer * ‖c2HolderEllipticOperatorL hα1.le a b c u‖`. -/
theorem exists_norm_c2HolderSpace_le_c2HolderEllipticOperatorL
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) {M_coeff γ₀ : ℝ}
    (hM : 0 ≤ M_coeff) (hγ₀ : 0 < γ₀) :
    ∃ C_coer : ℝ, 0 < C_coer ∧
      ∀ (a : Fin (n + 1) → Fin (n + 1) →
          HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ),
        UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        (∀ x, c x ≤ -γ₀) →
        ∀ u : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
          ‖u‖ ≤ C_coer * ‖c2HolderEllipticOperatorL hα1.le a b c u‖ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_c2HolderSpace_le_of_uniformlyEllipticOn (n := n) hα hα1 lam Lam hM
  refine ⟨C * (1 + γ₀⁻¹), by positivity, fun a b c hEll ha hb hc hc_neg u ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  set Lu := c2HolderEllipticOperatorL hα1.le a b c u
  set bVec : E → E := fun x ↦ ∑ i : Fin (n + 1), b i x • EuclideanSpace.single i 1
  have hb_norm : ∀ x, ‖bVec x‖ ≤ (n + 1 : ℝ) * M_coeff := norm_sum_smul_single_le hb
  have hsup : ‖u.toBoundedContinuousFunction‖ ≤ γ₀⁻¹ * ‖Lu‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    rw [u.toBoundedContinuousFunction_apply, Real.norm_eq_abs]
    have hmp := abs_le_div_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le
      (a := fun y ↦ Matrix.of fun i j ↦ a i j y) (b := bVec) (γ := fun y ↦ -c y) (u := u)
      (γ₀ := γ₀) (β := (n + 1 : ℝ) * M_coeff) (T := (n + 1 : ℝ) * Lam) (F := ‖Lu‖)
      hγ₀ (norm_nonneg Lu)
      (fun y ξ ↦ hEll.quadraticForm_nonneg (mem_univ y) ξ)
      (fun y ↦ by simpa using hEll.trace_le (mem_univ y))
      hb_norm
      (fun y ↦ by linarith [hc_neg y])
      u.contDiff_two
      (isBounded_iff_forall_norm_le.mpr ⟨‖u.toBoundedContinuousFunction‖, by
        rintro _ ⟨y, rfl⟩
        simpa only [u.toBoundedContinuousFunction_apply] using
          u.toBoundedContinuousFunction.norm_coe_le_norm y⟩)
      (fun y ↦ by
        have hLy : ∑ i, ∑ j, Matrix.of (fun i' j' ↦ a i' j' y) i j *
            fderiv ℝ (fderiv ℝ (u : E → ℝ)) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
            fderiv ℝ (u : E → ℝ) y (bVec y) - (-c y) * u y = Lu y := by
          simp only [Lu, c2HolderEllipticOperatorL_apply, of_apply, bVec, map_sum, map_smul,
            smul_eq_mul]
          ring
        rw [hLy, ← Real.norm_eq_abs]
        exact Lu.norm_apply_le y) x
    rwa [div_eq_inv_mul] at hmp
  calc ‖u‖ ≤ C * (‖Lu‖ + ‖u.toBoundedContinuousFunction‖) := hC a b c hEll ha hb hc u
    _ ≤ C * (‖Lu‖ + γ₀⁻¹ * ‖Lu‖) := by gcongr
    _ = C * (1 + γ₀⁻¹) * ‖Lu‖ := by ring

/-- Global Lipschitz stability and injectivity for the coercive `C2HolderSpace` elliptic operator
when `c(x) ≤ -γ₀ < 0`. -/
theorem injective_c2HolderEllipticOperatorL
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    Function.Injective (c2HolderEllipticOperatorL hα1.le a b c) ∧
      ∃ C_coer : ℝ, 0 < C_coer ∧
        ∀ u v : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
          ‖u - v‖ ≤ C_coer *
            ‖c2HolderEllipticOperatorL hα1.le a b c u -
              c2HolderEllipticOperatorL hα1.le a b c v‖ := by
  set M_coeff : ℝ := max (∑ i, ∑ j, ‖a i j‖) (max (∑ i, ‖b i‖) ‖c‖)
  have hM : 0 ≤ M_coeff :=
    le_trans (norm_nonneg c) (le_trans (le_max_right _ _) (le_max_right _ _))
  have ha : ∀ i j, ‖a i j‖ ≤ M_coeff := fun i j ↦ by
    have h1 : ‖a i j‖ ≤ ∑ j', ‖a i j'‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (a i k)) (Finset.mem_univ j)
    have h2 : ∑ j', ‖a i j'‖ ≤ ∑ i', ∑ j', ‖a i' j'‖ :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (a i' k))
        (Finset.mem_univ i)
    exact (h1.trans h2).trans (le_max_left _ _)
  have hb : ∀ i, ‖b i‖ ≤ M_coeff := fun i ↦
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (b k)) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hc : ‖c‖ ≤ M_coeff := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C_coer, hC_pos, hC⟩ :=
    exists_norm_c2HolderSpace_le_c2HolderEllipticOperatorL (n := n) hα hα1 lam Lam hM hγ₀
  have hlip : ∀ u v : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
      ‖u - v‖ ≤ C_coer *
        ‖c2HolderEllipticOperatorL hα1.le a b c u -
          c2HolderEllipticOperatorL hα1.le a b c v‖ := fun u v ↦ by
    rw [← map_sub]
    exact hC a b c hEll ha hb hc hc_neg (u - v)
  refine ⟨fun u v huv ↦ ?_, C_coer, hC_pos, hlip⟩
  have h0 := hlip u v
  rw [huv, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0

end GlobalSchauder

/-! ### Boundary-controlled interior `C^{2,α}` estimate on bounded open domains -/

section BoundaryInteriorSchauder

variable {n : ℕ}

/-- Boundary-controlled interior `C^{2,α}` Schauder estimate on a bounded open domain
`Ω ⊆ ℝ^{n+1}` (`0 < α < 1`): combining the bounded-open-domain maximum principle with the scaled
interior Schauder estimate bounds both `sup_{closure Ω} |u|` and `[D²u]_{α; closedBall x₀ r}` in
terms of boundary data `M_bdry`, uniform source bound `F₀`, and interior Hölder seminorm `K_f`. -/
theorem exists_abs_le_and_holderOnWith_iteratedFDeriv_two_closedBall
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ (2 * r) ⊆ Ω)
    (lam Lam : ℝ) (Ka : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M_bdry F₀ : ℝ} {K_f : ℝ≥0},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ i j, HolderOnWith Ka α (fun x ↦ a x i j) Ω) →
        0 ≤ M_bdry → 0 ≤ F₀ →
        ContinuousOn u (closure Ω) →
        ContDiffOn ℝ 2 u Ω →
        (∀ ρ < 2 * r, ∃ V : ℝ≥0,
          HolderOnWith V α (iteratedFDeriv ℝ 2 u) (closedBall x₀ ρ)) →
        (∀ z ∈ frontier Ω, |u z| ≤ M_bdry) →
        (∀ x ∈ Ω, |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ F₀) →
        HolderOnWith K_f α (fun x ↦ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) →
        (∀ x ∈ closure Ω, |u x| ≤ M_bdry + (Real.exp (Metric.diam Ω) - 1) / lam * F₀) ∧
          HolderOnWith (C * (M_bdry + F₀ + K_f)).toNNReal α
            (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := n) hα hα1 lam Lam (Ka * r.toNNReal ^ (α : ℝ))
  set rpow_fac : ℝ := r ^ (-(2 + (α : ℝ)))
  set diam_fac : ℝ := (Real.exp (Metric.diam Ω) - 1) / max lam 0
  set K_fac : ℝ := max 1 (max rpow_fac (rpow_fac * diam_fac))
  refine ⟨C₀ * K_fac, by positivity,
    fun {a u M_bdry F₀ K_f} hEll ha hM hF₀ hu_cont hu_cd hqual hbdry hL hKf ↦ ?_⟩
  have hmax := abs_le_add_exp_diam_of_uniformlyEllipticOn_isOpen hopen hbdd hEll hF₀
    hu_cont hu_cd hbdry hL
  refine ⟨hmax, ?_⟩
  have hlam : 0 < lam := hEll.pos
  have hmax_lam : max lam 0 = lam := max_eq_left hlam.le
  set Mu_real : ℝ := M_bdry + (Real.exp (Metric.diam Ω) - 1) / lam * F₀
  have hMu_nonneg : 0 ≤ Mu_real :=
    add_nonneg hM (mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_exp Metric.diam_nonneg))
      hlam.le) hF₀)
  have hscale : Ka * r ^ (α : ℝ) ≤ ((Ka * r.toNNReal ^ (α : ℝ) : ℝ≥0) : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal r hr.le]
  have hscaled := hC₀ hr (hEll.mono_set hball) (fun i j ↦ (ha i j).mono hball) hscale
    (hu_cd.mono hball)
    (Mu := Mu_real.toNNReal)
    (fun x hx ↦ by
      rw [Real.coe_toNNReal Mu_real hMu_nonneg]
      exact hmax x (subset_closure (hball hx)))
    hqual (by simpa [smul_eq_mul] using hKf)
  refine hscaled.mono_const (Real.toNNReal_mono ?_)
  rw [Real.coe_toNNReal Mu_real hMu_nonneg]
  have h1 : (1 : ℝ) ≤ K_fac := le_max_left _ _
  have h2 : rpow_fac ≤ K_fac := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : rpow_fac * ((Real.exp (Metric.diam Ω) - 1) / lam) ≤ K_fac := by
    have h : rpow_fac * diam_fac ≤ K_fac := (le_max_right _ _).trans (le_max_right _ _)
    have hd : diam_fac = (Real.exp (Metric.diam Ω) - 1) / lam := by simp only [diam_fac, hmax_lam]
    rwa [hd] at h
  have hinner : rpow_fac * Mu_real + (K_f : ℝ) ≤ K_fac * (M_bdry + F₀ + K_f) := by
    simp only [Mu_real]
    nlinarith [K_f.coe_nonneg]
  calc C₀ * (rpow_fac * Mu_real + K_f) ≤ C₀ * (K_fac * (M_bdry + F₀ + K_f)) :=
        mul_le_mul_of_nonneg_left hinner hC₀_nonneg
    _ = C₀ * K_fac * (M_bdry + F₀ + K_f) := by ring

end BoundaryInteriorSchauder

/-! ### Active coercive witness and failure of coercive Schauder bound at `c = 0` -/

section SharpnessWitnesses

variable {n : ℕ}

/-- Active nontrivial witness for the coercive whole-space Schauder theorem on `ℝ^{n+1}`: for
`a = I`, `b = 0`, `c = -1` (`γ₀ = 1`), the constant function `u = 1` in `C2HolderSpace` satisfies
`‖u‖ = 1` and `‖c2HolderEllipticOperatorL hα1.le a 0 (-1) u‖ = 1`. -/
theorem norm_const_one_and_c2HolderEllipticOperatorL_neg_one
    {α : ℝ≥0} (hα1 : α < 1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let a : Fin (n + 1) → Fin (n + 1) → HolderSpace α E ℝ :=
      fun i j ↦ if i = j then HolderSpace.const 1 else 0
    let u : C2HolderSpace α E ℝ := C2HolderSpace.const 1
    UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) 1 1 ∧
      ‖u‖ = 1 ∧
      ‖c2HolderEllipticOperatorL hα1.le a 0 (HolderSpace.const (-1)) u‖ = 1 := by
  intro E a u
  have hEll : UniformlyEllipticOn univ (fun x : E ↦ Matrix.of fun i j ↦ a i j x) 1 1 := by
    refine (uniformlyEllipticOn_const_one_one (n := Fin (n + 1)) univ).congr fun x _ ↦ ?_
    ext i j
    by_cases hij : i = j <;> simp [a, hij, Matrix.one_apply]
  have hu_bcf : u.toBoundedContinuousFunction = BoundedContinuousFunction.const E (1 : ℝ) := by
    ext x
    simp [u]
  have hu_norm : ‖u‖ = 1 := by
    have hf0 : ‖u.fderiv‖ ≤ 1 := by
      dsimp only [u]
      rw [C2HolderSpace.fderiv_const]
      exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by simp
    have h0_clm : ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hs0 : ‖u.secondFDeriv‖ ≤ 1 := by
      dsimp only [u]
      rw [C2HolderSpace.secondFDeriv_const, ← HolderSpace.const_zero]
      exact (HolderSpace.norm_const_le (0 : E →L[ℝ] E →L[ℝ] ℝ)).trans h0_clm
    rw [u.norm_eq_max, hu_bcf, BoundedContinuousFunction.norm_const_eq, norm_one]
    exact max_eq_left (max_le hf0 hs0)
  have hLu : c2HolderEllipticOperatorL hα1.le a 0 (HolderSpace.const (-1)) u =
      HolderSpace.const (-1) := by
    ext x
    have hf1 : fderiv ℝ (u : E → ℝ) = 0 := by
      rw [u.fderiv_eq_fderiv]
      simp [u]
    simp [c2HolderEllipticOperatorL_apply, hf1, u]
  refine ⟨hEll, hu_norm, ?_⟩
  rw [hLu, HolderSpace.norm_const, norm_neg, norm_one]

/-- Sharpness of the strict negative zeroth-order bound `c ≤ -γ₀ < 0` in the coercive whole-space
Schauder theorem: at `a = I`, `b = 0`, `c = 0` on `ℝ^{n+1}`, no finite constant `C` can satisfy
`‖v‖ ≤ C * ‖c2HolderEllipticOperatorL hα1.le a 0 0 v‖` across all `v ∈ C2HolderSpace`. -/
theorem not_exists_norm_le_mul_norm_c2HolderEllipticOperatorL_zero
    {α : ℝ≥0} (hα1 : α < 1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let a : Fin (n + 1) → Fin (n + 1) → HolderSpace α E ℝ :=
      fun i j ↦ if i = j then HolderSpace.const 1 else 0
    ¬∃ C : ℝ, ∀ v : C2HolderSpace α E ℝ,
      ‖v‖ ≤ C * ‖c2HolderEllipticOperatorL hα1.le a 0 0 v‖ := by
  intro E a ⟨C, hC⟩
  let u : C2HolderSpace α E ℝ := C2HolderSpace.const 1
  have hu_norm : ‖u‖ = 1 :=
    (norm_const_one_and_c2HolderEllipticOperatorL_neg_one (n := n) hα1).2.1
  have hLu : c2HolderEllipticOperatorL hα1.le a 0 0 u = 0 := by
    ext x
    have hf1 : fderiv ℝ (u : E → ℝ) = 0 := by
      rw [u.fderiv_eq_fderiv]
      simp [u]
    simp [c2HolderEllipticOperatorL_apply, hf1, u]
  have h := hC u
  rw [hu_norm, hLu, norm_zero, mul_zero] at h
  linarith

end SharpnessWitnesses

end TauCeti.PDE


