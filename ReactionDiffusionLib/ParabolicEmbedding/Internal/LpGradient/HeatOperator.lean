/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The heat operator on `ℝⁿ × ℝ` for classical functions (internal)

For `g : ℝⁿ × ℝ → ℂ` we write `dirD a g` for the derivative of `g` in the direction `a`,
`lapX g = Σ_j D_j D_j g` for the spatial Laplacian and `heatOp g = D_t g − lapX g` for the heat
operator `∂_t − Δ`. This file proves:

* `laplacian_slice`: for `g ∈ C²`, the Laplacian of the time slice `g(·, s)` (Mathlib's
  `InnerProductSpace.laplacian`) is `lapX g (·, s)`;
* `dirD_dirD_comm`: directional derivatives of a `C²` function commute;
* `dirD_heatOp`: for `g ∈ C³`, `D_a (heatOp g) = heatOp (D_a g)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §2.3.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open Set InnerProductSpace Laplacian
open scoped ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The derivative of `g` at `z` in the direction `a`. -/
def dirD (a : 𝕏) (g : 𝕏 → ℂ) (z : 𝕏) : ℂ := fderiv ℝ g z a

/-- The `j`-th spatial unit vector `(e_j, 0)` of `ℝⁿ × ℝ`. -/
def eX (j : Fin n) : 𝕏 := (EuclideanSpace.single j 1, 0)

/-- The time unit vector `(0, 1)` of `ℝⁿ × ℝ`. -/
def eT : 𝕏 := (0, 1)

/-- The spatial Laplacian `Σ_j D_j D_j g`. -/
def lapX (g : 𝕏 → ℂ) (z : 𝕏) : ℂ := ∑ j, dirD (eX j) (dirD (eX j) g) z

/-- The heat operator `D_t g − Σ_j D_j D_j g`. -/
def heatOp (g : 𝕏 → ℂ) (z : 𝕏) : ℂ := dirD eT g z - lapX g z

theorem contDiff_dirD {m : WithTop ℕ∞} {g : 𝕏 → ℂ} (hg : ContDiff ℝ (m + 1) g) (a : 𝕏) :
    ContDiff ℝ m (dirD a g) :=
  (hg.fderiv_right le_rfl).clm_apply contDiff_const

/-- The derivative of a time slice is the derivative in a spatial direction. -/
theorem fderiv_slice_apply {g : 𝕏 → ℂ} (s : ℝ) {y : 𝔼} (hg : DifferentiableAt ℝ g (y, s))
    (v : 𝔼) : fderiv ℝ (fun y => g (y, s)) y v = dirD (v, 0) g (y, s) := by
  have h : HasFDerivAt (fun y : 𝔼 => (y, s)) ((ContinuousLinearMap.id ℝ 𝔼).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have h2 := (hg.hasFDerivAt.comp y h).fderiv
  simp only [Function.comp_def] at h2
  rw [h2]
  simp [dirD]

/-- `D_a (D_b g) = D² g (a, b)` for `g ∈ C²`. -/
theorem dirD_dirD_eq {g : 𝕏 → ℂ} (hg : ContDiff ℝ 2 g) (a b z : 𝕏) :
    dirD a (dirD b g) z = fderiv ℝ (fderiv ℝ g) z a b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  change fderiv ℝ (fun z => fderiv ℝ g z b) z a = _
  rw [fderiv_clm_apply hd (differentiableAt_const b)]
  simp

/-- Directional derivatives of a `C²` function commute. -/
theorem dirD_dirD_comm {g : 𝕏 → ℂ} (hg : ContDiff ℝ 2 g) (a b : 𝕏) :
    dirD a (dirD b g) = dirD b (dirD a g) := by
  funext z
  rw [dirD_dirD_eq hg, dirD_dirD_eq hg]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) a b

/-- Second derivatives of a time slice. -/
theorem fderiv_fderiv_slice_apply {g : 𝕏 → ℂ} (hg : ContDiff ℝ 2 g) (s : ℝ) (y a b : 𝔼) :
    fderiv ℝ (fderiv ℝ (fun y => g (y, s))) y a b = dirD (a, 0) (dirD (b, 0) g) (y, s) := by
  have hsl : ContDiff ℝ 2 (fun y : 𝔼 => g (y, s)) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y : 𝔼 => g (y, s))) y :=
    (hsl.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have h1 : (fun y' => fderiv ℝ (fun y : 𝔼 => g (y, s)) y' b) =
      fun y' => dirD (b, 0) g (y', s) :=
    funext fun y' => fderiv_slice_apply s (hg.differentiable (by norm_num) _) b
  have h2 : fderiv ℝ (fderiv ℝ (fun y : 𝔼 => g (y, s))) y a b =
      fderiv ℝ (fun y' => fderiv ℝ (fun y : 𝔼 => g (y, s)) y' b) y a := by
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [h2, h1, fderiv_slice_apply s ((contDiff_dirD (m := 1) hg (b, 0)).differentiable
    one_ne_zero _) a]

/-- **The Laplacian of a time slice.** For `g ∈ C²`, `Δ (g(·, s)) = lapX g (·, s)`. -/
theorem laplacian_slice {g : 𝕏 → ℂ} (hg : ContDiff ℝ 2 g) (s : ℝ) (y : 𝔼) :
    Δ (fun y => g (y, s)) y = lapX g (y, s) := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)) y, lapX]
  refine
 Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  simpa [eX] using fderiv_fderiv_slice_apply hg s y (EuclideanSpace.single j 1)
    (EuclideanSpace.single j 1)

/-- **Derivatives commute with the heat operator.** For `g ∈ C³`,
`D_a (heatOp g) = heatOp (D_a g)`. -/
theorem dirD_heatOp {g : 𝕏 → ℂ} (hg : ContDiff ℝ 3 g) (a : 𝕏) :
    dirD a (heatOp g) = heatOp (dirD a g) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hd1 : ∀ b, ContDiff ℝ 2 (dirD b g) := fun b => contDiff_dirD (m := 2) hg b
  have hd2 : ∀ b c, ContDiff ℝ 1 (dirD c (dirD b g)) := fun b c =>
    contDiff_dirD (m := 1) (hd1 b) c
  funext z
  have hT : DifferentiableAt ℝ (dirD eT g) z := (hd1 eT).differentiable (by norm_num) z
  have hL : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (dirD (eX j) (dirD (eX j) g)) z := fun j _ =>
    (hd2 _ _).differentiable one_ne_zero z
  have hlap : lapX g = ∑ j, dirD (eX j) (dirD (eX j) g) :=
    funext fun z => (Finset.sum_apply z _ _).symm
  have hLs : DifferentiableAt ℝ (lapX g) z := by
    rw [hlap]
    exact DifferentiableAt.sum hL
  have hcomm : ∀ j, dirD a (dirD (eX j) (dirD (eX j) g)) =
      dirD (eX j) (dirD (eX j) (dirD a g)) := fun j => by
    rw [dirD_dirD_comm (hd1 (eX j)) a (eX j), dirD_dirD_comm hg2 a (eX j)]
  simp only [heatOp]
  change fderiv ℝ (fun z => dirD eT g z - lapX g z) z a = _
  rw [fderiv_fun_sub hT hLs, hlap, fderiv_sum hL]
  simp only [_root_.sub_apply, FunLike.coe_sum, Finset.sum_apply]
  change dirD a (dirD eT g) z - ∑ j, dirD a (dirD (eX j) (dirD (eX j) g)) z = _
  rw [dirD_dirD_comm hg2 a eT]
  simp_rw [hcomm]
  rfl


end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
