/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.Problem
public import ReactionDiffusionLib.ObliqueProblem.Internal.CoordinateSwap.Isometry
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Exchanging the zeroth and the last coordinate

`S = swapZeroLast m` exchanges the coordinates `0` and `Fin.last m` of `ℝ^{m+1}`. It converts
PaperLib's convention (normal coordinate `y 0`, `HalfSpace m = {y 0 > 0}`, boundary `{y 0 = 0}`)
into the convention with normal coordinate `x (Fin.last m)`, flat part `{x (Fin.last m) = 0}`
and flat embedding `x' ↦ (x', 0)`.

* `swapZeroLast_symm`, `swapZeroLast_swapZeroLast`: `S` is an involution;
* `preimage_swapZeroLast_halfSpace`, `image_swapZeroLast_halfSpace` and their companions: `S` maps
  `{y 0 > 0}`, `{y 0 ≥ 0}`, `{y 0 = 0}` onto `{x_last > 0}`, `{x_last ≥ 0}`, `{x_last = 0}` and
  back, and preserves balls centred at `0`;
* `swapZeroLast_flat_apply_zero`: `S (x', 0)` has zeroth coordinate `0`;
* `laplacian_comp_swapZeroLast`, `harmonicOnNhd_comp_swapZeroLast_iff`,
  `contDiffOn_comp_swapZeroLast_iff`: invariance of the Laplacian, harmonicity and smoothness;
* `nonDivergenceOp_comp_swapZeroLast`: `ℒ_{a,b,c}(u ∘ S)(x) = ℒ_{ã,b̃,c̃} u (S x)` with
  `ã(y) = a(S y)` with indices `0` and `Fin.last m` exchanged in both rows and columns (that is,
  `ã(S x) = S a(x) S` as matrices), `b̃(y) = S b(S y)`, `c̃(y) = c(S y)`;
* `oblique_fderiv_comp_swapZeroLast`: the oblique condition transfers with `β ↦ S β`; the normal
  components correspond by `(S β)_last = β_0` (`swapZeroLast_apply_last`).

Derivative identities and Hölder transfers are the general statements of
`ReactionDiffusionLib.ObliqueProblem.Internal.CoordinateSwap.Isometry` with `l = S`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Metric TauCeti.PDE
open scoped Laplacian

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

theorem swapZeroLast_apply (v : Eₘ) (i : Fin (m + 1)) :
    swapZeroLast m v i = v (Equiv.swap 0 (Fin.last m) i) := by
  simp [swapZeroLast, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- `S` is an involution. -/
@[simp]
theorem swapZeroLast_symm : (swapZeroLast m).symm = swapZeroLast m := by
  rw [swapZeroLast, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_swap]

@[simp]
theorem swapZeroLast_swapZeroLast (v : Eₘ) : swapZeroLast m (swapZeroLast m v) = v := by
  have h := (swapZeroLast m).symm_apply_apply v
  rwa [swapZeroLast_symm] at h

/-! ### Half-spaces, hyperplanes and balls -/

theorem preimage_swapZeroLast_halfSpace :
    swapZeroLast m ⁻¹' HalfSpace m = {x : Eₘ | 0 < x (Fin.last m)} := by
  ext x; simp only [mem_preimage, mem_sdHalf, mem_ofPred_eq, swapZeroLast_apply_zero]

theorem preimage_swapZeroLast_lastHalf :
    swapZeroLast m ⁻¹' {x : Eₘ | 0 < x (Fin.last m)} = HalfSpace m := by
  ext x; simp only [mem_preimage, mem_sdHalf, mem_ofPred_eq, swapZeroLast_apply_last]

theorem image_swapZeroLast_halfSpace :
    swapZeroLast m '' HalfSpace m = {x : Eₘ | 0 < x (Fin.last m)} := by
  rw [LinearIsometryEquiv.image_eq_preimage_symm, swapZeroLast_symm,
    preimage_swapZeroLast_halfSpace]

theorem image_swapZeroLast_lastHalf :
    swapZeroLast m '' {x : Eₘ | 0 < x (Fin.last m)} = HalfSpace m := by
  rw [LinearIsometryEquiv.image_eq_preimage_symm, swapZeroLast_symm,
    preimage_swapZeroLast_lastHalf]

theorem preimage_swapZeroLast_closedHalf :
    swapZeroLast m ⁻¹' {y : Eₘ | 0 ≤ y 0} = {x : Eₘ | 0 ≤ x (Fin.last m)} := by
  ext x; simp [swapZeroLast_apply_zero]

theorem preimage_swapZeroLast_closedLastHalf :
    swapZeroLast m ⁻¹' {x : Eₘ | 0 ≤ x (Fin.last m)} = {y : Eₘ | 0 ≤ y 0} := by
  ext x; simp [swapZeroLast_apply_last]

theorem preimage_swapZeroLast_hyperplane :
    swapZeroLast m ⁻¹' {y : Eₘ | y 0 = 0} = {x : Eₘ | x (Fin.last m) = 0} := by
  ext x; simp [swapZeroLast_apply_zero]

theorem preimage_swapZeroLast_lastHyperplane :
    swapZeroLast m ⁻¹' {x : Eₘ | x (Fin.last m) = 0} = {y : Eₘ | y 0 = 0} := by
  ext x; simp [swapZeroLast_apply_last]

@[simp]
theorem preimage_swapZeroLast_ball (r : ℝ) : swapZeroLast m ⁻¹' ball (0 : Eₘ) r = ball 0 r := by
  rw [LinearIsometryEquiv.preimage_ball, map_zero]

@[simp]
theorem preimage_swapZeroLast_closedBall (r : ℝ) :
    swapZeroLast m ⁻¹' closedBall (0 : Eₘ) r = closedBall 0 r := by
  rw [LinearIsometryEquiv.preimage_closedBall, map_zero]

@[simp]
theorem image_swapZeroLast_ball (r : ℝ) : swapZeroLast m '' ball (0 : Eₘ) r = ball 0 r := by
  rw [LinearIsometryEquiv.image_ball, map_zero]

@[simp]
theorem image_swapZeroLast_closedBall (r : ℝ) :
    swapZeroLast m '' closedBall (0 : Eₘ) r = closedBall 0 r := by
  rw [LinearIsometryEquiv.image_closedBall, map_zero]

/-- The open half-ball `B_r ∩ {y 0 > 0}` pulls back to `B_r ∩ {x_last > 0}`. -/
theorem preimage_swapZeroLast_halfBall (r : ℝ) :
    swapZeroLast m ⁻¹' (ball 0 r ∩ HalfSpace m) = ball 0 r ∩ {x : Eₘ | 0 < x (Fin.last m)} := by
  rw [preimage_inter, preimage_swapZeroLast_ball, preimage_swapZeroLast_halfSpace]

/-- The flat embedding `x' ↦ (x', 0)` lands, after `S`, in `{y 0 = 0}`. -/
theorem swapZeroLast_flat_apply_zero (x' : EuclideanSpace ℝ (Fin m)) :
    swapZeroLast m (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)) 0 = 0 := by
  rw [swapZeroLast_apply_zero]
  exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _

/-! ### Operators -/

theorem laplacian_comp_swapZeroLast {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Eₘ → F) : Δ (f ∘ swapZeroLast m) = (Δ f) ∘ swapZeroLast m :=
  TauCeti.laplacian_comp_linearIsometryEquiv_right _ f

theorem harmonicOnNhd_comp_swapZeroLast_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Eₘ → F} {s : Set Eₘ} :
    InnerProductSpace.HarmonicOnNhd (f ∘ swapZeroLast m) (swapZeroLast m ⁻¹' s) ↔
      InnerProductSpace.HarmonicOnNhd f s :=
  TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff _

theorem contDiffOn_comp_swapZeroLast_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Eₘ → F} {s : Set Eₘ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (f ∘ swapZeroLast m) (swapZeroLast m ⁻¹' s) ↔ ContDiffOn ℝ n f s :=
  CoordinateSwap.contDiffOn_comp_iff _

/-- **Non-divergence operator under `S`.** `ℒ_{a,b,c}(u ∘ S)(x) = ℒ_{ã,b̃,c̃} u (S x)` with
`ã(y)ᵢⱼ = a(S y)_{τ i, τ j}` for `τ = swap 0 (Fin.last m)`, `b̃(y) = S b(S y)`, `c̃(y) = c(S y)`. -/
theorem nonDivergenceOp_comp_swapZeroLast (a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (b : Eₘ → Eₘ) (c u : Eₘ → ℝ) (x : Eₘ) :
    nonDivergenceOp a b c (u ∘ swapZeroLast m) x =
      nonDivergenceOp
        (fun y ↦ (a (swapZeroLast m y)).submatrix (Equiv.swap 0 (Fin.last m))
          (Equiv.swap 0 (Fin.last m)))
        (fun y ↦ swapZeroLast m (b (swapZeroLast m y))) (fun y ↦ c (swapZeroLast m y)) u
        (swapZeroLast m x) := by
  have h := CoordinateSwap.nonDivergenceOp_comp_piLpCongrLeft (Equiv.swap 0 (Fin.last m)) a b c
    u x
  rw [← swapZeroLast, swapZeroLast_symm, Equiv.symm_swap] at h
  exact h

/-! ### Oblique boundary condition -/

/-- The oblique condition `Du(y) β(y) + γ(y) u(y) = φ(y)` on `T` (for instance `T ⊆ {y 0 = 0}`)
gives `D(u ∘ S)(x) (S β(S x)) + γ(S x) u(S x) = φ(S x)` on `S ⁻¹' T` (then contained in
`{x_last = 0}`). The normal components agree: `(S β)_last = β_0`. -/
theorem oblique_fderiv_comp_swapZeroLast {u γ φ : Eₘ → ℝ} {β : Eₘ → Eₘ} {T : Set Eₘ}
    (h : ∀ y ∈ T, fderiv ℝ u y (β y) + γ y * u y = φ y) :
    ∀ x ∈ swapZeroLast m ⁻¹' T, fderiv ℝ (u ∘ swapZeroLast m) x
      (swapZeroLast m (β (swapZeroLast m x))) + γ (swapZeroLast m x) *
        (u ∘ swapZeroLast m) x = φ (swapZeroLast m x) := by
  intro x hx
  simpa only [swapZeroLast_symm] using CoordinateSwap.oblique_fderiv_comp (swapZeroLast m) h x hx

end ReactionDiffusionLib.ObliqueProblem
