/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Half-space geometry, singular-derivative Hölder bound, and coercive maximum principle

Provides the upper half-space `HalfSpace m = {x : ℝ^{m+1} | 0 < x 0}`, coordinate projections
and reflection isometries, the vertical-lift Hölder criterion for functions whose derivative
satisfies `‖DG(x)‖ ≤ A (x 0)^{α - 1}`, and the coercive elliptic maximum principle and
uniqueness theorem on `closure (HalfSpace m)`.

## Main declarations

* `TauCeti.PDE.HalfSpace`: the open upper half-space `{x : ℝ^{m+1} | 0 < x 0}`.
* `TauCeti.PDE.reflectZero`: reflection isometry across the hyperplane `{x 0 = 0}`.
* `TauCeti.PDE.coordZeroL`, `TauCeti.PDE.tailCLM`, `TauCeti.PDE.mkCoord`: coordinate
  splitting of `ℝ^{k+2}` into `ℝ × ℝ^{k+1}`.
* `TauCeti.PDE.holderOnWith_of_norm_fderiv_le_rpow_halfSpace`: `‖DG(x)‖ ≤ A (x 0)^{α - 1}`
  implies `G` is `α`-Hölder on `HalfSpace m`.
* `TauCeti.PDE.le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_halfSpace`,
  `TauCeti.PDE.abs_le_div_halfSpace`,
  `TauCeti.PDE.eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_halfSpace`: half-space
  coercive elliptic maximum principle and uniqueness.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Matrix Metric Set Filter Topology Real RealInnerProductSpace
open scoped NNReal

section Geometry

/-- The open upper half-space `{x : ℝ^{m+1} | 0 < x 0}`. -/
def HalfSpace (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | 0 < x 0}

theorem mem_sdHalf {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ HalfSpace m ↔ 0 < x 0 :=
  Iff.rfl

/-- Projection onto the zeroth coordinate of `EuclideanSpace ℝ (Fin (m + 1))`. -/
def coordZeroL (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))

@[simp]
theorem coordZeroL_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    coordZeroL m x = x 0 := by
  simp only [coordZeroL, PiLp.proj_apply]

theorem norm_coordZeroL_le (m : ℕ) : ‖coordZeroL m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [coordZeroL_apply, one_mul, Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (m + 1))

theorem isOpen_sdHalf (m : ℕ) : IsOpen (HalfSpace m) :=
  isOpen_lt continuous_const (coordZeroL m).continuous

theorem convex_sdHalf (m : ℕ) : Convex ℝ (HalfSpace m) := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y) 0
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hx0 : 0 < x 0 := mem_sdHalf.mp hx
  have hy0 : 0 < y 0 := mem_sdHalf.mp hy
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    linarith
  · have h1 : 0 < a * x 0 := mul_pos ha' hx0
    have h2 : 0 ≤ b * y 0 := mul_nonneg hb hy0.le
    linarith

theorem closure_sdHalf (m : ℕ) :
    closure (HalfSpace m) = {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx ↦ show 0 ≤ x 0 from le_of_lt (mem_sdHalf.mp hx))
      (isClosed_le continuous_const (coordZeroL m).continuous)
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
    refine ⟨x + (ε / 2) • e₀, ?_, ?_⟩
    · change 0 < (x + (ε / 2) • e₀) 0
      simp only [e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
      have hx0 : 0 ≤ x 0 := hx
      linarith
    · have he0 : ‖e₀‖ = 1 := by simp [e₀]
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), he0, mul_one]
      linarith

theorem mem_closure_halfSpace {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ closure (HalfSpace m) ↔ 0 ≤ x 0 := by
  rw [closure_sdHalf]; rfl

theorem frontier_sdHalf (m : ℕ) :
    frontier (HalfSpace m) = {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = 0} := by
  rw [frontier, closure_sdHalf, (isOpen_sdHalf m).interior_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, HalfSpace, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

theorem mem_frontier_halfSpace {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ frontier (HalfSpace m) ↔ x 0 = 0 := by
  rw [frontier_sdHalf]; rfl

/-- Reflection linear isometry across `{x 0 = 0}`, negating the zeroth coordinate. -/
def reflectZero (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun x := WithLp.toLp 2 (fun i ↦ if i = 0 then -x 0 else x i)
  map_add' x y := by
    ext i
    by_cases hi : i = 0
    · simp [hi]; ring
    · simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  invFun x := WithLp.toLp 2 (fun i ↦ if i = 0 then -x 0 else x i)
  left_inv x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  right_inv x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 0 <;> simp [hi]

@[simp]
theorem reflectZero_apply_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    reflectZero m x 0 = -x 0 := by
  simp [reflectZero]

@[simp]
theorem reflectZero_apply_succ (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    reflectZero m x j.succ = x j.succ := by
  simp [reflectZero, Fin.succ_ne_zero]

@[simp]
theorem reflectZero_involutive (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    reflectZero m (reflectZero m x) = x := by
  ext i
  by_cases hi : i = 0 <;> simp [reflectZero, hi]

theorem reflectZero_eq_self_of_zero {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x 0 = 0) : reflectZero m x = x := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [hx]
  · simp [reflectZero, hi]

/-- Projection from `ℝ^{k+2}` onto the tangential coordinates `ℝ^{k+1}`. -/
def tailCLM (k : ℕ) : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin (k + 1) ↦ x i.succ)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    1
    (fun x ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      conv_rhs => rw [Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (sq_nonneg ‖x 0‖))

@[simp]
theorem tailCLM_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) (i : Fin (k + 1)) :
    tailCLM k x i = x i.succ := by
  simp only [tailCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply]

theorem norm_tailCLM_le (k : ℕ) : ‖tailCLM k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [tailCLM_apply]
    exact le_add_of_nonneg_left (sq_nonneg ‖x 0‖)

/-- Combine a normal coordinate `t : ℝ` and tangential coordinates `y : ℝ^{k+1}` into `ℝ^{k+2}`. -/
def mkCoord (k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  WithLp.toLp 2 (Fin.cons t y.ofLp)

@[simp]
theorem mkCoord_zero (k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    mkCoord k t y 0 = t := by
  simp only [mkCoord, PiLp.toLp_apply, Fin.cons_zero]

@[simp]
theorem mkCoord_succ (k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    mkCoord k t y i.succ = y i := by
  simp only [mkCoord, PiLp.toLp_apply, Fin.cons_succ]

@[simp]
theorem tailCLM_mkCoord (k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (k + 1))) :
    tailCLM k (mkCoord k t y) = y := by
  ext i; simp

@[simp]
theorem mkCoord_coordZero_tail (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    mkCoord k (x 0) (tailCLM k x) = x := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

theorem continuous_mkCoord (k : ℕ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) ↦ mkCoord k p.1 p.2 := by
  let L : ℝ × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    LinearMap.mkContinuous
      { toFun := fun r : ℝ × EuclideanSpace ℝ (Fin (k + 1)) ↦ mkCoord k r.1 r.2
        map_add' := fun r₁ r₂ ↦ by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        map_smul' := fun c r ↦ by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp }
      2
      (fun r ↦ by
        change ‖mkCoord k r.1 r.2‖ ≤ 2 * ‖r‖
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ]
        have h1 : ‖r.1‖ ≤ ‖r‖ := norm_fst_le r
        have h2 : ‖r.2‖ ≤ ‖r‖ := norm_snd_le r
        have hsum : ∑ i : Fin (k + 1), ‖r.2 i‖ ^ 2 = ‖r.2‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp only [mkCoord_zero, mkCoord_succ, hsum]
        calc √(‖r.1‖ ^ 2 + ‖r.2‖ ^ 2) ≤ √(‖r‖ ^ 2 + ‖r‖ ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              nlinarith [norm_nonneg r.1, norm_nonneg r.2, norm_nonneg r]
          _ ≤ √((2 * ‖r‖) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              nlinarith [norm_nonneg r]
          _ = 2 * ‖r‖ := Real.sqrt_sq (by positivity))
  exact L.continuous

theorem norm_mkCoord_sub_mkCoord_same_zero (k : ℕ) (t : ℝ)
    (y z : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖mkCoord k t y - mkCoord k t z‖ = ‖y - z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, mkCoord_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, mkCoord_succ]

end Geometry

/-! ### Singular-derivative Hölder criterion on the upper half-space -/

section SingularHolder

variable {m : ℕ} {α : ℝ≥0} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vertical-lift difference bound: if `‖DG(x)‖ ≤ A (x 0)^{α - 1}` on `HalfSpace m`, then
moving vertically by `h ≥ 0` changes `G` by at most `(A / α) h^α`. -/
private theorem norm_sub_vertical_le (hα : 0 < α) (hα1 : α < 1) {A : ℝ} (hA : 0 ≤ A)
    {G : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hG_diff : ∀ x ∈ HalfSpace m, DifferentiableAt ℝ G x)
    (hG_bound : ∀ x ∈ HalfSpace m, ‖fderiv ℝ G x‖ ≤ A * (x 0) ^ ((α : ℝ) - 1))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ HalfSpace m) {h : ℝ} (hh : 0 ≤ h) :
    ‖G (x + h • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) - G x‖ ≤
      A * (h ^ (α : ℝ) / (α : ℝ)) := by
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  set f : ℝ → F := fun s ↦ G (x + s • e₀) - G x
  set f' : ℝ → F := fun s ↦ fderiv ℝ G (x + s • e₀) e₀
  set B : ℝ → ℝ := fun s ↦ A * (((x 0 + s) ^ (α : ℝ) - (x 0) ^ (α : ℝ)) / (α : ℝ))
  set B' : ℝ → ℝ := fun s ↦ A * (x 0 + s) ^ ((α : ℝ) - 1)
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hmem : ∀ s : ℝ, 0 ≤ s → x + s • e₀ ∈ HalfSpace m := fun s hs ↦ by
    change 0 < (x + s • e₀) 0
    simp only [e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    have hx0 : 0 < x 0 := hx
    linarith
  have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ x + t • e₀) e₀ s := fun s ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const e₀).const_add x
  have hf_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt f (f' s) s := fun s hs ↦
    ((hG_diff _ (hmem s hs)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).sub_const (G x)
  have hB_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt B (B' s) s := fun s hs ↦ by
    have hpos : 0 < x 0 + s := by have hx0 : 0 < x 0 := hx; linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 s := (hasDerivAt_id s).const_add (x 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ (x 0 + t) ^ (α : ℝ))
        (1 * (α : ℝ) * (x 0 + s) ^ ((α : ℝ) - 1)) s :=
      h1.rpow_const (p := (α : ℝ)) (Or.inl hpos.ne')
    have h3 := ((h2.sub_const ((x 0) ^ (α : ℝ))).div_const (α : ℝ)).const_mul A
    have hα_ne : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
    convert h3 using 1
    simp only [B']
    field_simp [hα_ne]
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := h)
    (f := f) (f' := f') (B := B) (B' := B')
    (fun s hs ↦ (hf_deriv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf_deriv s hs.1).hasDerivWithinAt)
    (by simp [f, B])
    (fun s hs ↦ (hB_deriv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hB_deriv s hs.1).hasDerivWithinAt)
    (fun s hs ↦ by
      have hcoord : (x + s • e₀) 0 = x 0 + s := by
        simp only [e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
      calc ‖f' s‖ ≤ ‖fderiv ℝ G (x + s • e₀)‖ * ‖e₀‖ := (fderiv ℝ G _).le_opNorm e₀
        _ = ‖fderiv ℝ G (x + s • e₀)‖ := by rw [he0_norm, mul_one]
        _ ≤ A * ((x + s • e₀) 0) ^ ((α : ℝ) - 1) := hG_bound _ (hmem s hs.1)
        _ = B' s := by rw [hcoord])
    (right_mem_Icc.mpr hh)
  have hrpow : (x 0 + h) ^ (α : ℝ) - (x 0) ^ (α : ℝ) ≤ h ^ (α : ℝ) := by
    have hadd := Real.rpow_add_le_add_rpow (le_of_lt hx) hh α.coe_nonneg (le_of_lt hα1)
    linarith
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα
  calc ‖G (x + h • e₀) - G x‖ ≤ B h := hle
    _ = A * (((x 0 + h) ^ (α : ℝ) - (x 0) ^ (α : ℝ)) / (α : ℝ)) := rfl
    _ ≤ A * (h ^ (α : ℝ) / (α : ℝ)) := by gcongr

/-- **Universal half-space Hölder criterion**: if `G` is differentiable on `HalfSpace m` with
`‖fderiv ℝ G x‖ ≤ A * (x 0)^(α - 1)` (`0 < α < 1`, `0 ≤ A`), then `G` is `α`-Hölder on
`HalfSpace m` with constant `(2 * 2^α / α + 1) * A`. -/
theorem holderOnWith_of_norm_fderiv_le_rpow_halfSpace (hα : 0 < α) (hα1 : α < 1)
    {A : ℝ} (hA : 0 ≤ A) {G : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hG_diff : ∀ x ∈ HalfSpace m, DifferentiableAt ℝ G x)
    (hG_bound : ∀ x ∈ HalfSpace m, ‖fderiv ℝ G x‖ ≤ A * (x 0) ^ ((α : ℝ) - 1)) :
    HolderOnWith (((2 * (2 : ℝ) ^ (α : ℝ) / (α : ℝ) + 1) * A).toNNReal) α G (HalfSpace m) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα
  have hC_nonneg : 0 ≤ (2 * (2 : ℝ) ^ (α : ℝ) / (α : ℝ) + 1) * A := by positivity
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC_nonneg]
  set d := ‖x - y‖
  rcases (norm_nonneg (x - y)).eq_or_lt with hd0 | hd_pos
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
    subst hxy
    simp only [sub_self, norm_zero, d]
    positivity
  have hd_pos' : 0 < d := hd_pos
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  set x' := x + (2 * d) • e₀
  set y' := y + (2 * d) • e₀
  have hvx : ‖G x' - G x‖ ≤ A * ((2 * d) ^ (α : ℝ) / (α : ℝ)) :=
    norm_sub_vertical_le hα hα1 hA hG_diff hG_bound hx (by positivity)
  have hvy : ‖G y' - G y‖ ≤ A * ((2 * d) ^ (α : ℝ) / (α : ℝ)) :=
    norm_sub_vertical_le hα hα1 hA hG_diff hG_bound hy (by positivity)
  -- On the convex strip `{z | 2 * d ≤ z 0}`, `‖fderiv ℝ G z‖ ≤ A * d^(α - 1)`.
  set S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | 2 * d ≤ z 0}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change 2 * d ≤ (a • u + b • v) 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hu' : 2 * d ≤ u 0 := hu
    have hv' : 2 * d ≤ v 0 := hv
    nlinarith
  have hS_sub : S ⊆ HalfSpace m := fun z hz ↦ by
    change 0 < z 0
    have hz' : 2 * d ≤ z 0 := hz
    linarith
  have hx'S : x' ∈ S := by
    change 2 * d ≤ (x + (2 * d) • e₀) 0
    simp only [e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    have hx0 : 0 < x 0 := hx
    linarith
  have hy'S : y' ∈ S := by
    change 2 * d ≤ (y + (2 * d) • e₀) 0
    simp only [e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    have hy0 : 0 < y 0 := hy
    linarith
  have hS_bound : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ A * d ^ ((α : ℝ) - 1) := fun z hz ↦ by
    refine (hG_bound z (hS_sub hz)).trans ?_
    have hz' : d ≤ z 0 := by
      have : 2 * d ≤ z 0 := hz
      linarith
    have hpow : (z 0) ^ ((α : ℝ) - 1) ≤ d ^ ((α : ℝ) - 1) :=
      Real.rpow_le_rpow_of_nonpos hd_pos' hz' (by
        have : (α : ℝ) < 1 := hα1
        linarith)
    exact mul_le_mul_of_nonneg_left hpow hA
  have hhoriz : ‖G x' - G y'‖ ≤ A * d ^ (α : ℝ) := by
    have hmvt := hS_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hG_diff z (hS_sub hz)) hS_bound hy'S hx'S
    have hxy' : x' - y' = x - y := by simp only [x', y']; abel
    rw [hxy'] at hmvt
    refine hmvt.trans_eq ?_
    calc A * d ^ ((α : ℝ) - 1) * d
        = A * (d ^ ((α : ℝ) - 1) * d ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
      _ = A * d ^ ((α : ℝ) - 1 + 1) := by rw [← Real.rpow_add hd_pos']
      _ = A * d ^ (α : ℝ) := by ring_nf
  have htri : ‖G x - G y‖ ≤ ‖G x' - G x‖ + ‖G x' - G y'‖ + ‖G y' - G y‖ := by
    have h1 : ‖G x - G y‖ = ‖-(G x' - G x) + (G x' - G y') + (G y' - G y)‖ := by
      congr 1; abel
    have h2 := norm_add_le (-(G x' - G x) + (G x' - G y')) (G y' - G y)
    have h3 := norm_add_le (-(G x' - G x)) (G x' - G y')
    rw [norm_neg] at h3
    linarith
  have h2d : (2 * d) ^ (α : ℝ) = (2 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ) :=
    Real.mul_rpow (by norm_num) hd_pos'.le
  rw [h2d] at hvx hvy
  have hsum : A * ((2 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ) / (α : ℝ)) + A * d ^ (α : ℝ) +
      A * ((2 : ℝ) ^ (α : ℝ) * d ^ (α : ℝ) / (α : ℝ)) =
      (2 * (2 : ℝ) ^ (α : ℝ) / (α : ℝ) + 1) * A * d ^ (α : ℝ) := by ring
  linarith

end SingularHolder

/-! ### Coercive elliptic maximum principle on the upper half-space -/

section HalfSpaceMaximumPrinciple

variable {m : ℕ}

/-- One-sided coercive elliptic maximum principle on `closure (HalfSpace m)`: if `a` has
nonnegative quadratic form and trace at most `T`, `‖b‖ ≤ β`, `γ ≥ γ₀ > 0`, `u ∈ C⁰(closure H) ∩
C²(H)` is bounded above on `closure H`, `u ≤ F / γ₀` on `frontier H`, and `-F ≤ L u - γ u` on
`H` (`F ≥ 0`), then `u ≤ F / γ₀` on `closure H`. -/
theorem le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_halfSpace
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {γ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {γ₀ β T F : ℝ}
    (hγ₀ : 0 < γ₀) (hF : 0 ≤ F)
    (ha_nonneg : ∀ x ∈ HalfSpace m, ∀ (ξ : EuclideanSpace ℝ (Fin (m + 1))),
      0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x ∈ HalfSpace m, (a x).trace ≤ T)
    (hb : ∀ x ∈ HalfSpace m, ‖b x‖ ≤ β)
    (hγ : ∀ x ∈ HalfSpace m, γ₀ ≤ γ x)
    (hu_cont : ContinuousOn u (closure (HalfSpace m)))
    (hu_cd : ContDiffOn ℝ 2 u (HalfSpace m))
    (hu_bdry : ∀ z ∈ frontier (HalfSpace m), u z ≤ F / γ₀)
    (hbdd : BddAbove (u '' closure (HalfSpace m)))
    (hsub : ∀ x ∈ HalfSpace m, -F ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ u x (b x) - γ x * u x)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure (HalfSpace m)) :
    u x ≤ F / γ₀ := by
  obtain ⟨M, hM⟩ := hbdd
  have hMu : ∀ y ∈ closure (HalfSpace m), u y ≤ M := fun y hy ↦ hM ⟨y, hy, rfl⟩
  set K : ℝ := (2 * |T| + β ^ 2 / γ₀ + 1) / γ₀
  have hK : 0 < K := by positivity
  set ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ K + ‖y‖ ^ 2
  have hψ_pos : ∀ y, 0 < ψ y := fun y ↦ add_pos_of_pos_of_nonneg hK (sq_nonneg _)
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_const.add (contDiff_norm_sq ℝ)
  have hLψ : ∀ y ∈ HalfSpace m, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ ψ) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ ψ y (b y) ≤
      2 * |T| + 2 * β * ‖y‖ := fun y hy ↦ by
    have hψ_eq : ψ = (fun _ ↦ K) +
        (1 : ℝ) • fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z‖ ^ 2 := by
      ext z; simp [ψ]
    rw [hψ_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul contDiffAt_const
      (contDiff_norm_sq ℝ).contDiffAt, sum_mul_fderiv_fderiv_add_fderiv_norm_sq]
    simp only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, _root_.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, one_mul]
    have htr : (a y).trace ≤ |T| := (ha_tr y hy).trans (le_abs_self T)
    have hin : ⟪y, b y⟫ ≤ β * ‖y‖ := by
      calc ⟪y, b y⟫ ≤ ‖y‖ * ‖b y‖ := real_inner_le_norm y (b y)
        _ ≤ ‖y‖ * β := mul_le_mul_of_nonneg_left (hb y hy) (norm_nonneg y)
        _ = β * ‖y‖ := mul_comm _ _
    linarith
  have hγψ : ∀ y, 2 * |T| + 2 * β * ‖y‖ + 1 ≤ γ₀ * ψ y := fun y ↦ by
    have hsq : 0 ≤ γ₀ * (‖y‖ - β / γ₀) ^ 2 := mul_nonneg hγ₀.le (sq_nonneg _)
    have hid : γ₀ * ψ y = 2 * |T| + 2 * β * ‖y‖ + 1 + γ₀ * (‖y‖ - β / γ₀) ^ 2 := by
      simp only [ψ, K]
      field_simp
      ring
    linarith
  suffices hε_all : ∀ ε : ℝ, 0 < ε → u x ≤ F / γ₀ + ε * ψ x by
    by_contra hlt
    rw [not_le] at hlt
    have hε : 0 < (u x - F / γ₀) / (2 * ψ x) :=
      div_pos (sub_pos.mpr hlt) (by positivity [hψ_pos x])
    have h1 := hε_all _ hε
    have h2 : (u x - F / γ₀) / (2 * ψ x) * ψ x = (u x - F / γ₀) / 2 := by
      have hne : ψ x ≠ 0 := (hψ_pos x).ne'
      field_simp
    linarith
  intro ε hε
  set u₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ u y - F / γ₀
  set w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := u₀ + (-ε) • ψ
  have hw_apply : ∀ y, w y = u y - F / γ₀ - ε * ψ y := fun y ↦ by
    simp only [w, u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  set R : ℝ := max (‖x‖ + 1) (max 1 (|M - F / γ₀| / ε + 1))
  have hR_x : ‖x‖ ≤ R := by
    have := le_max_left (‖x‖ + 1) (max 1 (|M - F / γ₀| / ε + 1))
    linarith
  have hR1 : 1 ≤ R := (le_max_left 1 _).trans (le_max_right _ _)
  set S : Set (EuclideanSpace ℝ (Fin (m + 1))) := closure (HalfSpace m) ∩ closedBall 0 R
  have hS_comp : IsCompact S := (isCompact_closedBall 0 R).inter_left isClosed_closure
  have hxS : x ∈ S := ⟨hx, by rw [mem_closedBall, dist_zero_right]; exact hR_x⟩
  have hw_cont : ContinuousOn w S :=
    ((hu_cont.sub continuousOn_const).add
      (hψ_cd.continuous.continuousOn.const_smul (-ε))).mono inter_subset_left
  obtain ⟨xStar, hxStarS, hxStarMax⟩ := hS_comp.exists_isMaxOn ⟨x, hxS⟩ hw_cont
  have hw_nonpos : w xStar ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hxStar_not_bdry : xStar ∉ frontier (HalfSpace m) := by
      intro hbd
      have h1 := hu_bdry xStar hbd
      have h2 := hw_apply xStar
      have h3 : 0 < ε * ψ xStar := mul_pos hε (hψ_pos xStar)
      linarith
    have hxStar_open : xStar ∈ HalfSpace m := by
      have hge : 0 ≤ xStar 0 := mem_closure_halfSpace.mp hxStarS.1
      have hne : xStar 0 ≠ 0 := fun h0 ↦ hxStar_not_bdry (mem_frontier_halfSpace.mpr h0)
      exact lt_of_le_of_ne hge hne.symm
    have hglobal : ∀ y ∈ closure (HalfSpace m), w y ≤ w xStar := fun y hy ↦ by
      by_cases hyB : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R
      · exact isMaxOn_iff.mp hxStarMax y ⟨hy, hyB⟩
      · rw [mem_closedBall, dist_zero_right, not_le] at hyB
        have hy2 : R < ‖y‖ ^ 2 := by nlinarith
        have hR_gt : |M - F / γ₀| / ε < R := by
          have h1 : |M - F / γ₀| / ε + 1 ≤ R :=
            (le_max_right 1 _).trans (le_max_right _ _)
          linarith
        have hεR : M - F / γ₀ < ε * R := by
          have h1 : |M - F / γ₀| < ε * R := by
            rw [mul_comm]; exact (div_lt_iff₀ hε).mp hR_gt
          exact (le_abs_self _).trans_lt h1
        have hεψ : ε * R < ε * ψ y := by
          refine mul_lt_mul_of_pos_left ?_ hε
          simp only [ψ]
          linarith
        have hwy : w y < 0 := by
          rw [hw_apply y]
          linarith [hMu y hy]
        linarith
    have hLocMax : IsLocalMax w xStar :=
      Filter.eventually_of_mem ((isOpen_sdHalf m).mem_nhds hxStar_open)
        fun y hy ↦ hglobal y (subset_closure hy)
    have hu_at : ContDiffAt ℝ 2 u xStar :=
      hu_cd.contDiffAt ((isOpen_sdHalf m).mem_nhds hxStar_open)
    have hu₀_at : ContDiffAt ℝ 2 u₀ xStar := hu_at.sub contDiffAt_const
    have hw_at : ContDiffAt ℝ 2 w xStar := hu₀_at.add (hψ_cd.contDiffAt.const_smul (-ε))
    have hFγ : 0 ≤ F / γ₀ := div_nonneg hF hγ₀.le
    have hu_gt : F / γ₀ + ε * ψ xStar < u xStar := by
      have := hw_apply xStar; linarith
    have hu_pos : 0 < u xStar := by linarith [mul_pos hε (hψ_pos xStar)]
    have hγu : F + ε * (2 * |T| + 2 * β * ‖xStar‖ + 1) ≤ γ xStar * u xStar := by
      have h1 : γ₀ * (F / γ₀ + ε * ψ xStar) ≤ γ₀ * u xStar :=
        mul_le_mul_of_nonneg_left hu_gt.le hγ₀.le
      have h2 : γ₀ * u xStar ≤ γ xStar * u xStar :=
        mul_le_mul_of_nonneg_right (hγ xStar hxStar_open) hu_pos.le
      have h3 : γ₀ * (F / γ₀) = F := mul_div_cancel₀ F hγ₀.ne'
      nlinarith [hγψ xStar]
    have hu₀_eq : u₀ = u + (-1 : ℝ) • fun _ ↦ F / γ₀ := by
      ext z; simp [u₀, sub_eq_add_neg]
    have hLu₀ : ∑ i, ∑ j, a xStar i j * fderiv ℝ (fderiv ℝ u₀) xStar
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u₀ xStar (b xStar) =
        ∑ i, ∑ j, a xStar i j * fderiv ℝ (fderiv ℝ u) xStar
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ u xStar (b xStar) := by
      rw [hu₀_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul hu_at contDiffAt_const]
      simp
    refine not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos
      (ha_nonneg xStar hxStar_open) hw_at (v := b xStar) ?_ hLocMax
    rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul hu₀_at hψ_cd.contDiffAt, hLu₀]
    nlinarith [hsub xStar hxStar_open, hLψ xStar hxStar_open]
  have hwx : w x ≤ 0 := (isMaxOn_iff.mp hxStarMax x hxS).trans hw_nonpos
  rw [hw_apply x] at hwx
  linarith

/-- Two-sided coercive elliptic supremum bound on `closure (HalfSpace m)` for functions
vanishing on `frontier (HalfSpace m)`. -/
theorem abs_le_div_halfSpace
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {γ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {γ₀ β T F : ℝ}
    (hγ₀ : 0 < γ₀) (hF : 0 ≤ F)
    (ha_nonneg : ∀ x ∈ HalfSpace m, ∀ (ξ : EuclideanSpace ℝ (Fin (m + 1))),
      0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x ∈ HalfSpace m, (a x).trace ≤ T)
    (hb : ∀ x ∈ HalfSpace m, ‖b x‖ ≤ β)
    (hγ : ∀ x ∈ HalfSpace m, γ₀ ≤ γ x)
    (hu_cont : ContinuousOn u (closure (HalfSpace m)))
    (hu_cd : ContDiffOn ℝ 2 u (HalfSpace m))
    (hu_bdry : ∀ z ∈ frontier (HalfSpace m), u z = 0)
    (hbdd : Bornology.IsBounded (u '' closure (HalfSpace m)))
    (hL : ∀ x ∈ HalfSpace m, |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ u x (b x) - γ x * u x| ≤ F)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure (HalfSpace m)) :
    |u x| ≤ F / γ₀ := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hMu : ∀ y ∈ closure (HalfSpace m), |u y| ≤ M := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM (u y) ⟨y, hy, rfl⟩
  have hFγ : 0 ≤ F / γ₀ := div_nonneg hF hγ₀.le
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg := le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_halfSpace (u := -u)
      hγ₀ hF ha_nonneg ha_tr hb hγ hu_cont.neg hu_cd.neg
      (fun z hz ↦ by simp only [Pi.neg_apply, hu_bdry z hz, neg_zero]; exact hFγ)
      ⟨M, by
        rintro _ ⟨y, hy, rfl⟩
        simp only [Pi.neg_apply]
        linarith [(abs_le.mp (hMu y hy)).1]⟩
      (fun y hy ↦ by
        rw [sum_mul_fderiv_fderiv_add_fderiv_neg, Pi.neg_apply, mul_neg]
        linarith [(abs_le.mp (hL y hy)).2]) hx
    rw [Pi.neg_apply] at hneg
    linarith
  · exact le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_halfSpace hγ₀ hF ha_nonneg
      ha_tr hb hγ hu_cont hu_cd (fun z hz ↦ by rw [hu_bdry z hz]; exact hFγ)
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact le_of_abs_le (hMu y hy)⟩
      (fun y hy ↦ (abs_le.mp (hL y hy)).1) hx

/-- Uniqueness for coercive Dirichlet problems on `HalfSpace m`: two bounded solutions in
`C⁰(closure H) ∩ C²(H)` agreeing on `frontier H` and having the same operator image on `H`
coincide everywhere on `closure H`. -/
theorem eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_halfSpace
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {γ u v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {γ₀ β T : ℝ}
    (hγ₀ : 0 < γ₀)
    (ha_nonneg : ∀ x ∈ HalfSpace m, ∀ (ξ : EuclideanSpace ℝ (Fin (m + 1))),
      0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x ∈ HalfSpace m, (a x).trace ≤ T)
    (hb : ∀ x ∈ HalfSpace m, ‖b x‖ ≤ β)
    (hγ : ∀ x ∈ HalfSpace m, γ₀ ≤ γ x)
    (hu_cont : ContinuousOn u (closure (HalfSpace m)))
    (hv_cont : ContinuousOn v (closure (HalfSpace m)))
    (hu_cd : ContDiffOn ℝ 2 u (HalfSpace m))
    (hv_cd : ContDiffOn ℝ 2 v (HalfSpace m))
    (hbdry : ∀ z ∈ frontier (HalfSpace m), u z = v z)
    (hbdd : Bornology.IsBounded ((u - v) '' closure (HalfSpace m)))
    (hL : ∀ x ∈ HalfSpace m,
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (b x) - γ x * u x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ v x (b x) - γ x * v x)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure (HalfSpace m)) :
    u x = v x := by
  have hsub_eq : u - v = u + (-1 : ℝ) • v := by ext y; simp [sub_eq_add_neg]
  have hzero := abs_le_div_halfSpace (u := u - v) (F := 0)
    hγ₀ le_rfl ha_nonneg ha_tr hb hγ (hu_cont.sub hv_cont) (hu_cd.sub hv_cd)
    (fun z hz ↦ by simp [Pi.sub_apply, hbdry z hz]) hbdd
    (fun y hy ↦ by
      have hu_at : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt ((isOpen_sdHalf m).mem_nhds hy)
      have hv_at : ContDiffAt ℝ 2 v y := hv_cd.contDiffAt ((isOpen_sdHalf m).mem_nhds hy)
      rw [hsub_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul hu_at hv_at, ← hsub_eq, Pi.sub_apply]
      have hyL := hL y hy
      have hdiff : ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u y (b y) +
          -1 * (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ v y (b y)) -
          γ y * (u y - v y) = 0 := by linarith
      rw [hdiff, abs_zero]) hx
  rw [zero_div, abs_nonpos_iff, Pi.sub_apply, sub_eq_zero] at hzero
  exact hzero

end HalfSpaceMaximumPrinciple

end TauCeti.PDE
