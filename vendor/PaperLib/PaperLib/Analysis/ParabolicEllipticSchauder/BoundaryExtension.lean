module

public import PaperLib.Analysis.ParabolicEllipticSchauder.ReflectedCoeffs
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import PaperLib.Analysis.ParabolicEllipticSchauder.InteriorLift

/-!
# Piecewise Hölder Products and Global Coercive Extension of Reflected Coefficients

This module establishes coefficient-level analytic ingredients for reflected boundary operators
across a flattened $C^{2,\theta}$ boundary patch, proved under standard Lean axioms:

1. **Piecewise-Hölder product across an affine hyperplane**
   (`holderOnWith_piecewise_mul_of_hyperplane` and its Euclidean hyperplane specialization
   `holderOnWith_piecewise_mul_of_zero_hyperplane`): if `p` is bounded and `α`-Hölder separately
   on the half-spaces `{ℓ y ≥ c}` and `{ℓ y < c}` of a convex set `s` in a real normed vector
   space `E` (possibly jumping across `{ℓ y = c}`), and `q` is bounded and `α`-Hölder on `s` with
   `q = 0` on `s ∩ {ℓ y = c}`, then `p * q` is `α`-Hölder on `s` with constant
   `Kp * Mq + 2 * Mp * Kq`.
2. **Entrywise derivatives of `χ.reflectedPrincipal`**
   (`ConormalChart.reflectedPrincipal_deriv_data`): on `ball 0 χ.radius \ {y_m = 0}`,
   `∂_i Â_{ij}` agrees with an explicit function `d i j` that is globally `θ`-Hölder on
   `ball 0 χ.radius` when `j ≠ Fin.last m` (even reflection via `vertFold`), and piecewise
   `θ`-Hölder across `{y_m = 0}` when `j = Fin.last m`.
3. **Global uniformly elliptic Lipschitz/Hölder matrix extension**
   (`ConormalChart.exists_global_reflectedPrincipal_ext`): for every radius `0 < r < χ.radius`,
   blending `χ.reflectedPrincipal` with the identity matrix via an even radial cutoff supported in
   `closedBall 0 ((r + χ.radius) / 2)` yields a global matrix field `Ā` on `ℝ^{m+1}` that agrees
   with `χ.reflectedPrincipal` on `closedBall 0 r`, is globally uniformly elliptic, globally
   Lipschitz, globally `θ`-Hölder (packaged in `HolderSpace`), differentiable off `{y_m = 0}`,
   and has globally bounded a.e.-measurable divergence drift `b_A`.

## Main declarations

* `PaperLib.PDE.holderOnWith_piecewise_mul_of_hyperplane`
* `PaperLib.PDE.holderOnWith_piecewise_mul_of_zero_hyperplane`
* `PaperLib.PDE.ConormalChart.reflectedPrincipal_deriv_data`
* `PaperLib.PDE.ConormalChart.exists_global_reflectedPrincipal_ext`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Grad. Stud.
  Math. **12**, Amer. Math. Soc., 1996, DOI: 10.1090/gsm/012.
* G. M. Lieberman, *Oblique Derivative Problems for Elliptic Equations*, World Scientific, 2012,
  DOI: 10.1142/8679.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI: 10.1007/978-3-642-61798-0.
* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math.
  **12** (1959), 623–727, DOI: 10.1002/cpa.3160120405.
* Companion exposition (`BoundaryExtension.tex`):
  `\label{sec:pes-boundary-extension}`, `\label{thm:pes-piecewise-holder-hyperplane}`,
  `\label{cor:pes-piecewise-holder-zero-hyperplane}`,
  `\label{thm:pes-reflected-principal-deriv-data}`,
  `\label{thm:pes-global-reflected-principal-ext}`.
-/

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace Filter TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
open scoped BoundedContinuousFunction

namespace PaperLib.PDE

open TauCeti.PDE

/-! ### Piecewise Hölder Product Across an Affine Hyperplane -/

section PiecewiseHolder

/-- If `p_pos` and `p_neg` are bounded by `Mp` and `α`-Hölder with constant `Kp` on a convex set
`s` in a real normed vector space `E`, and `q` is bounded by `Mq` and `α`-Hölder with constant `Kq`
on `s` while vanishing on `{ℓ y = c}`, then `(if c ≤ ℓ y then p_pos y else p_neg y) * q y` is
`α`-Hölder on `s` with constant `Kp * Mq + 2 * Mp * Kq`. -/
public theorem holderOnWith_piecewise_mul_of_hyperplane
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    {Mp Mq : ℝ} {α Kp Kq : ℝ≥0} (hMp : 0 ≤ Mp) (hMq : 0 ≤ Mq)
    {p_pos p_neg q : E → ℝ}
    (hp_pos_bd : ∀ y ∈ s, |p_pos y| ≤ Mp)
    (hp_neg_bd : ∀ y ∈ s, |p_neg y| ≤ Mp)
    (hp_pos_hold : HolderOnWith Kp α p_pos s)
    (hp_neg_hold : HolderOnWith Kp α p_neg s)
    (hq_bd : ∀ y ∈ s, |q y| ≤ Mq)
    (hq_hold : HolderOnWith Kq α q s)
    (hq_zero : ∀ y ∈ s, ℓ y = c → q y = 0) :
    HolderOnWith ((Kp : ℝ) * Mq + 2 * Mp * (Kq : ℝ)).toNNReal α
      (fun y ↦ (if c ≤ ℓ y then p_pos y else p_neg y) * q y) s := by
  have hC_nn : 0 ≤ (Kp : ℝ) * Mq + 2 * Mp * (Kq : ℝ) := by positivity
  refine holderOnWith_of_norm_sub_le hC_nn fun x hx y hy ↦ ?_
  rw [Real.norm_eq_abs]
  have hsame : ∀ p : E → ℝ,
      (∀ z ∈ s, |p z| ≤ Mp) → HolderOnWith Kp α p s →
      |p x * q x - p y * q y| ≤
        ((Kp : ℝ) * Mq + 2 * Mp * (Kq : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by
    intro p hp_bd hp_hold
    have hsplit : p x * q x - p y * q y = (p x - p y) * q x + p y * (q x - q y) := by ring
    rw [hsplit]
    have h1 : |(p x - p y) * q x| ≤ (Kp : ℝ) * Mq * ‖x - y‖ ^ (α : ℝ) := by
      rw [abs_mul]
      have hd : |p x - p y| ≤ (Kp : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hp_hold.dist_le hx hy
      calc |p x - p y| * |q x|
          ≤ ((Kp : ℝ) * ‖x - y‖ ^ (α : ℝ)) * Mq :=
            mul_le_mul hd (hq_bd x hx) (abs_nonneg _) (by positivity)
        _ = (Kp : ℝ) * Mq * ‖x - y‖ ^ (α : ℝ) := by ring
    have h2 : |p y * (q x - q y)| ≤ Mp * (Kq : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
      rw [abs_mul]
      have hd : |q x - q y| ≤ (Kq : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hq_hold.dist_le hx hy
      calc |p y| * |q x - q y|
          ≤ Mp * ((Kq : ℝ) * ‖x - y‖ ^ (α : ℝ)) :=
            mul_le_mul (hp_bd y hy) hd (abs_nonneg _) hMp
        _ = Mp * (Kq : ℝ) * ‖x - y‖ ^ (α : ℝ) := by ring
    have hnon : 0 ≤ Mp * (Kq : ℝ) * ‖x - y‖ ^ (α : ℝ) := by positivity
    calc |(p x - p y) * q x + p y * (q x - q y)|
        ≤ |(p x - p y) * q x| + |p y * (q x - q y)| := abs_add_le _ _
      _ ≤ (Kp : ℝ) * Mq * ‖x - y‖ ^ (α : ℝ) +
            Mp * (Kq : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
          add_le_add h1 h2
      _ ≤ ((Kp : ℝ) * Mq + 2 * Mp * (Kq : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by linarith
  have hcross : ∀ a ∈ s, ∀ b ∈ s, c ≤ ℓ a → ℓ b < c →
      |p_pos a * q a - p_neg b * q b| ≤
        ((Kp : ℝ) * Mq + 2 * Mp * (Kq : ℝ)) * ‖a - b‖ ^ (α : ℝ) := by
    intro a ha b hb ha0 hb0
    have hden : 0 < ℓ a - ℓ b := by linarith
    let t : ℝ := (ℓ a - c) / (ℓ a - ℓ b)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha0) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    let z : E := (1 - t) • a + t • b
    have hzs : z ∈ s := hs ha hb (by linarith) ht0 (by ring)
    have hz0 : ℓ z = c := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [t]
      field_simp [hden.ne']
      ring
    have hqz : q z = 0 := hq_zero z hzs hz0
    have hnorm_a : ‖a - z‖ ≤ ‖a - b‖ := by
      have hsub : a - z = t • (a - b) := by dsimp only [z]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have hnorm_b : ‖b - z‖ ≤ ‖a - b‖ := by
      have hsub : b - z = (1 - t) • (b - a) := by dsimp only [z]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hqa : |q a| ≤ (Kq : ℝ) * ‖a - b‖ ^ (α : ℝ) := by
      have hd : |q a - q z| ≤ (Kq : ℝ) * ‖a - z‖ ^ (α : ℝ) := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hq_hold.dist_le ha hzs
      rw [hqz, sub_zero] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hnorm_a α.coe_nonneg) Kq.coe_nonneg)
    have hqb : |q b| ≤ (Kq : ℝ) * ‖a - b‖ ^ (α : ℝ) := by
      have hd : |q b - q z| ≤ (Kq : ℝ) * ‖b - z‖ ^ (α : ℝ) := by
        simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hq_hold.dist_le hb hzs
      rw [hqz, sub_zero] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hnorm_b α.coe_nonneg) Kq.coe_nonneg)
    have hnon : 0 ≤ (Kp : ℝ) * Mq * ‖a - b‖ ^ (α : ℝ) := by positivity
    calc |p_pos a * q a - p_neg b * q b|
        ≤ |p_pos a * q a| + |p_neg b * q b| := abs_sub _ _
      _ = |p_pos a| * |q a| + |p_neg b| * |q b| := by rw [abs_mul, abs_mul]
      _ ≤ Mp * ((Kq : ℝ) * ‖a - b‖ ^ (α : ℝ)) +
            Mp * ((Kq : ℝ) * ‖a - b‖ ^ (α : ℝ)) :=
          add_le_add (mul_le_mul (hp_pos_bd a ha) hqa (abs_nonneg _) hMp)
            (mul_le_mul (hp_neg_bd b hb) hqb (abs_nonneg _) hMp)
      _ ≤ ((Kp : ℝ) * Mq + 2 * Mp * (Kq : ℝ)) * ‖a - b‖ ^ (α : ℝ) := by linarith
  by_cases hxv : c ≤ ℓ x <;> by_cases hyv : c ≤ ℓ y
  · simp only [hxv, hyv, ↓reduceIte]
    exact hsame p_pos hp_pos_bd hp_pos_hold
  · simp only [hxv, hyv, ↓reduceIte]
    exact hcross x hx y hy hxv (not_le.mp hyv)
  · simp only [hxv, hyv, ↓reduceIte]
    rw [abs_sub_comm, norm_sub_rev]
    exact hcross y hy x hx hyv (not_le.mp hxv)
  · simp only [hxv, hyv, ↓reduceIte]
    exact hsame p_neg hp_neg_bd hp_neg_hold

/-- If `p_pos` and `p_neg` are bounded by `Mp` and `α`-Hölder with constant `Kp` on `ball 0 R`,
and `q` is bounded by `Mq` and `α`-Hölder with constant `Kq` on `ball 0 R` while vanishing on
`{verticalCoord y = 0}`, then `(if 0 ≤ verticalCoord y then p_pos y else p_neg y) * q y` is
`α`-Hölder on `ball 0 R` with constant `Kp * Mq + 2 * Mp * Kq`. -/
public theorem holderOnWith_piecewise_mul_of_zero_hyperplane {m : ℕ} {R Mp Mq : ℝ}
    {α Kp Kq : ℝ≥0} (hMp : 0 ≤ Mp) (hMq : 0 ≤ Mq)
    {p_pos p_neg q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hp_pos_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |p_pos y| ≤ Mp)
    (hp_neg_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |p_neg y| ≤ Mp)
    (hp_pos_hold : HolderOnWith Kp α p_pos (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hp_neg_hold : HolderOnWith Kp α p_neg (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hq_bd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |q y| ≤ Mq)
    (hq_hold : HolderOnWith Kq α q (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hq_zero : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
      verticalCoord y = 0 → q y = 0) :
    HolderOnWith ((Kp : ℝ) * Mq + 2 * Mp * (Kq : ℝ)).toNNReal α
      (fun y ↦ (if 0 ≤ verticalCoord y then p_pos y else p_neg y) * q y)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) := by
  simpa only [verticalCLM_apply] using
    holderOnWith_piecewise_mul_of_hyperplane (convex_ball 0 R) (verticalCLM m) 0 hMp hMq
      hp_pos_bd hp_neg_bd hp_pos_hold hp_neg_hold hq_bd hq_hold
      (fun y hy hy0 ↦ hq_zero y hy (by simpa only [verticalCLM_apply] using hy0))

example :
    (fun _ : ℝ ↦ (1 : ℝ)) ≠ (fun _ : ℝ ↦ (-1 : ℝ)) ∧
    HolderOnWith (((0 : ℝ≥0) : ℝ) * 1 + 2 * 1 * ((1 : ℝ≥0) : ℝ)).toNNReal 1
      (fun y : ℝ ↦
        (if (0 : ℝ) ≤ ContinuousLinearMap.id ℝ ℝ y then (1 : ℝ) else -1) * y)
      (ball (0 : ℝ) 1) := by
  refine ⟨fun h ↦ by have h0 := congrFun h 0; norm_num at h0, ?_⟩
  refine holderOnWith_piecewise_mul_of_hyperplane
    (convex_ball (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) 0 zero_le_one zero_le_one
    (p_pos := fun _ ↦ 1) (p_neg := fun _ ↦ -1) (q := fun x ↦ x)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) ?_ ?_ ?_ ?_ (fun y _ hy ↦ hy)
  · intro x _ y _
    simp
  · intro x _ y _
    simp
  · intro y hy
    simpa [Real.norm_eq_abs] using (mem_ball_zero_iff.mp hy).le
  · intro x _ y _
    simp

end PiecewiseHolder

/-! ### Derivatives of `χ.reflectedPrincipal` and Global Elliptic Extension -/

section GlobalExtension

variable {m : ℕ} {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : ConormalChart m θ Ω z)

/-- Explicit entrywise partial derivatives `d i j` of `χ.reflectedPrincipal` off `{y_m = 0}`:
on `ball 0 χ.radius \ {y_m = 0}`, `∂_i (Â_{ij})` agrees with `d i j`, where `d i j` is
`θ`-Hölder across `{y_m = 0}` when `j ≠ Fin.last m` and piecewise `θ`-Hölder (defined by
`p_pos i j` on `{y_m ≥ 0}` and `p_neg i j` on `{y_m < 0}`) when `j = Fin.last m`. -/
public theorem ConormalChart.reflectedPrincipal_deriv_data (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (d p_pos p_neg : Fin (m + 1) → Fin (m + 1) →
        EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (Md : ℝ) (Kd : ℝ≥0),
      0 ≤ Md ∧
      (∀ i j y, d i j y = if 0 ≤ verticalCoord y then p_pos i j y else p_neg i j y) ∧
      (∀ i j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
        verticalCoord y ≠ 0 →
          DifferentiableAt ℝ (fun w ↦ χ.reflectedPrincipal w i j) y ∧
          fderiv ℝ (fun w ↦ χ.reflectedPrincipal w i j) y (EuclideanSpace.single i 1) =
            d i j y) ∧
      (∀ i j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
        |p_pos i j y| ≤ Md ∧ |p_neg i j y| ≤ Md ∧ |d i j y| ≤ Md) ∧
      (∀ i j, HolderOnWith Kd θ.toNNReal (p_pos i j)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)) ∧
      (∀ i j, HolderOnWith Kd θ.toNNReal (p_neg i j)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)) ∧
      (∀ i j, j ≠ Fin.last m → HolderOnWith Kd θ.toNNReal (d i j)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)) := by
  obtain ⟨R, hR, hcd⟩ := χ.contDiffOn_and_holder_fderiv_pullbackPrincipal hθ0.le hθ1.le
  let h : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun i j y ↦
    pullbackPrincipal χ.map (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) y i j
  let sgn : Fin (m + 1) → ℝ := fun k ↦ if k = Fin.last m then (-1 : ℝ) else 1
  let p_pos : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun i j y ↦ fderiv ℝ (h i j) y (EuclideanSpace.single i 1)
  let p_neg : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun i j y ↦ sgn j * fderiv ℝ (h i j) (scrVertRefl m y) (EuclideanSpace.single i 1)
  let d : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun i j y ↦
    if 0 ≤ verticalCoord y then p_pos i j y else p_neg i j y
  have hsubR : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius ⊆ ball 0 R :=
    closedBall_subset_ball hR
  -- Extract uniform supremum bound `Md` and Hölder constant `Kd` over all `(i, j)`.
  have hent_bd : ∀ i j : Fin (m + 1),
      ∃ (Mij : ℝ) (Kij : ℝ≥0), 0 ≤ Mij ∧
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
          |p_pos i j y| ≤ Mij) ∧
        HolderOnWith Kij θ.toNNReal (p_pos i j)
          (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := by
    intro i j
    obtain ⟨hcd_ij, Cij, hCij⟩ := hcd i j
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hnorm_ei : ‖ei‖ = 1 := by simp [ei]
    have hcont : ContinuousOn (p_pos i j) (closedBall 0 χ.radius) :=
      ((ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp_continuousOn
        (hcd_ij.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).mono hsubR
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
      ).exists_bound_of_continuousOn hcont
    have hL : ‖ContinuousLinearMap.apply ℝ ℝ ei‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
      simpa [hnorm_ei] using L.le_opNorm ei
    have hhold : HolderOnWith Cij θ.toNNReal (p_pos i j) (closedBall 0 χ.radius) := by
      have hc := holderOnWith_clm_comp (ContinuousLinearMap.apply ℝ ℝ ei) hCij
      exact fun x hx y hy ↦ (hc x hx y hy).trans
        (mul_le_mul_of_nonneg_right
          (ENNReal.coe_le_coe.mpr (mul_le_of_le_one_left bot_le hL)) bot_le)
    exact ⟨max 0 M0, Cij, le_max_left _ _,
      fun y hy ↦ (Real.norm_eq_abs _ ▸ hM0 y hy).trans (le_max_right _ _), hhold⟩
  choose Mij Kij hMij_nn hMij_bd hKij_hold using hent_bd
  let Md : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Mij i j
  let Kd : ℝ≥0 := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Kij i j
  have hMd_nn : 0 ≤ Md :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij_nn i j
  have hMij_le : ∀ i j, Mij i j ≤ Md := fun i j ↦
    le_trans (Finset.single_le_sum (fun j' _ ↦ hMij_nn i j') (Finset.mem_univ j))
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hMij_nn i' j')
        (Finset.mem_univ i))
  have hKij_le : ∀ i j, Kij i j ≤ Kd := fun i j ↦
    le_trans (Finset.single_le_sum (fun j' _ ↦ bot_le) (Finset.mem_univ j))
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ bot_le)
        (Finset.mem_univ i))
  have hmaps_refl : MapsTo (scrVertRefl m)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := fun y hy ↦
    mem_closedBall_vertReflect.mpr hy
  have hmaps_fold : MapsTo (vertFold m)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius) := fun y hy ↦ by
    simpa only [mem_closedBall_zero_iff, norm_vertFold] using hy
  have hdiff_and_eq : ∀ i j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius,
      verticalCoord y ≠ 0 →
        DifferentiableAt ℝ (fun w ↦ χ.reflectedPrincipal w i j) y ∧
        fderiv ℝ (fun w ↦ χ.reflectedPrincipal w i j) y (EuclideanSpace.single i 1) =
          d i j y := by
    intro i j y hy hy0
    have hyR : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
      hsubR (ball_subset_closedBall hy)
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · have hU : IsOpen {w : EuclideanSpace ℝ (Fin (m + 1)) | verticalCoord w < 0} :=
        isOpen_lt (continuous_verticalCoord (m + 1)) continuous_const
      have hev : (fun w ↦ χ.reflectedPrincipal w i j) =ᶠ[𝓝 y]
          fun w ↦ (sgn i * sgn j) * h i j (scrVertRefl m w) := by
        filter_upwards [hU.mem_nhds hneg] with w hw
        rw [χ.reflectedPrincipal_of_neg hw, reflectMat_mul_mul_apply]
      have hρyR : scrVertRefl m y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
        hsubR (mem_closedBall_vertReflect.mpr (ball_subset_closedBall hy))
      have hdh : DifferentiableAt ℝ (h i j) (scrVertRefl m y) :=
        ((hcd i j).1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hρyR)
      let Lr := (fderiv ℝ (h i j) (scrVertRefl m y)).comp (scrVertRefl m).toContinuousLinearMap
      have hd_comp : HasFDerivAt (fun w ↦ h i j (scrVertRefl m w)) Lr y :=
        hdh.hasFDerivAt.comp y (scrVertRefl m).toContinuousLinearMap.hasFDerivAt
      have hd_mul : HasFDerivAt (fun w ↦ (sgn i * sgn j) * h i j (scrVertRefl m w))
          ((sgn i * sgn j) • Lr) y :=
        hd_comp.const_mul (sgn i * sgn j)
      have hd_ref : HasFDerivAt (fun w ↦ χ.reflectedPrincipal w i j)
          ((sgn i * sgn j) • Lr) y :=
        hd_mul.congr_of_eventuallyEq hev
      refine ⟨hd_ref.differentiableAt, ?_⟩
      rw [hd_ref.fderiv]
      simp only [Lr, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      have hRei : (scrVertRefl m).toContinuousLinearMap (EuclideanSpace.single i (1 : ℝ)) =
          sgn i • EuclideanSpace.single i (1 : ℝ) := by
        ext k
        change scrVertRefl m (EuclideanSpace.single i (1 : ℝ)) k =
          sgn i * EuclideanSpace.single i (1 : ℝ) k
        simp only [vertReflect_apply, PiLp.ofLp_single, Pi.single_apply]
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte, sgn]; split_ifs <;> ring
        · simp [hki]
      rw [hRei, map_smul, smul_eq_mul]
      have hsi_sq : sgn i * sgn i = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hnotle : ¬ 0 ≤ verticalCoord y := not_le.mpr hneg
      simp only [d, p_neg, hnotle, ↓reduceIte]
      calc sgn i * sgn j *
            (sgn i * fderiv ℝ (h i j) (scrVertRefl m y) (EuclideanSpace.single i 1))
          = (sgn i * sgn i) * (sgn j * fderiv ℝ (h i j) (scrVertRefl m y)
              (EuclideanSpace.single i 1)) := by ring
        _ = sgn j * fderiv ℝ (h i j) (scrVertRefl m y) (EuclideanSpace.single i 1) := by
            rw [hsi_sq, one_mul]
    · have hU : IsOpen {w : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord w} :=
        isOpen_lt continuous_const (continuous_verticalCoord (m + 1))
      have hev : (fun w ↦ χ.reflectedPrincipal w i j) =ᶠ[𝓝 y] h i j := by
        filter_upwards [hU.mem_nhds hpos] with w hw
        rw [χ.reflectedPrincipal_of_nonneg hw.le]
      have hdh : DifferentiableAt ℝ (h i j) y :=
        ((hcd i j).1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hyR)
      have hd_ref : HasFDerivAt (fun w ↦ χ.reflectedPrincipal w i j) (fderiv ℝ (h i j) y) y :=
        hdh.hasFDerivAt.congr_of_eventuallyEq hev
      refine ⟨hd_ref.differentiableAt, ?_⟩
      rw [hd_ref.fderiv]
      simp only [d, p_pos, hpos.le, ↓reduceIte]
  have hsgn_abs : ∀ j, |sgn j| = 1 := fun j ↦ by dsimp only [sgn]; split_ifs <;> norm_num
  refine ⟨d, p_pos, p_neg, Md, Kd, hMd_nn, fun _ _ _ ↦ rfl, hdiff_and_eq, ?_, ?_, ?_, ?_⟩
  · intro i j y hy
    have hyc : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius :=
      ball_subset_closedBall hy
    have h1 : |p_pos i j y| ≤ Md := (hMij_bd i j y hyc).trans (hMij_le i j)
    have h2 : |p_neg i j y| ≤ Md := by
      dsimp only [p_neg]
      rw [abs_mul, hsgn_abs j, one_mul]
      exact (hMij_bd i j (scrVertRefl m y) (hmaps_refl hyc)).trans (hMij_le i j)
    refine ⟨h1, h2, ?_⟩
    dsimp only [d]
    split_ifs
    · exact h1
    · exact h2
  · intro i j x hx y hy
    exact ((hKij_hold i j).mono ball_subset_closedBall x hx y hy).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (hKij_le i j)) bot_le)
  · intro i j x hx y hy
    have hdist_eq : edist (p_neg i j x) (p_neg i j y) =
        edist (p_pos i j (scrVertRefl m x)) (p_pos i j (scrVertRefl m y)) := by
      simp only [edist_dist, Real.dist_eq, p_neg, p_pos, ← mul_sub, abs_mul, hsgn_abs j, one_mul]
    rw [hdist_eq]
    have h1 := hKij_hold i j (scrVertRefl m x) (hmaps_refl (ball_subset_closedBall hx))
      (scrVertRefl m y) (hmaps_refl (ball_subset_closedBall hy))
    rw [(scrVertRefl m).isometry.edist_eq x y] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (hKij_le i j)) bot_le)
  · intro i j hj
    have hsj : sgn j = 1 := by simp [sgn, hj]
    have hfold_eq : d i j = (p_pos i j) ∘ (vertFold m) := by
      funext y
      dsimp only [d, Function.comp_apply]
      by_cases hy : 0 ≤ verticalCoord y
      · simp only [hy, ↓reduceIte, vertFold_of_nonneg hy]
      · simp only [hy, ↓reduceIte, vertFold_of_neg (not_le.mp hy), p_neg, p_pos, hsj, one_mul]
    rw [hfold_eq]
    intro x hx y hy
    have h1 := hKij_hold i j (vertFold m x) (hmaps_fold (ball_subset_closedBall hx))
      (vertFold m y) (hmaps_fold (ball_subset_closedBall hy))
    have hlip : edist (vertFold m x) (vertFold m y) ≤ edist x y := by
      simpa only [ENNReal.coe_one, one_mul] using (lipschitzWith_vertFold m).edist_le_mul x y
    calc edist ((p_pos i j ∘ vertFold m) x) ((p_pos i j ∘ vertFold m) y)
        ≤ (Kij i j : ℝ≥0∞) * edist (vertFold m x) (vertFold m y) ^ (θ.toNNReal : ℝ) := h1
      _ ≤ (Kd : ℝ≥0∞) * edist x y ^ (θ.toNNReal : ℝ) :=
          mul_le_mul' (ENNReal.coe_le_coe.mpr (hKij_le i j))
            (ENNReal.rpow_le_rpow hlip θ.toNNReal.coe_nonneg)

/-- **Global uniformly elliptic Lipschitz/Hölder extension of `χ.reflectedPrincipal`**:
blends `χ.reflectedPrincipal` with the identity matrix via an even radial cutoff supported in
`closedBall 0 ((r + χ.radius) / 2)`, yielding for any `0 < r < χ.radius` a global matrix field
`A_bar` agreeing with `χ.reflectedPrincipal` on `closedBall 0 r`, packaged in `HolderSpace`,
globally Lipschitz, differentiable off `{y_m = 0}`, with globally bounded a.e.-measurable
divergence drift `b_A`. -/
public theorem ConormalChart.exists_global_reflectedPrincipal_ext
    {r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr0 : 0 < r) (hr : r < χ.radius) :
    ∃ (A_bar : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (a_hs : Fin (m + 1) → Fin (m + 1) →
        HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
      (lam_bar Lam_bar B_A : ℝ),
      (∀ i j y, a_hs i j y = A_bar y i j) ∧
      UniformlyEllipticOn univ A_bar lam_bar Lam_bar ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        A_bar y = χ.reflectedPrincipal y) ∧
      (∀ i j, ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ A_bar y i j)) ∧
      (∀ y, verticalCoord y ≠ 0 → ∀ i j, DifferentiableAt ℝ (fun w ↦ A_bar w i j) y) ∧
      (∀ᵐ y ∂volume, ∀ i j, DifferentiableAt ℝ (fun w ↦ A_bar w i j) y) ∧
      0 ≤ B_A ∧
      AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          WithLp.toLp 2 fun j : Fin (m + 1) ↦
            ∑ i : Fin (m + 1),
              fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)) volume ∧
      (∀ y : EuclideanSpace ℝ (Fin (m + 1)),
        ‖WithLp.toLp 2 (fun j : Fin (m + 1) ↦
          ∑ i : Fin (m + 1),
            fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1))‖ ≤ B_A) := by
  let R_cut : ℝ := (r + χ.radius) / 2
  have hr_lt_cut : r < R_cut := by dsimp only [R_cut]; linarith
  have hcut_lt : R_cut < χ.radius := by dsimp only [R_cut]; linarith
  have hθnn0 : (0 : ℝ≥0) < θ.toNNReal := Real.toNNReal_pos.mpr hθ0
  have hθnn1 : θ.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hθ1.le
  obtain ⟨ζ, hζ_cd, hζ_bd, hζ_one, hζ_zero, hζ_tsupp, hζ_cpt, _, _⟩ :=
    exists_radialSmoothCutoff (m := m) (a := r) (b := R_cut) hr0 hr_lt_cut
  have hsub_r : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R_cut ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius :=
    closedBall_subset_closedBall hcut_lt.le
  have hsub_open : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R_cut ⊆
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius :=
    closedBall_subset_ball hcut_lt
  let A_bar : EuclideanSpace ℝ (Fin (m + 1)) →
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun y ↦
    ζ y • χ.reflectedPrincipal y + (1 - ζ y) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  have hA_agree : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      A_bar y = χ.reflectedPrincipal y := fun y hy ↦ by
    simp [A_bar, hζ_one y hy]
  -- Global uniform ellipticity on `univ`.
  obtain ⟨lam_A, Lam_A, hEllA⟩ := χ.uniformlyEllipticOn_reflectedPrincipal
  obtain ⟨hlamA, hlamLamA, hptA⟩ := uniformlyEllipticOn_iff.mp hEllA
  let lam_bar : ℝ := min lam_A 1
  let Lam_bar : ℝ := max Lam_A 1
  have hEll_bar : UniformlyEllipticOn univ A_bar lam_bar Lam_bar := by
    refine uniformlyEllipticOn_iff.mpr ⟨lt_min hlamA zero_lt_one,
      le_trans (min_le_left _ _) (hlamLamA.trans (le_max_left _ _)), fun y _ ↦ ?_⟩
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R_cut
    · have hyr := hsub_r hy
      have hζ0 : 0 ≤ ζ y := (hζ_bd y).1
      have hζ1 : 0 ≤ 1 - ζ y := sub_nonneg.mpr (hζ_bd y).2
      let I1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1
      refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
      · have hq : (A_bar y).toQuadraticForm' ξ.ofLp =
            ζ y * ((χ.reflectedPrincipal y).toQuadraticForm' ξ.ofLp) +
              (1 - ζ y) * (I1.toQuadraticForm' ξ.ofLp) := by
          simp only [A_bar, I1, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
            Matrix.toLinearMap₂'_apply', Matrix.add_mulVec, Matrix.smul_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul]
        have h1 := (hptA hyr).1 ξ
        have h2 : I1.toQuadraticForm' ξ.ofLp = ‖ξ‖ ^ 2 := by
          simp only [I1, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
            Matrix.toLinearMap₂'_apply', Matrix.one_mulVec]
          have h := real_inner_self_eq_norm_sq ξ
          rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
        rw [hq, h2]
        have hq1 : ζ y * (lam_bar * ‖ξ‖ ^ 2) ≤
            ζ y * (χ.reflectedPrincipal y).toQuadraticForm' ξ.ofLp :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h1) hζ0
        have hq2 : (1 - ζ y) * (lam_bar * ‖ξ‖ ^ 2) ≤ (1 - ζ y) * ‖ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _)) hζ1
        linarith
      · have hb : η.ofLp ⬝ᵥ A_bar y *ᵥ ξ.ofLp =
            ζ y * (η.ofLp ⬝ᵥ χ.reflectedPrincipal y *ᵥ ξ.ofLp) +
              (1 - ζ y) * (η.ofLp ⬝ᵥ I1 *ᵥ ξ.ofLp) := by
          simp only [A_bar, I1, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul]
        have h1 := (hptA hyr).2 η ξ
        have h2 : |η.ofLp ⬝ᵥ I1 *ᵥ ξ.ofLp| ≤ ‖η‖ * ‖ξ‖ := by
          simp only [I1, Matrix.one_mulVec]
          rw [dotProduct_comm, ← star_trivial η.ofLp,
            ← EuclideanSpace.inner_eq_star_dotProduct]
          exact abs_real_inner_le_norm η ξ
        rw [hb]
        have hnn : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hL1 : Lam_A * ‖η‖ * ‖ξ‖ ≤ Lam_bar * ‖η‖ * ‖ξ‖ := by
          have h := mul_le_mul_of_nonneg_right (le_max_left Lam_A 1) hnn
          linarith
        have hL2 : 1 * ‖η‖ * ‖ξ‖ ≤ Lam_bar * ‖η‖ * ‖ξ‖ := by
          have h := mul_le_mul_of_nonneg_right (le_max_right Lam_A 1) hnn
          linarith
        have hb1 : ζ y * |η.ofLp ⬝ᵥ χ.reflectedPrincipal y *ᵥ ξ.ofLp| ≤
            ζ y * (Lam_bar * ‖η‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (h1.trans hL1) hζ0
        have hb2 : (1 - ζ y) * |η.ofLp ⬝ᵥ I1 *ᵥ ξ.ofLp| ≤
            (1 - ζ y) * (Lam_bar * ‖η‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hζ1
        calc |ζ y * (η.ofLp ⬝ᵥ χ.reflectedPrincipal y *ᵥ ξ.ofLp) +
              (1 - ζ y) * (η.ofLp ⬝ᵥ I1 *ᵥ ξ.ofLp)|
            ≤ |ζ y * (η.ofLp ⬝ᵥ χ.reflectedPrincipal y *ᵥ ξ.ofLp)| +
              |(1 - ζ y) * (η.ofLp ⬝ᵥ I1 *ᵥ ξ.ofLp)| := abs_add_le _ _
          _ = ζ y * |η.ofLp ⬝ᵥ χ.reflectedPrincipal y *ᵥ ξ.ofLp| +
              (1 - ζ y) * |η.ofLp ⬝ᵥ I1 *ᵥ ξ.ofLp| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hζ0, abs_of_nonneg hζ1]
          _ ≤ Lam_bar * ‖η‖ * ‖ξ‖ := by linarith
    · rw [mem_closedBall_zero_iff, not_le] at hy
      have hζ0 : ζ y = 0 := hζ_zero y hy.le
      have hA1 : A_bar y = 1 := by simp [A_bar, hζ0]
      rw [hA1]
      refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
      · simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
          Matrix.toLinearMap₂'_apply', Matrix.one_mulVec]
        have h := real_inner_self_eq_norm_sq ξ
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
        rw [h]
        exact mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _)
      · simp only [Matrix.one_mulVec]
        rw [dotProduct_comm, ← star_trivial η.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
        exact (abs_real_inner_le_norm η ξ).trans (by
          have hnn : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have h1 : 1 ≤ Lam_bar := le_max_right _ _
          nlinarith)
  -- Entrywise global Lipschitz continuity and `HolderSpace` packaging.
  obtain ⟨Lζ, hLζ⟩ :=
    (hζ_cd.of_le (by simp)).lipschitzWith_of_hasCompactSupport hζ_cpt one_ne_zero
  have hent_lip : ∀ i j : Fin (m + 1),
      ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ A_bar y i j) ∧
        ∃ aij : HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
          ∀ y, aij y = A_bar y i j := by
    intro i j
    let δ : ℝ := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j
    let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ χ.reflectedPrincipal y i j - δ
    obtain ⟨LA, hLA⟩ := χ.lipschitzOnWith_reflectedPrincipal_entry hθ0.le hθ1.le i j
    have hf_lip : LipschitzOnWith LA f (closedBall 0 χ.radius) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      simpa only [f, Real.dist_eq, sub_sub_sub_cancel_right] using hLA.dist_le_mul x hx y hy
    obtain ⟨Mf0, hMf0⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
      ).exists_bound_of_continuousOn hf_lip.continuousOn
    let Mf : ℝ := max 0 Mf0
    have hMf_nn : 0 ≤ Mf := le_max_left _ _
    have hMf_bd :
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius, |f y| ≤ Mf :=
      fun y hy ↦ (Real.norm_eq_abs _ ▸ hMf0 y hy).trans (le_max_right _ _)
    have hA_eq : (fun y ↦ A_bar y i j) = fun y ↦ ζ y * f y + δ := by
      funext y; simp only [A_bar, f, δ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    let L : ℝ≥0 := Lζ * Mf.toNNReal + LA
    have hLip : LipschitzWith L (fun y ↦ A_bar y i j) := by
      rw [hA_eq]
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub]
      have hζ_out :
          ∀ w ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius, ζ w = 0 :=
        fun w hw ↦ hζ_zero w (by
          rw [mem_closedBall_zero_iff, not_le] at hw
          linarith)
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
      · by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
        · have hsplit :
              ζ x * f x - ζ y * f y = (ζ x - ζ y) * f x + ζ y * (f x - f y) := by ring
          rw [hsplit]
          have h1 : |(ζ x - ζ y) * f x| ≤ (Lζ : ℝ) * Mf * ‖x - y‖ := by
            rw [abs_mul]
            have hzd : |ζ x - ζ y| ≤ (Lζ : ℝ) * ‖x - y‖ := by
              simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hLζ.dist_le_mul x y
            calc |ζ x - ζ y| * |f x| ≤ ((Lζ : ℝ) * ‖x - y‖) * Mf :=
                  mul_le_mul hzd (hMf_bd x hx) (abs_nonneg _) (by positivity)
              _ = (Lζ : ℝ) * Mf * ‖x - y‖ := by ring
          have h2 : |ζ y * (f x - f y)| ≤ (LA : ℝ) * ‖x - y‖ := by
            rw [abs_mul, abs_of_nonneg (hζ_bd y).1]
            have hfd : |f x - f y| ≤ (LA : ℝ) * ‖x - y‖ := by
              simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
                hf_lip.dist_le_mul x hx y hy
            calc ζ y * |f x - f y| ≤ 1 * ((LA : ℝ) * ‖x - y‖) :=
                  mul_le_mul (hζ_bd y).2 hfd (abs_nonneg _) zero_le_one
              _ = (LA : ℝ) * ‖x - y‖ := one_mul _
          calc |(ζ x - ζ y) * f x + ζ y * (f x - f y)|
              ≤ |(ζ x - ζ y) * f x| + |ζ y * (f x - f y)| := abs_add_le _ _
            _ ≤ (Lζ : ℝ) * Mf * ‖x - y‖ + (LA : ℝ) * ‖x - y‖ := add_le_add h1 h2
            _ = (L : ℝ) * ‖x - y‖ := by
                simp only [L, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMf_nn]; ring
        · rw [hζ_out y hy, zero_mul, sub_zero, abs_mul]
          have hzd : |ζ x| ≤ (Lζ : ℝ) * ‖x - y‖ := by
            have h := hLζ.dist_le_mul x y
            simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, hζ_out y hy,
              sub_zero] using h
          have h1 : |ζ x| * |f x| ≤ (Lζ : ℝ) * Mf * ‖x - y‖ := by
            calc |ζ x| * |f x| ≤ ((Lζ : ℝ) * ‖x - y‖) * Mf :=
                  mul_le_mul hzd (hMf_bd x hx) (abs_nonneg _) (by positivity)
              _ = (Lζ : ℝ) * Mf * ‖x - y‖ := by ring
          refine h1.trans ?_
          simp only [L, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMf_nn]
          have htr : 0 ≤ (LA : ℝ) * ‖x - y‖ := mul_nonneg LA.coe_nonneg (norm_nonneg _)
          linarith
      · by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
        · rw [hζ_out x hx, zero_mul, zero_sub, abs_neg, abs_mul]
          have hzd : |ζ y| ≤ (Lζ : ℝ) * ‖x - y‖ := by
            have h := hLζ.dist_le_mul y x
            simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, hζ_out x hx, sub_zero,
              norm_sub_rev] using h
          have h1 : |ζ y| * |f y| ≤ (Lζ : ℝ) * Mf * ‖x - y‖ := by
            calc |ζ y| * |f y| ≤ ((Lζ : ℝ) * ‖x - y‖) * Mf :=
                  mul_le_mul hzd (hMf_bd y hy) (abs_nonneg _) (by positivity)
              _ = (Lζ : ℝ) * Mf * ‖x - y‖ := by ring
          refine h1.trans ?_
          simp only [L, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMf_nn]
          have htr : 0 ≤ (LA : ℝ) * ‖x - y‖ := mul_nonneg LA.coe_nonneg (norm_nonneg _)
          linarith
        · rw [hζ_out x hx, hζ_out y hy, zero_mul, zero_mul, sub_self, abs_zero]
          positivity
    have hsup : ∀ y, ‖A_bar y i j‖ ≤ Mf + |δ| := fun y ↦ by
      rw [show A_bar y i j = ζ y * f y + δ from congrFun hA_eq y, Real.norm_eq_abs]
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
      · calc |ζ y * f y + δ| ≤ |ζ y * f y| + |δ| := abs_add_le _ _
          _ = ζ y * |f y| + |δ| := by rw [abs_mul, abs_of_nonneg (hζ_bd y).1]
          _ ≤ 1 * Mf + |δ| := add_le_add
              (mul_le_mul (hζ_bd y).2 (hMf_bd y hy) (abs_nonneg _) zero_le_one) le_rfl
          _ = Mf + |δ| := by ring
      · have hζ0 : ζ y = 0 := hζ_zero y (by
          rw [mem_closedBall_zero_iff, not_le] at hy
          linarith)
        rw [hζ0, zero_mul, zero_add]
        linarith
    have hhold : HolderWith (max L (2 * (Mf + |δ|).toNNReal)) θ.toNNReal
        (fun y ↦ A_bar y i j) :=
      holderWith_of_lipschitzWith_of_bound hθnn1 (add_nonneg hMf_nn (abs_nonneg _)) hLip hsup
    let aij : HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ :=
      HolderSpace.ofBoundedContinuousFunction
        (BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ A_bar y i j)
          (hhold.continuous hθnn0) (Mf + |δ|) hsup)
        hhold.memHolder
    exact ⟨L, hLip, aij, fun y ↦ HolderSpace.ofBoundedContinuousFunction_apply _ _ y⟩
  choose L_ent hLip_ent a_hs ha_hs using hent_lip
  -- Differentiability off `{y_m = 0}` and hence a.e.
  obtain ⟨_, _, _, _, _, _, _, hdiff_ref, _, _, _, _⟩ :=
    ConormalChart.reflectedPrincipal_deriv_data χ hθ0 hθ1
  have hdiff_off : ∀ y, verticalCoord y ≠ 0 → ∀ i j,
      DifferentiableAt ℝ (fun w ↦ A_bar w i j) y := by
    intro y hy0 i j
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
    · have hd1 : DifferentiableAt ℝ ζ y := hζ_cd.differentiable (by simp) y
      have hd2 : DifferentiableAt ℝ (fun w ↦ χ.reflectedPrincipal w i j) y :=
        (hdiff_ref i j y hy hy0).1
      have hfun : (fun w ↦ A_bar w i j) =
          fun w ↦ ζ w * χ.reflectedPrincipal w i j +
            (1 - ζ w) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j := by
        funext w; simp [A_bar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hfun]
      exact (hd1.mul hd2).add (((differentiableAt_const 1).sub hd1).mul (differentiableAt_const _))
    · have hnot : y ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R_cut :=
        fun hm ↦ hy (hsub_open hm)
      have hev : (fun w ↦ A_bar w i j) =ᶠ[𝓝 y]
          fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
        simp [A_bar, hζ_zero w hw.le]
      exact (differentiableAt_const _).congr_of_eventuallyEq hev
  have hdiff_ae : ∀ᵐ y ∂volume, ∀ i j, DifferentiableAt ℝ (fun w ↦ A_bar w i j) y := by
    have hzero_ae :
        ∀ᵐ (y : EuclideanSpace ℝ (Fin (m + 1))) ∂volume, verticalCoord y ≠ 0 := by
      rw [ae_iff]
      have hset : {y : EuclideanSpace ℝ (Fin (m + 1)) | ¬ verticalCoord y ≠ 0} =
          {y | verticalCoord y = 0} := by ext y; simp
      rw [hset]
      exact volume_verticalCoord_eq_zero m
    filter_upwards [hzero_ae] with y hy
    exact hdiff_off y hy
  -- Continuity of `fderiv ℝ (fun w ↦ A_bar w i j)` on the open full-measure set `{y_m ≠ 0}`,
  -- giving `AEStronglyMeasurable` for the drift `b_A`, plus global bound `B_A`.
  obtain ⟨R, hR, hcd⟩ := χ.contDiffOn_and_holder_fderiv_pullbackPrincipal hθ0.le hθ1.le
  have hcont_fd_off : ∀ i j, ContinuousOn
      (fun y ↦ fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1))
      {y : EuclideanSpace ℝ (Fin (m + 1)) | verticalCoord y ≠ 0} := by
    intro i j y hy0
    let ei := EuclideanSpace.single i (1 : ℝ)
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) χ.radius
    · have hcd_loc : ContDiffAt ℝ 1 (fun w ↦ A_bar w i j) y := by
        have hfun : (fun w ↦ A_bar w i j) =
            fun w ↦ ζ w * χ.reflectedPrincipal w i j +
              (1 - ζ w) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j := by
          funext w; simp [A_bar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hfun]
        have hcd_ref : ContDiffAt ℝ 1 (fun w ↦ χ.reflectedPrincipal w i j) y := by
          rcases lt_or_gt_of_ne hy0 with hneg | hpos
          · have hopen_neg :
                IsOpen {w : EuclideanSpace ℝ (Fin (m + 1)) | verticalCoord w < 0} :=
              isOpen_lt (continuous_verticalCoord (m + 1)) continuous_const
            have hev : (fun w ↦ χ.reflectedPrincipal w i j) =ᶠ[𝓝 y]
                fun w ↦ ((if i = Fin.last m then (-1 : ℝ) else 1) *
                  (if j = Fin.last m then (-1 : ℝ) else 1)) *
                  pullbackPrincipal χ.map (fun _ ↦ 1) (scrVertRefl m w) i j := by
              filter_upwards [hopen_neg.mem_nhds hneg] with w hw
              rw [χ.reflectedPrincipal_of_neg hw, reflectMat_mul_mul_apply]
            have hρy : scrVertRefl m y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
              (closedBall_subset_ball hR)
                (mem_closedBall_vertReflect.mpr (ball_subset_closedBall hy))
            exact (contDiffAt_const.mul
              (((hcd i j).1.contDiffAt (isOpen_ball.mem_nhds hρy)).comp y
                (scrVertRefl m).toContinuousLinearMap.contDiff.contDiffAt)
              ).congr_of_eventuallyEq hev
          · have hopen_pos :
                IsOpen {w : EuclideanSpace ℝ (Fin (m + 1)) | 0 < verticalCoord w} :=
              isOpen_lt continuous_const (continuous_verticalCoord (m + 1))
            have hev : (fun w ↦ χ.reflectedPrincipal w i j) =ᶠ[𝓝 y]
                fun w ↦ pullbackPrincipal χ.map (fun _ ↦ 1) w i j := by
              filter_upwards [hopen_pos.mem_nhds hpos] with w hw
              rw [χ.reflectedPrincipal_of_nonneg hw.le]
            have hyR : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
              (closedBall_subset_ball hR) (ball_subset_closedBall hy)
            exact ((hcd i j).1.contDiffAt (isOpen_ball.mem_nhds hyR)).congr_of_eventuallyEq hev
        have hζ1 : ContDiffAt ℝ 1 ζ y := (hζ_cd.of_le (by simp)).contDiffAt
        exact (hζ1.mul hcd_ref).add ((contDiffAt_const.sub hζ1).mul contDiffAt_const)
      exact (ContinuousLinearMap.apply ℝ ℝ ei).continuous.continuousAt.comp
        (hcd_loc.continuousAt_fderiv one_ne_zero)
    · have hnot : y ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R_cut :=
        fun hm ↦ hy (hsub_open hm)
      have hev : (fun w ↦ fderiv ℝ (fun z ↦ A_bar z i j) w ei) =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
        have hev2 : (fun z ↦ A_bar z i j) =ᶠ[𝓝 w]
            fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hu
          simp [A_bar, hζ_zero u hu.le]
        simp [hev2.fderiv_eq]
      exact continuousAt_const.congr hev.symm
  let b_A : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun y ↦
    WithLp.toLp 2 fun j : Fin (m + 1) ↦
      ∑ i : Fin (m + 1), fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)
  have hbA_aesm : AEStronglyMeasurable b_A volume := by
    let U : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | verticalCoord y ≠ 0}
    have hU_open : IsOpen U := isOpen_ne_fun (continuous_verticalCoord (m + 1)) continuous_const
    have hU_cont : ContinuousOn b_A U := by
      have hcoord : ∀ j : Fin (m + 1), ContinuousOn
          (fun y ↦ ∑ i : Fin (m + 1),
            fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)) U := fun j ↦ by
        have hsum : ∀ s : Finset (Fin (m + 1)),
            ContinuousOn (fun y ↦ ∑ i ∈ s,
              fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)) U := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert a t ha ih =>
            have hfun : (fun y ↦ ∑ i ∈ insert a t,
                fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)) =
                fun y ↦ fderiv ℝ (fun w ↦ A_bar w a j) y (EuclideanSpace.single a 1) +
                  ∑ i ∈ t,
                    fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1) := by
              funext y; exact Finset.sum_insert ha
            rw [hfun]
            exact (hcont_fd_off a j).add ih
        exact hsum Finset.univ
      exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (m + 1) ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr hcoord)
    have hU_ae : (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) =ᵐ[volume] univ := by
      rw [ae_eq_univ]
      have hcompl : Uᶜ = {y : EuclideanSpace ℝ (Fin (m + 1)) | verticalCoord y = 0} := by
        ext y; simp [U]
      rw [hcompl]
      exact volume_verticalCoord_eq_zero m
    have hsm_U : AEStronglyMeasurable b_A (volume.restrict U) :=
      hU_cont.aestronglyMeasurable hU_open.measurableSet
    rwa [Measure.restrict_congr_set hU_ae, Measure.restrict_univ] at hsm_U
  let B_A : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (L_ent i j : ℝ)
  have hBA_nn : 0 ≤ B_A :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (L_ent i j).coe_nonneg
  have hbA_bd : ∀ y, ‖b_A y‖ ≤ B_A := by
    intro y
    have hpt : ∀ i j : Fin (m + 1),
        |fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)| ≤
          (L_ent i j : ℝ) := by
      intro i j
      have hnorm_fd : ‖fderiv ℝ (fun w ↦ A_bar w i j) y‖ ≤ (L_ent i j : ℝ) :=
        norm_fderiv_le_of_lipschitz ℝ (hLip_ent i j)
      have h1 := (fderiv ℝ (fun w ↦ A_bar w i j) y).le_opNorm (EuclideanSpace.single i 1)
      have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [hei, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans hnorm_fd
    have hdecomp : b_A y =
        ∑ j : Fin (m + 1), (b_A y j) • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hnorm_sum : ‖b_A y‖ ≤ ∑ j : Fin (m + 1), |b_A y j| := by
      calc ‖b_A y‖
          = ‖∑ j : Fin (m + 1), (b_A y j) • EuclideanSpace.single j (1 : ℝ)‖ :=
            congrArg norm hdecomp
        _ ≤ ∑ j : Fin (m + 1), ‖(b_A y j) • EuclideanSpace.single j (1 : ℝ)‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin (m + 1), |b_A y j| := by simp [norm_smul]
    calc ‖b_A y‖ ≤ ∑ j : Fin (m + 1), |b_A y j| := hnorm_sum
      _ = ∑ j : Fin (m + 1), |∑ i : Fin (m + 1),
            fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [b_A]
      _ ≤ ∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
            |fderiv ℝ (fun w ↦ A_bar w i j) y (EuclideanSpace.single i 1)| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), (L_ent i j : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hpt i j
      _ = B_A := Finset.sum_comm
  exact ⟨A_bar, a_hs, lam_bar, Lam_bar, B_A, ha_hs, hEll_bar, hA_agree,
    fun i j ↦ ⟨L_ent i j, hLip_ent i j⟩, hdiff_off, hdiff_ae, hBA_nn, hbA_aesm, hbA_bd⟩

end GlobalExtension

end PaperLib.PDE
