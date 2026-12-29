/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.WeightedMax
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# The Gaussian barrier of the boundary point lemma

For the boundary point lemma (Lam–Lou, Theorem 1.1.7; G. M. Lieberman, *Second Order Parabolic
Differential Equations*, 1996, Lemma 2.8) we use

`v(x, t) = e^{−α(|x − y|² + s − t)} − e^{−α ρ²}`

on the region `{R₁ ≤ |x − y| ≤ R₂, |x − y|² + s − t ≤ ρ²}`. This file computes `v_t + L v`
(`parabolicOp_hopfBarrier`) and shows `v_t + L v ≤ 0` there for `α` large
(`parabolicOp_hopfBarrier_nonpos`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

open Filter Set Topology ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The barrier `v(x, t) = e^{−α(s − t)} e^{−α|x − y|²} − e^{−α ρ²}`. -/
@[expose] noncomputable def hopfBarrier (y : E) (s α ρ : ℝ) (X : E × ℝ) : ℝ :=
  Real.exp (-α * (s - X.2)) * Real.exp (-α * ‖X.1 - y‖ ^ 2) + -Real.exp (-α * ρ ^ 2)

theorem hopfBarrier_eq (y : E) (s α ρ : ℝ) (X : E × ℝ) :
    hopfBarrier y s α ρ X =
      Real.exp (-α * (‖X.1 - y‖ ^ 2 + (s - X.2))) - Real.exp (-α * ρ ^ 2) := by
  rw [hopfBarrier, ← Real.exp_add]
  ring_nf

/-- `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` applied to the Gaussian `e^{−α|· − y|²}`. -/
theorem sum_hessian_gaussian (M : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (y x v : E) :
    ∑ i, ∑ j, M i j * fderiv ℝ (fderiv ℝ fun z : E => Real.exp (-α * ‖z - y‖ ^ 2)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun z : E => Real.exp (-α * ‖z - y‖ ^ 2)) x v =
    (4 * α ^ 2 * ∑ i, ∑ j, M i j * (x - y) i * (x - y) j - 2 * α * ∑ i, M i i -
      2 * α * ⟪x - y, v⟫) * Real.exp (-α * ‖x - y‖ ^ 2) := by
  set g := Real.exp (-α * ‖x - y‖ ^ 2)
  have hD2 (i j : Fin N) : fderiv ℝ (fderiv ℝ fun z : E => Real.exp (-α * ‖z - y‖ ^ 2)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      4 * α ^ 2 * g * ((x - y) i * (x - y) j) - 2 * α * g * (if i = j then 1 else 0) := by
    rw [TauCeti.fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp only [EuclideanSpace.inner_single_right, PiLp.single_apply, map_one, one_mul,
        conj_trivial, ↓reduceIte, PiLp.sub_apply]
      ring
    · simp only [EuclideanSpace.inner_single_right, PiLp.single_apply, one_mul,
        conj_trivial, hij, Ne.symm hij, ↓reduceIte, PiLp.sub_apply]
      ring
  have hD1 : fderiv ℝ (fun z : E => Real.exp (-α * ‖z - y‖ ^ 2)) x v =
      -2 * α * g * ⟪x - y, v⟫ := by
    rw [(TauCeti.hasFDerivAt_exp_neg_mul_norm_sub_sq α y x).fderiv,
      _root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have e (i : Fin N) : ∑ j, M i j * (4 * α ^ 2 * g * ((x - y) i * (x - y) j) -
      2 * α * g * (if i = j then 1 else 0)) =
      4 * α ^ 2 * g * ∑ j, M i j * (x - y) i * (x - y) j - 2 * α * g * M i i := by
    have h1 : ∀ j, M i j * (4 * α ^ 2 * g * ((x - y) i * (x - y) j) -
        2 * α * g * (if i = j then 1 else 0)) =
        4 * α ^ 2 * g * (M i j * (x - y) i * (x - y) j) -
          2 * α * g * (if i = j then M i j else 0) := by
      intro j; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  simp only [hD2, hD1]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

variable (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E) (c : E × ℝ → ℝ)

theorem isC21On_hopfBarrier (y : E) (s α ρ : ℝ) : IsC21On univ (hopfBarrier y s α ρ) := by
  have hG : IsC21On (univ ×ˢ (univ : Set ℝ)) (fun X : E × ℝ => Real.exp (-α * ‖X.1 - y‖ ^ 2)) :=
    isC21On_comp_fst isOpen_univ
      ((Real.contDiff_exp.comp
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contDiffOn)
  rw [univ_prod_univ] at hG
  have hg : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-α * (s - t))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have h1 := IsC21On.time_mul hG hg
  have hk : IsC21On univ (fun _ : E × ℝ => -Real.exp (-α * ρ ^ 2)) :=
    isC21On_comp_snd isOpen_univ contDiff_const
  exact IsC21On.add h1 hk

/-- **The operator applied to the Gaussian barrier**, with `E₀ = e^{−α(|x − y|² + s − t)}`:
`v_t + L v = E₀ (α − 4α² aⁱʲzᵢzⱼ + 2α tr a + 2α ⟪z, b⟫) − c v`, `z = x − y`. -/
theorem parabolicOp_hopfBarrier (y : E) (s α ρ : ℝ) (X : E × ℝ) :
    parabolicOp a b c (hopfBarrier y s α ρ) X =
      Real.exp (-α * (s - X.2)) * Real.exp (-α * ‖X.1 - y‖ ^ 2) *
          (α - 4 * α ^ 2 * ∑ i, ∑ j, a X i j * (X.1 - y) i * (X.1 - y) j +
            2 * α * ∑ i, a X i i + 2 * α * ⟪X.1 - y, b X⟫) -
        c X * hopfBarrier y s α ρ X := by
  have hG : IsC21On (univ ×ˢ (univ : Set ℝ)) (fun X : E × ℝ => Real.exp (-α * ‖X.1 - y‖ ^ 2)) :=
    isC21On_comp_fst isOpen_univ
      ((Real.contDiff_exp.comp
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contDiffOn)
  rw [univ_prod_univ] at hG
  have hg : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-α * (s - t))) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have h1 := IsC21On.time_mul hG hg
  have hX : X ∈ (univ : Set (E × ℝ)) := mem_univ X
  have hval : hopfBarrier y s α ρ =
      fun Y => (fun Y : E × ℝ => Real.exp (-α * (s - Y.2)) *
        Real.exp (-α * ‖Y.1 - y‖ ^ 2)) Y + -Real.exp (-α * ρ ^ 2) := rfl
  rw [hval, parabolicOp_add_const h1 hX]
  rw [parabolicOp_time_mul hG hX ((hg.differentiable one_ne_zero) X.2)]
  have hder : deriv (fun t : ℝ => Real.exp (-α * (s - t))) X.2 =
      α * Real.exp (-α * (s - X.2)) := by
    have := (((hasDerivAt_id X.2).const_sub s).const_mul (-α)).exp
    simp only [id] at this
    rw [this.deriv]; ring
  rw [hder, parabolicOp_apply']
  dsimp only
  rw [sum_hessian_gaussian, deriv_const]
  ring

/-- **The barrier inequality.** On `R₁ ≤ |x − y| ≤ R₂`, `|x − y|² + s − t ≤ ρ²`, with
ellipticity `λ`, `tr a ≤ Λ`, `|b| ≤ Λ₁`, `|c| ≤ Λ₂`, and `α ≥ 1`,
`α λ R₁² ≥ 1 + 2|Λ| + 2 R₂ Λ₁ + Λ₂`, we have `v_t + L v ≤ 0`. -/
theorem parabolicOp_hopfBarrier_nonpos {y : E} {s α ρ lam Λ Λ₁ Λ₂ R₁ R₂ : ℝ} {X : E × ℝ}
    (hα : 1 ≤ α) (hlam : 0 ≤ lam) (hR₁ : 0 ≤ R₁) (_hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (hbig : 1 + 2 * |Λ| + 2 * R₂ * Λ₁ + Λ₂ ≤ α * lam * R₁ ^ 2)
    (hX₁ : R₁ ≤ ‖X.1 - y‖) (hX₂ : ‖X.1 - y‖ ≤ R₂) (hρ : ‖X.1 - y‖ ^ 2 + (s - X.2) ≤ ρ ^ 2)
    (hell : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (htr : ∑ i, a X i i ≤ Λ) (hb : ‖b X‖ ≤ Λ₁) (hc : |c X| ≤ Λ₂) :
    parabolicOp a b c (hopfBarrier y s α ρ) X ≤ 0 := by
  rw [parabolicOp_hopfBarrier]
  set E₀ := Real.exp (-α * (s - X.2)) * Real.exp (-α * ‖X.1 - y‖ ^ 2) with hE₀
  have hE₀pos : 0 < E₀ := by positivity
  have hv0 : 0 ≤ hopfBarrier y s α ρ X := by
    rw [hopfBarrier_eq, sub_nonneg]
    apply Real.exp_le_exp.2
    have : 0 ≤ α := by linarith
    nlinarith
  have hvle : hopfBarrier y s α ρ X ≤ E₀ := by
    rw [hopfBarrier]; have := Real.exp_pos (-α * ρ ^ 2); linarith
  have hcv : -(c X * hopfBarrier y s α ρ X) ≤ Λ₂ * E₀ := by
    have h1 : -(c X) ≤ Λ₂ := by linarith [neg_abs_le (c X)]
    nlinarith
  have hQ : lam * R₁ ^ 2 ≤ ∑ i, ∑ j, a X i j * (X.1 - y) i * (X.1 - y) j :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁ hX₁ 2) hlam) (hell _)
  have hbx : ⟪X.1 - y, b X⟫ ≤ R₂ * Λ₁ :=
    (real_inner_le_norm _ _).trans (mul_le_mul hX₂ hb (norm_nonneg _) ((norm_nonneg _).trans hX₂))
  have hα0 : 0 ≤ α := by linarith
  have hbr : α - 4 * α ^ 2 * ∑ i, ∑ j, a X i j * (X.1 - y) i * (X.1 - y) j +
      2 * α * ∑ i, a X i i + 2 * α * ⟪X.1 - y, b X⟫ + Λ₂ ≤ 0 := by
    have h1 : 4 * α ^ 2 * (lam * R₁ ^ 2) ≤
        4 * α ^ 2 * ∑ i, ∑ j, a X i j * (X.1 - y) i * (X.1 - y) j :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    have h2 : α * (1 + 2 * |Λ| + 2 * R₂ * Λ₁ + Λ₂) ≤ α * (α * lam * R₁ ^ 2) :=
      mul_le_mul_of_nonneg_left hbig hα0
    have h3 : 2 * α * ∑ i, a X i i ≤ 2 * α * |Λ| :=
      mul_le_mul_of_nonneg_left (htr.trans (le_abs_self _)) (by positivity)
    have h4 : 2 * α * ⟪X.1 - y, b X⟫ ≤ 2 * α * (R₂ * Λ₁) :=
      mul_le_mul_of_nonneg_left hbx (by positivity)
    have h5 : Λ₂ ≤ α * Λ₂ := le_mul_of_one_le_left hΛ₂ hα
    have h6 : 0 ≤ α ^ 2 * (lam * R₁ ^ 2) := by positivity
    linear_combination h1 + h2 + h3 + h4 + h5 + 3 * h6
  have hfin := mul_nonpos_of_nonneg_of_nonpos hE₀pos.le hbr
  linear_combination hfin + hcv

end ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

end
