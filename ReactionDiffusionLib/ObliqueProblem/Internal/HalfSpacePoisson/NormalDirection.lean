/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# Derivatives of a harmonic function from its tangential derivatives

Let `v` be a unit vector of a finite-dimensional real inner product space `F` of dimension `d`.
A symmetric multilinear form is controlled by its values with one argument orthogonal to `v`
together with its value at `(v, …, v)`
(`ReactionDiffusionLib.ObliqueProblem.ContinuousMultilinearMap.norm_le_of_tangential`). For a
harmonic function `u` the remaining value is itself tangential: `D_{vv} u = -Δ' u`, the trace of
`D² u` over the orthogonal complement of `v`, and likewise `D_{vvv} u = -Δ' D_v u`. Hence, if
every second (third) derivative of `u` at `x` with one argument orthogonal to `v` is bounded by
`B`, then `‖D² u(x)‖ ≤ 4 d B` (`‖D³ u(x)‖ ≤ 8 d B`)
(`ReactionDiffusionLib.ObliqueProblem.norm_iteratedFDeriv_two_le_of_tangential`,
`ReactionDiffusionLib.ObliqueProblem.norm_iteratedFDeriv_three_le_of_tangential`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open InnerProductSpace Module Set Filter Finset

open scoped RealInnerProductSpace Topology ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The tangential part `x - ⟪v, x⟫ v` of a vector is no longer than the vector. -/
theorem norm_sub_inner_smul_le {v : F} (hv : ‖v‖ = 1) (x : F) :
    ‖x - ⟪v, x⟫ • v‖ ≤ ‖x‖ := by
  have h : ‖x - ⟪v, x⟫ • v‖ ^ 2 = ‖x‖ ^ 2 - ⟪v, x⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs,
      real_inner_comm]
    ring
  have h2 : ‖x - ⟪v, x⟫ • v‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ⟪v, x⟫]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The normal part `⟪v, x⟫ v` of a vector is no longer than the vector. -/
theorem norm_inner_smul_le {v : F} (hv : ‖v‖ = 1) (x : F) : ‖⟪v, x⟫ • v‖ ≤ ‖x‖ := by
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
  simpa [hv] using abs_real_inner_le_norm v x

/-- **A symmetric form is controlled by its tangential values.** Let `T` be a symmetric continuous
`(k + 1)`-linear form on `F` and `v` a unit vector. If `|T m| ≤ B ∏ ‖mᵢ‖` whenever the last argument
is orthogonal to `v`, and `|T (v, …, v)| ≤ B`, then `‖T‖ ≤ 2 ^ (k + 1) B`. -/
theorem ContinuousMultilinearMap.norm_le_of_tangential {k : ℕ} {v : F} (hv : ‖v‖ = 1)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ F) ℝ)
    (hsymm : ∀ (m : Fin (k + 1) → F) (σ : Equiv.Perm (Fin (k + 1))), T (m ∘ σ) = T m) {B : ℝ}
    (hB : ∀ m : Fin (k + 1) → F, ⟪v, m (Fin.last k)⟫ = 0 → |T m| ≤ B * ∏ i, ‖m i‖)
    (hvv : |T fun _ ↦ v| ≤ B) : ‖T‖ ≤ 2 ^ (k + 1) * B := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hvv
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  set a : Fin (k + 1) → F := fun i ↦ m i - ⟪v, m i⟫ • v
  set b : Fin (k + 1) → F := fun i ↦ ⟪v, m i⟫ • v
  have hab : m = a + b := funext fun i ↦ by simp [a, b]
  -- Each of the `2 ^ (k + 1)` terms of the multilinear expansion is at most `B ∏ ‖mᵢ‖`.
  have hterm : ∀ s : Finset (Fin (k + 1)), |T (s.piecewise a b)| ≤ B * ∏ i, ‖m i‖ := by
    intro s
    have hprod : ∏ i, ‖s.piecewise a b i‖ ≤ ∏ i, ‖m i‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      by_cases hi : i ∈ s
      · rw [Finset.piecewise_eq_of_mem _ _ _ hi]; exact norm_sub_inner_smul_le hv _
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]; exact norm_inner_smul_le hv _
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [Finset.piecewise_empty]
      have hb : b = fun i ↦ ⟪v, m i⟫ • (fun _ : Fin (k + 1) ↦ v) i := rfl
      rw [hb, T.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
      have hc : ∏ i, |⟪v, m i⟫| ≤ ∏ i, ‖m i‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          simpa [hv] using abs_real_inner_le_norm v (m i)
      calc (∏ i, |⟪v, m i⟫|) * |T fun _ ↦ v| ≤ (∏ i, ‖m i‖) * B :=
            mul_le_mul hc hvv (abs_nonneg _) (by positivity)
        _ = B * ∏ i, ‖m i‖ := mul_comm _ _
    · set m' := s.piecewise a b
      have hmi : (m' ∘ Equiv.swap i (Fin.last k)) (Fin.last k) = a i := by
        rw [Function.comp_apply, Equiv.swap_apply_right]
        exact Finset.piecewise_eq_of_mem _ _ _ hi
      have hlast : ⟪v, (m' ∘ Equiv.swap i (Fin.last k)) (Fin.last k)⟫ = 0 := by
        rw [hmi]
        simp only [a, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
        ring
      have h := hB _ hlast
      simp only [Function.comp_apply] at h
      rw [hsymm, Equiv.prod_comp (Equiv.swap i (Fin.last k)) fun j ↦ ‖m' j‖] at h
      exact h.trans (mul_le_mul_of_nonneg_left hprod hB0)
  rw [hab, T.map_add_univ, Real.norm_eq_abs]
  calc |∑ s : Finset (Fin (k + 1)), T (s.piecewise a b)|
      ≤ ∑ s : Finset (Fin (k + 1)), |T (s.piecewise a b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Finset (Fin (k + 1)), B * ∏ i, ‖m i‖ := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = 2 ^ (k + 1) * B * ∏ i, ‖m i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    _ = 2 ^ (k + 1) * B * ∏ i, ‖(a + b) i‖ := by rw [← hab]

variable [FiniteDimensional ℝ F]

/-- **The normal second derivative of a harmonic function.** If `u` is harmonic at `x`, `v` is a
unit vector and `|D² u(x)(e, e)| ≤ B` for every unit vector `e` orthogonal to `v`, then
`|D² u(x)(v, v)| ≤ d B`, where `d` is the dimension: `D_{vv} u = -Δ' u`. -/
theorem abs_iteratedFDeriv_two_normal_le {u : F → ℝ} {x v : F} (hu : HarmonicAt u x)
    (hv : ‖v‖ = 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ e : F, ⟪v, e⟫ = 0 → ‖e‖ = 1 → |iteratedFDeriv ℝ 2 u x ![e, e]| ≤ B) :
    |iteratedFDeriv ℝ 2 u x ![v, v]| ≤ finrank ℝ F * B := by
  classical
  have hon : Orthonormal ℝ ((↑) : ({v} : Set F) → F) := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [hv]
  obtain ⟨s, b, hvs, hb⟩ := hon.exists_orthonormalBasis_extension
  have hvs' : v ∈ s := hvs (Set.mem_singleton v)
  set i₀ : s := ⟨v, hvs'⟩
  have hΔ : ∑ i, iteratedFDeriv ℝ 2 u x ![b i, b i] = 0 := by
    have h := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x
    rw [← h]
    exact hu.2.self_of_nhds
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hΔ
  have hbi : b i₀ = v := by rw [hb]
  rw [hbi, add_eq_zero_iff_eq_neg] at hΔ
  rw [hΔ, abs_neg]
  have hcard : (Finset.univ.erase i₀).card ≤ finrank ℝ F := by
    rw [finrank_eq_card_basis b.toBasis]
    exact (Finset.card_erase_le).trans (by simp)
  calc |∑ i ∈ Finset.univ.erase i₀, iteratedFDeriv ℝ 2 u x ![b i, b i]|
      ≤ ∑ i ∈ Finset.univ.erase i₀, |iteratedFDeriv ℝ 2 u x ![b i, b i]| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.univ.erase i₀, B := by
        refine Finset.sum_le_sum fun i hi ↦ hB _ ?_ (b.orthonormal.1 i)
        have hne : i₀ ≠ i := (Finset.ne_of_mem_erase hi).symm
        rw [← hbi]
        exact b.orthonormal.2 hne
    _ = (Finset.univ.erase i₀).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ finrank ℝ F * B := by gcongr

/-- **Second derivatives of a harmonic function from tangential ones.** If `u` is harmonic at `x`,
`v` is a unit vector and `|D² u(x)(m₀, m₁)| ≤ B ‖m₀‖ ‖m₁‖` whenever `m₁ ⟂ v`, then
`‖D² u(x)‖ ≤ 4 d B`, where `d` is the dimension. -/
theorem norm_iteratedFDeriv_two_le_of_tangential {u : F → ℝ} {x v : F} (hu : HarmonicAt u x)
    (hv : ‖v‖ = 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : Fin 2 → F, ⟪v, m 1⟫ = 0 → |iteratedFDeriv ℝ 2 u x m| ≤ B * ∏ i, ‖m i‖) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤ 4 * finrank ℝ F * B := by
  have hd : 1 ≤ (finrank ℝ F : ℝ) := by
    have : 0 < finrank ℝ F := Module.finrank_pos_iff_exists_ne_zero.2
      ⟨v, fun h ↦ by simp [h] at hv⟩
    exact_mod_cast this
  have hcd : ContDiffAt ℝ ω u x := hu.analyticAt.contDiffAt
  have h := ContinuousMultilinearMap.norm_le_of_tangential (k := 1) hv
    (iteratedFDeriv ℝ 2 u x) (fun m σ ↦ hcd.iteratedFDeriv_comp_perm m σ)
    (B := finrank ℝ F * B)
    (fun m hm ↦ (hB m hm).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hB0 hd) (by positivity)))
    (by
      have h2 := abs_iteratedFDeriv_two_normal_le hu hv hB0 fun e he he1 ↦ by
        simpa [he1, Fin.prod_univ_two] using hB ![e, e] he
      convert h2 using 3
      ext i
      fin_cases i <;> rfl)
  calc ‖iteratedFDeriv ℝ 2 u x‖ ≤ 2 ^ (1 + 1) * (finrank ℝ F * B) := h
    _ = 4 * finrank ℝ F * B := by ring

/-- **Third derivatives of a harmonic function from tangential ones.** If `u` is harmonic at `x`,
`v` is a unit vector and `|D³ u(x)(m₀, m₁, m₂)| ≤ B ‖m₀‖ ‖m₁‖ ‖m₂‖` whenever `m₂ ⟂ v`, then
`‖D³ u(x)‖ ≤ 8 d B`, where `d` is the dimension. -/
theorem norm_iteratedFDeriv_three_le_of_tangential {u : F → ℝ} {x v : F} (hu : HarmonicAt u x)
    (hv : ‖v‖ = 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : Fin 3 → F, ⟪v, m 2⟫ = 0 → |iteratedFDeriv ℝ 3 u x m| ≤ B * ∏ i, ‖m i‖) :
    ‖iteratedFDeriv ℝ 3 u x‖ ≤ 8 * finrank ℝ F * B := by
  have hd : 1 ≤ (finrank ℝ F : ℝ) := by
    have : 0 < finrank ℝ F := Module.finrank_pos_iff_exists_ne_zero.2
      ⟨v, fun h ↦ by simp [h] at hv⟩
    exact_mod_cast this
  have hcd : ContDiffAt ℝ ω u x := hu.analyticAt.contDiffAt
  have hsymm : ∀ (m : Fin 3 → F) (σ : Equiv.Perm (Fin 3)),
      iteratedFDeriv ℝ 3 u x (m ∘ σ) = iteratedFDeriv ℝ 3 u x m :=
    fun m σ ↦ hcd.iteratedFDeriv_comp_perm m σ
  -- `D³ u(x)(m₀, m₁, v) = D² (D_v u)(x)(m₀, m₁)`, and `D_v u` is harmonic.
  have hsnoc : ∀ m : Fin 2 → F,
      iteratedFDeriv ℝ 2 (fun y ↦ fderiv ℝ u y v) x m =
        iteratedFDeriv ℝ 3 u x (Fin.snoc m v) := fun m ↦
    ContDiffAt.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc (hu.analyticAt.contDiffAt) v m
  have hnormal : |iteratedFDeriv ℝ 3 u x fun _ ↦ v| ≤ finrank ℝ F * B := by
    have h2 := abs_iteratedFDeriv_two_normal_le (hu.fderiv_apply v) hv hB0 fun e he he1 ↦ by
      rw [hsnoc, ← hsymm _ (Equiv.swap 0 2)]
      have h3 := hB ((Fin.snoc ![e, e] v : Fin 3 → F) ∘ Equiv.swap 0 2) (by
        simpa [Equiv.swap_apply_right] using he)
      refine h3.trans_eq ?_
      simp [Fin.prod_univ_three, Equiv.swap_apply_def, he1, hv]
    rw [hsnoc] at h2
    convert h2 using 3
    ext i
    fin_cases i <;> rfl
  have h := ContinuousMultilinearMap.norm_le_of_tangential (k := 2) hv
    (iteratedFDeriv ℝ 3 u x) hsymm (B := finrank ℝ F * B)
    (fun m hm ↦ (hB m hm).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hB0 hd) (by positivity))) hnormal
  calc ‖iteratedFDeriv ℝ 3 u x‖ ≤ 2 ^ (2 + 1) * (finrank ℝ F * B) := h
    _ = 8 * finrank ℝ F * B := by ring

end ReactionDiffusionLib.ObliqueProblem
