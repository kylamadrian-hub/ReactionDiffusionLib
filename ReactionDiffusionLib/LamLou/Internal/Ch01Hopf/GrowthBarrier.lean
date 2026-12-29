/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The power barrier of the growth lemma

For the growth lemma (Lam–Lou, Lemma 1.1.8, after G. M. Lieberman, *Second Order Parabolic
Differential Equations*, 1996, Lemma 2.6) we use, with `ψ₀(t) = m (t − T₀) + r₀` and
`ψ₁ = ψ₀(t) − |x − x₀|²`, the barrier

`ψ(x, t) = ψ₁² ψ₀^{−q}`,

smooth where `ψ₀ > 0`. This file computes `ψ_t + L ψ` (`parabolicOp_growthBarrier`) and shows
`ψ_t + L ψ ≤ 0` where `ψ₁ ≥ 0` once `q` is large in terms of the ellipticity and the bounds of the
coefficients (`parabolicOp_growthBarrier_nonpos`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

open Filter Set Topology ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The barrier `ψ(x, t) = (ψ₀(t) − |x − x₀|²)² ψ₀(t)^{−q}`, `ψ₀(t) = m (t − T₀) + r₀`. -/
@[expose] noncomputable def growthBarrier (x₀ : E) (T₀ m r₀ : ℝ) (q : ℕ) (X : E × ℝ) : ℝ :=
  (m * (X.2 - T₀) + r₀ - ‖X.1 - x₀‖ ^ 2) ^ 2 * ((m * (X.2 - T₀) + r₀) ^ q)⁻¹

/-- Derivative of `y ↦ (A − |y − x₀|²)² B`. -/
theorem hasFDerivAt_sq_sub_norm_sq_mul (x₀ : E) (A B : ℝ) (y : E) :
    HasFDerivAt (fun z : E => (A - ‖z - x₀‖ ^ 2) ^ 2 * B)
      ((-4 * B * (A - ‖y - x₀‖ ^ 2)) • innerSL ℝ (y - x₀)) y := by
  have hs := ((hasFDerivAt_id y).sub_const x₀).norm_sq
  have h := (((hasFDerivAt_const A y).sub hs).pow 2).mul_const B
  refine h.congr_fderiv ?_
  ext v
  simp [smul_eq_mul, innerSL_apply_apply]
  ring

/-- The derivative of `y ↦ (A − |y − x₀|²)² B` as a function. -/
theorem fderiv_sq_sub_norm_sq_mul (x₀ : E) (A B : ℝ) :
    fderiv ℝ (fun z : E => (A - ‖z - x₀‖ ^ 2) ^ 2 * B) =
      fun y => (-4 * B * (A - ‖y - x₀‖ ^ 2)) • innerSL ℝ (y - x₀) :=
  funext fun y => (hasFDerivAt_sq_sub_norm_sq_mul x₀ A B y).fderiv

/-- Second derivative of `y ↦ (A − |y − x₀|²)² B`:
`B (8 ⟪y − x₀, v⟫ ⟪y − x₀, w⟫ − 4 (A − |y − x₀|²) ⟪v, w⟫)`. -/
theorem fderiv_fderiv_sq_sub_norm_sq_mul_apply (x₀ : E) (A B : ℝ) (y v w : E) :
    fderiv ℝ (fderiv ℝ fun z : E => (A - ‖z - x₀‖ ^ 2) ^ 2 * B) y v w =
      B * (8 * ⟪y - x₀, v⟫ * ⟪y - x₀, w⟫ - 4 * (A - ‖y - x₀‖ ^ 2) * ⟪v, w⟫) := by
  rw [fderiv_sq_sub_norm_sq_mul]
  have hs := ((hasFDerivAt_id y).sub_const x₀).norm_sq
  have h1 : HasFDerivAt (fun z : E => -4 * B * (A - ‖z - x₀‖ ^ 2))
      ((-4 * B) • ((0 : E →L[ℝ] ℝ) - 2 • (innerSL ℝ (id y - x₀)).comp
        (ContinuousLinearMap.id ℝ E))) y :=
    ((hasFDerivAt_const A y).sub hs).const_mul _
  have h2 : HasFDerivAt (fun z : E => innerSL ℝ (z - x₀)) (innerSL ℝ) y := by
    simpa only [map_sub] using
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt (x := y)).sub_const (innerSL ℝ x₀)
  have h3 : HasFDerivAt (fun z : E => (-4 * B * (A - ‖z - x₀‖ ^ 2)) • innerSL ℝ (z - x₀)) _ y :=
    h1.smul h2
  rw [h3.fderiv]
  simp only [id, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, sub_apply,
    zero_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  rw [innerSL_apply_apply]
  push_cast
  ring

/-- `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ + ∂_v` applied to `y ↦ (A − |y − x₀|²)² B`. -/
theorem sum_hessian_sq_sub_norm_sq_mul (M : Matrix (Fin N) (Fin N) ℝ) (x₀ : E) (A B : ℝ)
    (y v : E) :
    ∑ i, ∑ j, M i j * fderiv ℝ (fderiv ℝ fun z : E => (A - ‖z - x₀‖ ^ 2) ^ 2 * B) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun z : E => (A - ‖z - x₀‖ ^ 2) ^ 2 * B) y v =
    B * (8 * ∑ i, ∑ j, M i j * (y - x₀) i * (y - x₀) j -
      4 * (A - ‖y - x₀‖ ^ 2) * ∑ i, M i i) -
      4 * B * (A - ‖y - x₀‖ ^ 2) * ⟪y - x₀, v⟫ := by
  have hD2 (i j : Fin N) : fderiv ℝ (fderiv ℝ fun z : E => (A - ‖z - x₀‖ ^ 2) ^ 2 * B) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      B * (8 * ((y - x₀) i * (y - x₀) j) - 4 * (A - ‖y - x₀‖ ^ 2) *
        (if i = j then 1 else 0)) := by
    rw [fderiv_fderiv_sq_sub_norm_sq_mul_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp only [EuclideanSpace.inner_single_right, PiLp.single_apply, map_one, one_mul,
        conj_trivial, ↓reduceIte, PiLp.sub_apply]
      ring
    · simp only [EuclideanSpace.inner_single_right, PiLp.single_apply, one_mul,
        conj_trivial, hij, Ne.symm hij, ↓reduceIte, PiLp.sub_apply]
      ring
  have e (i : Fin N) : ∑ j, M i j * (B * (8 * ((y - x₀) i * (y - x₀) j) -
      4 * (A - ‖y - x₀‖ ^ 2) * (if i = j then 1 else 0))) =
      B * 8 * ∑ j, M i j * (y - x₀) i * (y - x₀) j - B * 4 * (A - ‖y - x₀‖ ^ 2) * M i i := by
    have h1 : ∀ j, M i j * (B * (8 * ((y - x₀) i * (y - x₀) j) -
        4 * (A - ‖y - x₀‖ ^ 2) * (if i = j then 1 else 0))) =
        B * 8 * (M i j * (y - x₀) i * (y - x₀) j) -
          B * 4 * (A - ‖y - x₀‖ ^ 2) * (if i = j then M i j else 0) := by
      intro j; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  rw [(hasFDerivAt_sq_sub_norm_sq_mul x₀ A B y).fderiv]
  simp only [hD2, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- Time derivative of the barrier: with `P = ψ₀(t)`, `ψ₁ = P − d`,
`d/dt [ψ₁² P^{−q}] = m P^{−q} (2 ψ₁ − q ψ₁² / P)`. -/
theorem hasDerivAt_growthBarrier_time (x₀ : E) (T₀ m r₀ : ℝ) (k : ℕ) (x : E) {t : ℝ}
    (hP : 0 < m * (t - T₀) + r₀) :
    HasDerivAt (fun s => growthBarrier x₀ T₀ m r₀ (k + 3) (x, s))
      (m * ((m * (t - T₀) + r₀) ^ (k + 3))⁻¹ *
        (2 * (m * (t - T₀) + r₀ - ‖x - x₀‖ ^ 2) -
          (k + 3 : ℝ) * (m * (t - T₀) + r₀ - ‖x - x₀‖ ^ 2) ^ 2 / (m * (t - T₀) + r₀))) t := by
  set P := m * (t - T₀) + r₀ with hPdef
  have hPs : HasDerivAt (fun s => m * (s - T₀) + r₀) m t := by
    simpa using (((hasDerivAt_id t).sub_const T₀).const_mul m).add_const r₀
  have h1 : HasDerivAt (fun s => (m * (s - T₀) + r₀ - ‖x - x₀‖ ^ 2) ^ 2)
      (2 * (P - ‖x - x₀‖ ^ 2) * m) t := by
    have := (hPs.sub_const (‖x - x₀‖ ^ 2)).fun_pow 2
    convert this using 1
    rw [hPdef]; push_cast; ring
  have hPq : HasDerivAt (fun s => (m * (s - T₀) + r₀) ^ (k + 3))
      (((k + 3 : ℕ) : ℝ) * P ^ (k + 2) * m) t := by
    convert hPs.fun_pow (k + 3) using 1
    rw [hPdef]; push_cast; ring
  have hne : P ^ (k + 3) ≠ 0 := pow_ne_zero _ hP.ne'
  have h2 := hPq.inv hne
  have h := h1.mul h2
  unfold growthBarrier
  convert h using 1
  have hPk : P ^ (k + 3) = P ^ (k + 2) * P := pow_succ _ _
  have hP2 : P ^ (k + 2) ≠ 0 := pow_ne_zero _ hP.ne'
  simp only [Pi.inv_apply, ← hPdef]
  rw [hPk]
  field_simp
  push_cast
  ring

/-- The barrier is `C^{2,1}` (indeed smooth) on `{ψ₀ > 0}`. -/
theorem isC21On_growthBarrier (x₀ : E) (T₀ m r₀ : ℝ) (q : ℕ) :
    IsC21On {X : E × ℝ | 0 < m * (X.2 - T₀) + r₀} (growthBarrier x₀ T₀ m r₀ q) := by
  have hopen : IsOpen {X : E × ℝ | 0 < m * (X.2 - T₀) + r₀} :=
    isOpen_lt continuous_const ((continuous_const.mul (continuous_snd.sub continuous_const)).add
      continuous_const)
  refine isC21On_of_contDiffOn hopen ?_
  intro X hX
  have hP : ContDiff ℝ 2 (fun X : E × ℝ => m * (X.2 - T₀) + r₀) :=
    (contDiff_const.mul (contDiff_snd.sub contDiff_const)).add contDiff_const
  have hn : ContDiff ℝ 2 (fun X : E × ℝ => ‖X.1 - x₀‖ ^ 2) :=
    (contDiff_fst.sub contDiff_const).norm_sq ℝ
  refine ContDiffAt.contDiffWithinAt ?_
  exact ((hP.sub hn).pow 2).contDiffAt.mul
    ((hP.pow q).contDiffAt.inv (pow_ne_zero _ (ne_of_gt hX)))

/-- **The operator applied to the barrier.** With `P = ψ₀(t) > 0`, `z = x − x₀`, `ψ₁ = P − |z|²`
and `B = P^{−q}`, `q = k + 3`. -/
theorem parabolicOp_growthBarrier (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c : E × ℝ → ℝ) (x₀ : E) (T₀ m r₀ : ℝ) (k : ℕ) (X : E × ℝ)
    (hP : 0 < m * (X.2 - T₀) + r₀) :
    parabolicOp a b c (growthBarrier x₀ T₀ m r₀ (k + 3)) X =
      m * ((m * (X.2 - T₀) + r₀) ^ (k + 3))⁻¹ *
        (2 * (m * (X.2 - T₀) + r₀ - ‖X.1 - x₀‖ ^ 2) -
          (k + 3 : ℝ) * (m * (X.2 - T₀) + r₀ - ‖X.1 - x₀‖ ^ 2) ^ 2 / (m * (X.2 - T₀) + r₀)) -
      (((m * (X.2 - T₀) + r₀) ^ (k + 3))⁻¹ *
          (8 * ∑ i, ∑ j, a X i j * (X.1 - x₀) i * (X.1 - x₀) j -
            4 * (m * (X.2 - T₀) + r₀ - ‖X.1 - x₀‖ ^ 2) * ∑ i, a X i i) -
        4 * ((m * (X.2 - T₀) + r₀) ^ (k + 3))⁻¹ *
          (m * (X.2 - T₀) + r₀ - ‖X.1 - x₀‖ ^ 2) * ⟪X.1 - x₀, b X⟫ +
        c X * growthBarrier x₀ T₀ m r₀ (k + 3) X) := by
  rw [parabolicOp_apply', (hasDerivAt_growthBarrier_time x₀ T₀ m r₀ k X.1 hP).deriv]
  have hslice : (fun y : E => growthBarrier x₀ T₀ m r₀ (k + 3) (y, X.2)) =
      fun y => (m * (X.2 - T₀) + r₀ - ‖y - x₀‖ ^ 2) ^ 2 * ((m * (X.2 - T₀) + r₀) ^ (k + 3))⁻¹ :=
    rfl
  rw [hslice, sum_hessian_sq_sub_norm_sq_mul]

/-- **Algebraic core of the barrier inequality.** All quantities are real numbers: `P = ψ₀`,
`ψ₁ = P − S`, `Qa ≥ λ S` (ellipticity), `tra ≤ Λ`, `bx ≤ Λ₁ R`, `−cc ≤ Λ₂`, and
`24 q λ ≥ α F²` with `F = 2/α + 8λ + 4Λ + 4Λ₁R + Λ₂R²`. -/
theorem growth_bracket_nonpos {m α q P S lam Λ Λ₁ Λ₂ R Qa tra bx cc : ℝ} (hα : 0 < α)
    (hm₁ : 3 / (4 * α) ≤ m) (hm₂ : m ≤ 1 / α) (hP : 0 < P) (hPR : P ≤ R ^ 2) (hS : 0 ≤ S)
    (hSP : S ≤ P) (hlam : 0 < lam) (hq : 1 ≤ q) (hQa : lam * S ≤ Qa) (htra : tra ≤ Λ)
    (hbx : bx ≤ Λ₁ * R) (hcc : -cc ≤ Λ₂) (hΛ₂ : 0 ≤ Λ₂)
    (hF : α * (2 / α + 8 * lam + 4 * Λ + 4 * Λ₁ * R + Λ₂ * R ^ 2) ^ 2 ≤ 24 * q * lam) :
    m * (2 * (P - S) - q * (P - S) ^ 2 / P) - (8 * Qa - 4 * (P - S) * tra) +
      4 * (P - S) * bx - cc * (P - S) ^ 2 ≤ 0 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = P - S := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F, F = 2 / α + 8 * lam + 4 * Λ + 4 * Λ₁ * R + Λ₂ * R ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = 3 * q / (4 * α) := ⟨_, rfl⟩
  rw [← hψ]
  rw [← hFd] at hF
  have hψ0 : 0 ≤ ψ := by rw [hψ]; linarith
  have hψR : ψ ≤ R ^ 2 := by rw [hψ]; linarith
  have hD : 0 ≤ ψ ^ 2 / P := by positivity
  have t1 : m * (2 * ψ) ≤ 2 / α * ψ := by
    have h := mul_le_mul_of_nonneg_right hm₂ (by linarith : (0 : ℝ) ≤ 2 * ψ)
    have e : 1 / α * (2 * ψ) = 2 / α * ψ := by ring
    linarith
  have t2 : A * (ψ ^ 2 / P) ≤ m * (q * ψ ^ 2 / P) := by
    have h := mul_le_mul_of_nonneg_right hm₁ (by positivity : (0 : ℝ) ≤ q * (ψ ^ 2 / P))
    have e1 : A * (ψ ^ 2 / P) = 3 / (4 * α) * (q * (ψ ^ 2 / P)) := by rw [hAd]; ring
    have e2 : m * (q * ψ ^ 2 / P) = m * (q * (ψ ^ 2 / P)) := by ring
    linarith
  have t3 : lam * S = lam * P - lam * ψ := by rw [hψ]; ring
  have t4 := mul_le_mul_of_nonneg_left htra (by linarith : (0 : ℝ) ≤ 4 * ψ)
  have t5 := mul_le_mul_of_nonneg_left hbx (by linarith : (0 : ℝ) ≤ 4 * ψ)
  have t6 := mul_le_mul_of_nonneg_right hcc (sq_nonneg ψ)
  have t7 : Λ₂ * ψ ^ 2 ≤ Λ₂ * (R ^ 2 * ψ) :=
    mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right hψR hψ0) hΛ₂
  have hsum : m * (2 * ψ - q * ψ ^ 2 / P) - (8 * Qa - 4 * ψ * tra) + 4 * ψ * bx - cc * ψ ^ 2 ≤
      F * ψ - A * (ψ ^ 2 / P) - 8 * lam * P := by
    rw [hFd]
    have e : m * (2 * ψ - q * ψ ^ 2 / P) = m * (2 * ψ) - m * (q * ψ ^ 2 / P) := by ring
    rw [e]
    linear_combination t1 + t2 + 8 * hQa + t4 + t5 + t6 + t7 - 8 * t3
  refine hsum.trans ?_
  have hApos : 0 < A := by rw [hAd]; positivity
  have hdisc : F ^ 2 ≤ 32 * A * lam := by
    have e : 32 * A * lam = 24 * q * lam / α := by rw [hAd]; field_simp; ring
    rw [e, le_div_iff₀ hα]
    linarith
  have hquad : 0 ≤ A * ψ ^ 2 - F * ψ * P + 8 * lam * P ^ 2 := by
    have h4 : 0 ≤ 4 * A * (A * ψ ^ 2 - F * ψ * P + 8 * lam * P ^ 2) := by
      have e : 4 * A * (A * ψ ^ 2 - F * ψ * P + 8 * lam * P ^ 2) =
          (2 * A * ψ - F * P) ^ 2 + (32 * A * lam - F ^ 2) * P ^ 2 := by ring
      rw [e]
      have : 0 ≤ (32 * A * lam - F ^ 2) * P ^ 2 := mul_nonneg (by linarith) (sq_nonneg P)
      positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * A)).1 h4
  have e : F * ψ - A * (ψ ^ 2 / P) - 8 * lam * P =
      -(A * ψ ^ 2 - F * ψ * P + 8 * lam * P ^ 2) / P := by
    field_simp
    ring
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hP.le

end ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

end
