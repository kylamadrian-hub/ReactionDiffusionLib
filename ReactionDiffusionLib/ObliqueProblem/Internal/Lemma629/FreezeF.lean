/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.BH
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Defs
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Interp
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Freezing the interior coefficients

On a convex open set `s` of diameter `≤ 3R` (`R ≤ 1`) let `A₀ = a(x₁)`, `x₁ ∈ s`. Then
`f₀ = A₀ⁱʲ Dᵢⱼ u = Lu - (aⁱʲ - A₀ⁱʲ) Dᵢⱼ u - bⁱ Dᵢ u - c u`, and
`R² |f₀| + R^{2+α} [f₀]_α ≤ Mf + K R^α W` where `R |Du|, R² |D²u| ≤ 4096 W`,
`|u| ≤ M₀ ≤ W`, `R^{2+α} [D²u]_α ≤ W` (GT Lemma 6.1 applied to frozen coefficients,
p. 90).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.f0_bound`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric TauCeti.PDE
open scoped NNReal

variable {m : ℕ} {α : ℝ≥0}

theorem apply_eq_sum_single {k : ℕ} (L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin k)) : L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply]
  conv_lhs => rw [hv]
  simp [map_sum]

section

variable {s : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

theorem hasFDerivAt_fderiv_apply (hso : IsOpen s) (hu : ContDiffOn ℝ 2 u s) {x} (hx : x ∈ s)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (fun y ↦ fderiv ℝ u y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) x)) x := by
  have hc := hu.contDiffAt (hso.mem_nhds hx)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

theorem lip_d1 (hso : IsOpen s) (hs : Convex ℝ s) (hu : ContDiffOn ℝ 2 u s) {U₂ : ℝ}
    (hU : ∀ x ∈ s, ∀ k i, |d2 u x k i| ≤ U₂) (i : Fin (m + 1)) :
    ∀ y ∈ s, ∀ z ∈ s, |fderiv ℝ u y (EuclideanSpace.single i 1) -
      fderiv ℝ u z (EuclideanSpace.single i 1)| ≤ (m + 1 : ℕ) * U₂ * dist y z :=
  fun _ hy _ hz ↦ abs_sub_le_of_hasFDerivAt hs
    (fun x hx ↦ hasFDerivAt_fderiv_apply hso hu hx _)
    (fun x hx k ↦ by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.apply_apply]
      rw [← d2_eq_fderiv]; exact hU x hx k i) hy hz

theorem lip_u (hso : IsOpen s) (hs : Convex ℝ s) (hu : ContDiffOn ℝ 2 u s) {U₁ : ℝ}
    (hU : ∀ x ∈ s, ∀ k, |fderiv ℝ u x (EuclideanSpace.single k 1)| ≤ U₁) :
    ∀ y ∈ s, ∀ z ∈ s, |u y - u z| ≤ (m + 1 : ℕ) * U₁ * dist y z :=
  fun _ hy _ hz ↦ abs_sub_le_of_hasFDerivAt hs
    (fun x hx ↦ ((hu.contDiffAt (hso.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt) hU hy hz

end

theorem num_f {X Mf N Λ r W : ℝ} (hN : 1 ≤ N) (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) (hW : 0 ≤ W)
    (h : X ≤ Mf + N ^ 2 * Λ * (3 * r) * (4096 * W) + N * Λ * r * (4096 * W) +
      N ^ 2 * Λ * (3 * r) * W + N ^ 2 * Λ * (3 * r) * (4096 * W) + Λ * r * W +
      N * Λ * (3 * r) * (4096 * W)) :
    X ≤ Mf + 81920 * N ^ 2 * (Λ + 1) * r * W := by
  have hP : 0 ≤ Λ * (r * W) := by positivity
  have hb : 0 ≤ r * W := by positivity
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h1 : N * (Λ * (r * W)) ≤ N ^ 2 * (Λ * (r * W)) := mul_le_mul_of_nonneg_right hNN hP
  have h2 : Λ * (r * W) ≤ N ^ 2 * (Λ * (r * W)) := by nlinarith
  have h3 : 0 ≤ N ^ 2 * (r * W) := by positivity
  nlinarith

/-- **Bounds for the frozen right-hand side.** -/
theorem f0_bound {s : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hso : IsOpen s) (hs : Convex ℝ s)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u s)
    {x₁ : EuclideanSpace ℝ (Fin (m + 1))} (hx₁ : x₁ ∈ s) {R W Λ M₀ Mf H₂ : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) (hα1 : α < 1) (hΛ : 0 ≤ Λ)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 3 * R)
    (ha : ∀ i j, BH α s (fun x ↦ a x i j) Λ Λ) (hb : ∀ i, BH α s (fun x ↦ b x i) Λ Λ)
    (hc : BH α s c Λ Λ) (hL : BH α s (nonDivergenceOp a b c u) Mf Mf)
    (hu0 : ∀ x ∈ s, |u x| ≤ M₀)
    (hU1 : ∀ x ∈ s, ∀ i, R * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ 4096 * W)
    (hU2 : ∀ x ∈ s, ∀ i j, R ^ 2 * |d2 u x i j| ≤ 4096 * W)
    (hH : ∀ i j, ∀ y ∈ s, ∀ z ∈ s, |d2 u y i j - d2 u z i j| ≤ H₂ * dist y z ^ (α : ℝ))
    (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ Mf) (hH₂ : 0 ≤ H₂) (hM₀W : M₀ ≤ W)
    (hHW : R ^ (2 + (α : ℝ)) * H₂ ≤ W) :
    (∀ x ∈ s, R ^ 2 * |∑ i, ∑ j, a x₁ i j * d2 u x i j| ≤
      Mf + 81920 * (m + 1) ^ 2 * (Λ + 1) * R ^ (α : ℝ) * W) ∧
    ∀ x ∈ s, ∀ y ∈ s, R ^ (2 + (α : ℝ)) *
      |∑ i, ∑ j, a x₁ i j * d2 u x i j - ∑ i, ∑ j, a x₁ i j * d2 u y i j| ≤
      (Mf + 81920 * (m + 1) ^ 2 * (Λ + 1) * R ^ (α : ℝ) * W) * dist x y ^ (α : ℝ) := by
  have hW : 0 ≤ W := hM₀.trans hM₀W
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_pos m
  set U₁ := 4096 * W / R with hU₁
  set U₂ := 4096 * W / R ^ 2 with hU₂
  have hP1 : R * U₁ = 4096 * W := by rw [hU₁]; field_simp
  have hP2 : R ^ 2 * U₂ = 4096 * W := by rw [hU₂]; field_simp
  have hU₁0 : 0 ≤ U₁ := by positivity
  have hU₂0 : 0 ≤ U₂ := by positivity
  have hU1' : ∀ x ∈ s, ∀ i, |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ U₁ :=
    fun x hx i ↦ by rw [hU₁, le_div_iff₀ hR, mul_comm]; exact hU1 x hx i
  have hU2' : ∀ x ∈ s, ∀ i j, |d2 u x i j| ≤ U₂ :=
    fun x hx i j ↦ by rw [hU₂, le_div_iff₀ (by positivity), mul_comm]; exact hU2 x hx i j
  set t₁ := (3 * R) ^ (α : ℝ) with ht₁
  set s₁ := (3 * R) ^ (1 - (α : ℝ)) with hs₁
  set r := R ^ (α : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hRr : R ≤ r := by
    rw [hr]
    calc R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
      _ ≤ R ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hR hR1 hα1'.le
  have hr1 : r ≤ 1 := Real.rpow_le_one hR.le hR1 (by positivity)
  have ht₁r : t₁ ≤ 3 * r := by
    rw [ht₁, Real.mul_rpow (by norm_num) hR.le, hr]
    refine mul_le_mul_of_nonneg_right ?_ hr0
    calc (3 : ℝ) ^ (α : ℝ) ≤ 3 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1'.le
      _ = 3 := Real.rpow_one 3
  have hs₁r : s₁ * r ≤ 3 * R := by
    have e : s₁ * t₁ = 3 * R := by
      rw [hs₁, ht₁, ← Real.rpow_add (by positivity)]; simp
    have hrt : r ≤ t₁ := by
      rw [hr, ht₁]; exact Real.rpow_le_rpow hR.le (by linarith) (by positivity)
    calc s₁ * r ≤ s₁ * t₁ := mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = 3 * R := e
  have hR2α : R ^ (2 + (α : ℝ)) = R ^ 2 * r := by rw [Real.rpow_add hR, Real.rpow_two]
  -- the pieces
  have Pa : ∀ i j, BH α s (fun x ↦ a x i j - a x₁ i j) (Λ * t₁) Λ := fun i j ↦
    ⟨fun x hx ↦ ((ha i j).2 x hx x₁ hx₁).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hdiam x hx x₁ hx₁) (by positivity)) hΛ),
      fun x hx y hy ↦ by rw [sub_sub_sub_cancel_right]; exact (ha i j).2 x hx y hy⟩
  have Pd : ∀ i j, BH α s (fun x ↦ d2 u x i j) U₂ H₂ := fun i j ↦
    ⟨fun x hx ↦ hU2' x hx i j, hH i j⟩
  have PDu : ∀ i, BH α s (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1)) U₁
      (N * U₂ * s₁) := fun i ↦
    BH.of_lip hα1'.le (by positivity) (by positivity) (fun x hx ↦ hU1' x hx i)
      (lip_d1 hso hs hu (fun x hx k i ↦ hU2' x hx k i) i) hdiam
  have Pu : BH α s u M₀ (N * U₁ * s₁) :=
    BH.of_lip hα1'.le (by positivity) (by positivity) hu0 (lip_u hso hs hu hU1') hdiam
  have Ptot := ((hL.sub (BH.sum Finset.univ fun i _ ↦ BH.sum Finset.univ fun j _ ↦
      (Pa i j).mul (Pd i j) (by positivity))).sub
    (BH.sum Finset.univ fun i _ ↦ ((hb i).mul (PDu i) hΛ))).sub (hc.mul Pu hΛ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at Ptot
  have hid : ∀ x ∈ s, nonDivergenceOp a b c u x -
      ∑ i, ∑ j, (a x i j - a x₁ i j) * d2 u x i j -
      ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) - c x * u x =
      ∑ i, ∑ j, a x₁ i j * d2 u x i j := by
    intro x _
    rw [nonDivergenceOp_apply, apply_eq_sum_single (fderiv ℝ u x) (b x)]
    simp only [← d2_eq_fderiv, sub_mul, Finset.sum_sub_distrib]
    ring
  have Pf := Ptot.congr hid
  have hcast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; ring
  rw [← hN] at Pf
  have hN2 : N ^ 2 = (m + 1 : ℝ) ^ 2 := by rw [hN, hcast]
  -- the numerical bounds
  have hK0 : 0 ≤ Λ * W := by positivity
  have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
  have hR2r' : R ^ 2 ≤ r := by
    calc R ^ 2 = R * R := sq R
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left hR1 hR.le
      _ = R := mul_one R
      _ ≤ r := hRr
  have hB : R ^ 2 * (Mf + N * (N * (Λ * t₁ * U₂)) + N * (Λ * U₁) + Λ * M₀) ≤
      Mf + 81920 * (m + 1) ^ 2 * (Λ + 1) * r * W := by
    have h1 : R ^ 2 * Mf ≤ Mf := mul_le_of_le_one_left hMf hR2
    have h2 : R ^ 2 * (N * (N * (Λ * t₁ * U₂))) ≤ N ^ 2 * Λ * (3 * r) * (4096 * W) := by
      have : R ^ 2 * (N * (N * (Λ * t₁ * U₂))) = N ^ 2 * Λ * t₁ * (R ^ 2 * U₂) := by ring
      rw [this, hP2]
      gcongr
    have h3 : R ^ 2 * (N * (Λ * U₁)) ≤ N * Λ * r * (4096 * W) := by
      have : R ^ 2 * (N * (Λ * U₁)) = N * Λ * R * (R * U₁) := by ring
      rw [this, hP1]
      gcongr
    have h4 : R ^ 2 * (Λ * M₀) ≤ Λ * r * W := by
      calc R ^ 2 * (Λ * M₀) ≤ r * (Λ * W) :=
            mul_le_mul hR2r' (mul_le_mul_of_nonneg_left hM₀W hΛ) (by positivity) hr0
        _ = Λ * r * W := by ring
    rw [← hN2]
    refine num_f hN1 hΛ hr0 hW ?_
    have : 0 ≤ N ^ 2 * Λ * (3 * r) * W + N ^ 2 * Λ * (3 * r) * (4096 * W) +
      N * Λ * (3 * r) * (4096 * W) := by positivity
    rw [mul_add, mul_add, mul_add]
    linarith
  have hH' : R ^ (2 + (α : ℝ)) * (Mf + N * (N * (Λ * U₂ + Λ * t₁ * H₂)) +
      N * (Λ * U₁ + Λ * (N * U₂ * s₁)) + (Λ * M₀ + Λ * (N * U₁ * s₁))) ≤
      Mf + 81920 * (m + 1) ^ 2 * (Λ + 1) * r * W := by
    rw [hR2α]
    have hR2r : R ^ 2 * r ≤ 1 := (mul_le_mul hR2 hr1 hr0 zero_le_one).trans_eq (one_mul 1)
    have hRH : R ^ 2 * r * H₂ ≤ W := by rw [← hR2α]; exact hHW
    have h1 : R ^ 2 * r * Mf ≤ Mf := mul_le_of_le_one_left hMf hR2r
    have h2 : R ^ 2 * r * (N * (N * (Λ * U₂))) ≤ N ^ 2 * Λ * (3 * r) * (4096 * W) := by
      have : R ^ 2 * r * (N * (N * (Λ * U₂))) = N ^ 2 * Λ * r * (R ^ 2 * U₂) := by ring
      rw [this, hP2]
      have : N ^ 2 * Λ * r ≤ N ^ 2 * Λ * (3 * r) := by
        have : 0 ≤ N ^ 2 * Λ * r := by positivity
        linarith
      gcongr
    have h3 : R ^ 2 * r * (N * (N * (Λ * t₁ * H₂))) ≤ N ^ 2 * Λ * (3 * r) * W := by
      have : R ^ 2 * r * (N * (N * (Λ * t₁ * H₂))) = N ^ 2 * Λ * t₁ * (R ^ 2 * r * H₂) := by
        ring
      rw [this]; gcongr
    have h4 : R ^ 2 * r * (N * (Λ * U₁)) ≤ N * Λ * r * (4096 * W) := by
      have : R ^ 2 * r * (N * (Λ * U₁)) = N * Λ * r * R * (R * U₁) := by ring
      rw [this, hP1]
      have : N * Λ * r * R ≤ N * Λ * r * 1 := by gcongr
      have : 0 ≤ 4096 * W := by positivity
      calc N * Λ * r * R * (4096 * W) ≤ N * Λ * r * 1 * (4096 * W) := by gcongr
        _ = _ := by ring
    have h5 : R ^ 2 * r * (N * (Λ * (N * U₂ * s₁))) ≤ N ^ 2 * Λ * (3 * r) * (4096 * W) := by
      have : R ^ 2 * r * (N * (Λ * (N * U₂ * s₁))) = N ^ 2 * Λ * (s₁ * r) * (R ^ 2 * U₂) := by
        ring
      rw [this, hP2]
      have : s₁ * r ≤ 3 * r := hs₁r.trans (by linarith)
      gcongr
    have h6 : R ^ 2 * r * (Λ * M₀) ≤ Λ * r * W := by
      calc R ^ 2 * r * (Λ * M₀) ≤ 1 * r * (Λ * W) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hR2 hr0)
              (mul_le_mul_of_nonneg_left hM₀W hΛ) (by positivity) (by positivity)
        _ = Λ * r * W := by ring
    have h7 : R ^ 2 * r * (Λ * (N * U₁ * s₁)) ≤ N * Λ * (3 * r) * (4096 * W) := by
      have : R ^ 2 * r * (Λ * (N * U₁ * s₁)) = N * Λ * (R * (s₁ * r)) * (R * U₁) := by ring
      rw [this, hP1]
      have : R * (s₁ * r) ≤ 3 * r := by
        calc R * (s₁ * r) ≤ 1 * (3 * R) := mul_le_mul hR1 hs₁r (by positivity) zero_le_one
          _ ≤ 3 * r := by linarith
      gcongr
    rw [← hN2]
    refine num_f hN1 hΛ hr0 hW ?_
    simp only [mul_add] at *
    linarith
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Pf.1 x hx) (by positivity)).trans hB
  · calc R ^ (2 + (α : ℝ)) * |_ - _| ≤ R ^ (2 + (α : ℝ)) * ((Mf + N * (N * (Λ * U₂ +
          Λ * t₁ * H₂)) + N * (Λ * U₁ + Λ * (N * U₂ * s₁)) + (Λ * M₀ + Λ * (N * U₁ * s₁))) *
          dist x y ^ (α : ℝ)) := mul_le_mul_of_nonneg_left (Pf.2 x hx y hy) (by positivity)
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hH' (by positivity)

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
