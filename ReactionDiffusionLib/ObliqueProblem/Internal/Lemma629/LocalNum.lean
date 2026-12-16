/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.BH
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Algebra.Order.Chebyshev

/-!
# Auxiliary bounds for the local estimate

Ellipticity of a frozen coefficient matrix, `BH` from `HolderOnWith`, and the final
arithmetic (`final_num`): the constant of Lemma 6.28 times the data of the frozen problem is at
most `K (M₀ + Mφ + Mf) + ε₀ R^{2+α} H₂`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.final_num`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric
open scoped NNReal

/-- Upper ellipticity bound from entry bounds. -/
theorem quad_le_of_abs_le {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hA : ∀ i j, |A i j| ≤ Λ) (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ i, ∑ j, A i j * ξ i * ξ j ≤ (m + 1) * Λ * ‖ξ‖ ^ 2 := by
  have h1 : ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Λ * (∑ i, |ξ i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc A i j * ξ i * ξ j ≤ |A i j * ξ i * ξ j| := le_abs_self _
      _ = |A i j| * (|ξ i| * |ξ j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ Λ * (|ξ i| * |ξ j|) := mul_le_mul_of_nonneg_right (hA i j) (by positivity)
  have h2 : (∑ i, |ξ i|) ^ 2 ≤ (m + 1) * ‖ξ‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |ξ i|)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simpa [sq_abs] using this
  calc _ ≤ Λ * (∑ i, |ξ i|) ^ 2 := h1
    _ ≤ Λ * ((m + 1) * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hΛ
    _ = _ := by ring

theorem norm_le_sum_abs {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : ‖v‖ ≤ ∑ i, |v i| := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply]
  conv_lhs => rw [hv]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_smul]

/-- `BH` from a sup bound and `HolderOnWith`. -/
theorem bh_of_holder {X : Type*} [PseudoMetricSpace X] {α : ℝ≥0} {s t : Set X} {f : X → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hst : s ⊆ t) (h0 : ∀ x ∈ t, |f x| ≤ M)
    (h1 : HolderOnWith M.toNNReal α f t) : BH α s f M M :=
  ⟨fun x hx ↦ h0 x (hst hx), fun x hx y hy ↦ by
    have := h1.dist_le (hst hx) (hst hy)
    rwa [Real.coe_toNNReal _ hM, Real.dist_eq] at this⟩

/-- **The final arithmetic.** -/
theorem final_num {C Cm M₀ Mφ Mf Λ κ Kφ Kf R r η H ε₀ ε₁ P nb M : ℝ}
    (hC : 0 ≤ C) (hCm : C ≤ Cm) (_hη : 0 ≤ η) (hCη : C * η ≤ ε₁) (hκ : 0 < κ)
    (hM₀ : 0 ≤ M₀) (hMφ : 0 ≤ Mφ) (hMf : 0 ≤ Mf) (hΛ : 0 ≤ Λ) (hKφ : 0 ≤ Kφ) (hKf : 0 ≤ Kf)
    (hR : 0 ≤ R) (hRr : R ≤ r) (hH : 0 ≤ H) (hM : 0 ≤ M) (hε₀ : 0 ≤ ε₀)
    (hsmall : Cm * r * (4 * Kφ * (1 + 2 * M * Λ) / κ + 4 * Kf) ≤ ε₀ / 2)
    (hε₁ : 4 * Kφ * ε₁ / κ ≤ ε₀ / 2)
    (hP : P / nb ≤ 4 * (Mφ + Λ * M₀ + Kφ * (R + (M * Λ * (2 * R) + η)) * (M₀ + H)) / κ) :
    C * (M₀ + P / nb + 4 * (Mf + Kf * r * (M₀ + H))) ≤
      (Cm * (5 + 4 * (1 + Λ) / κ) + ε₀) * (M₀ + Mφ + Mf) + ε₀ * H := by
  set W := M₀ + H with hW
  have hW0 : 0 ≤ W := by positivity
  set iκ := 1 / κ with hiκ
  have hiκ0 : 0 ≤ iκ := by positivity
  have hdiv : ∀ x, x / κ = x * iκ := fun x ↦ by rw [hiκ]; ring
  rw [hdiv] at hP hsmall hε₁
  rw [hdiv]
  have hr0 : 0 ≤ r := hR.trans hRr
  set A := M₀ + Mφ + Mf with hA
  set Y := 4 * (Mφ + Λ * M₀) * iκ + Kφ * r * (1 + 2 * M * Λ) * (4 * iκ * W) +
    4 * Kφ * η * iκ * W with hY
  have hRr' : Kφ * R * (1 + 2 * M * Λ) ≤ Kφ * r * (1 + 2 * M * Λ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRr hKφ) (by positivity)
  have hP' : P / nb ≤ Y := by
    calc P / nb ≤ 4 * (Mφ + Λ * M₀ + Kφ * (R + (M * Λ * (2 * R) + η)) * W) * iκ := hP
      _ = 4 * (Mφ + Λ * M₀) * iκ + Kφ * R * (1 + 2 * M * Λ) * (4 * iκ * W) +
          4 * Kφ * η * iκ * W := by ring
      _ ≤ Y := by
          have := mul_le_mul_of_nonneg_right hRr' (by positivity : 0 ≤ 4 * iκ * W)
          rw [hY]; linarith
  have e1 : C * (M₀ + P / nb + 4 * (Mf + Kf * r * W)) ≤
      C * (M₀ + 4 * (Mφ + Λ * M₀) * iκ + 4 * Mf) +
        C * r * (4 * Kφ * (1 + 2 * M * Λ) * iκ + 4 * Kf) * W + 4 * Kφ * (C * η) * iκ * W := by
    calc C * (M₀ + P / nb + 4 * (Mf + Kf * r * W)) ≤
        C * (M₀ + Y + 4 * (Mf + Kf * r * W)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC
      _ = _ := by rw [hY]; ring
  have e2 : C * (M₀ + 4 * (Mφ + Λ * M₀) * iκ + 4 * Mf) ≤ Cm * (5 + 4 * (1 + Λ) * iκ) * A := by
    have hm : Λ * M₀ ≤ Λ * A := mul_le_mul_of_nonneg_left (by rw [hA]; linarith) hΛ
    have h0 : Mφ + Λ * M₀ ≤ (1 + Λ) * A := by
      have : (1 + Λ) * A = A + Λ * A := by ring
      rw [this, hA]; linarith
    have h1 : M₀ + 4 * (Mφ + Λ * M₀) * iκ + 4 * Mf ≤ (5 + 4 * (1 + Λ) * iκ) * A := by
      have := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ 4 * iκ)
      have e : (5 + 4 * (1 + Λ) * iκ) * A = 5 * A + (1 + Λ) * A * (4 * iκ) := by ring
      have e' : 4 * (Mφ + Λ * M₀) * iκ = (Mφ + Λ * M₀) * (4 * iκ) := by ring
      rw [e, e', hA]
      rw [hA] at this
      linarith
    calc _ ≤ C * ((5 + 4 * (1 + Λ) * iκ) * A) := mul_le_mul_of_nonneg_left h1 hC
      _ ≤ Cm * ((5 + 4 * (1 + Λ) * iκ) * A) := mul_le_mul_of_nonneg_right hCm (by positivity)
      _ = _ := by ring
  have e3 : C * r * (4 * Kφ * (1 + 2 * M * Λ) * iκ + 4 * Kf) * W ≤ ε₀ / 2 * W := by
    have h : C * r * (4 * Kφ * (1 + 2 * M * Λ) * iκ + 4 * Kf) ≤
        Cm * r * (4 * Kφ * (1 + 2 * M * Λ) * iκ + 4 * Kf) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm hr0) (by positivity)
    exact mul_le_mul_of_nonneg_right (h.trans hsmall) hW0
  have e4 : 4 * Kφ * (C * η) * iκ * W ≤ ε₀ / 2 * W := by
    have h : 4 * Kφ * (C * η) * iκ ≤ 4 * Kφ * ε₁ * iκ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCη (by positivity)) hiκ0
    exact mul_le_mul_of_nonneg_right (h.trans hε₁) hW0
  have hfin : ε₀ / 2 * W + ε₀ / 2 * W ≤ ε₀ * A + ε₀ * H := by
    have : ε₀ * M₀ ≤ ε₀ * A := mul_le_mul_of_nonneg_left (by rw [hA]; linarith) hε₀
    have e : ε₀ / 2 * W + ε₀ / 2 * W = ε₀ * M₀ + ε₀ * H := by rw [hW]; ring
    rw [e]; linarith
  have e5 : (Cm * (5 + 4 * (1 + Λ) * iκ) + ε₀) * A + ε₀ * H =
      Cm * (5 + 4 * (1 + Λ) * iκ) * A + (ε₀ * A + ε₀ * H) := by ring
  rw [e5]
  linarith

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
