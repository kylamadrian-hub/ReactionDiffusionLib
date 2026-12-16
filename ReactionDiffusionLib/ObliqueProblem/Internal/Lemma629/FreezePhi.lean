/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.BH
public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Trace
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.BdrySetup
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.FreezeF
import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Interp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Freezing the boundary operator

On the flat portion `T'` the condition `γ u + Du·β = φ` is rewritten as `Du·bt = φ₀` with
`φ₀ = σ φ - σ γ u - Σᵢ Dᵢu (σ βᵢ - btᵢ)` (`σ = ±1`, `bt` constant), and
`R |φ₀| + R² |Dφ₀| + R^{2+α} [Dφ₀]_α ≤ Mφ + Λ M₀ + K (R + E) W`, where `E` bounds
`|σβ - bt|` on `T'` (GT p. 126: "the boundary condition (6.72) is replaced by a constant
coefficient condition").

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.phi0_bound`
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric
open scoped NNReal

variable {m : ℕ} {α : ℝ≥0}

theorem num_phi {X Mφ Λ M₀ N R Eb W : ℝ} (hN : 1 ≤ N) (hΛ : 0 ≤ Λ) (_hR : 0 ≤ R)
    (hEb : 0 ≤ Eb) (hW : 0 ≤ W)
    (h : X ≤ Mφ + Λ * M₀ + (16 * 4096) * N ^ 2 * (Λ + 1) * R * W +
      4097 * N * Eb * W) :
    X ≤ Mφ + Λ * M₀ + 65536 * N ^ 2 * (Λ + 1) * (R + Eb) * W := by
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h1 : N * Eb * W ≤ N ^ 2 * (Λ + 1) * Eb * W := by
    have : N ≤ N ^ 2 * (Λ + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hEb hW)
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg N) (by linarith : (0:ℝ) ≤ Λ + 1))
    (mul_nonneg hEb hW)]

theorem coef_aux {N Λ P : ℝ} (hN : 1 ≤ N) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P) :
    N * Λ * P ≤ N ^ 2 * (Λ + 1) * P ∧ Λ * P ≤ N ^ 2 * (Λ + 1) * P ∧
      N * (N * Λ * P) ≤ N ^ 2 * (Λ + 1) * P := by
  have hN0 : 0 ≤ N := by linarith
  have hk := mul_nonneg (mul_nonneg hN0 hΛ) (by linarith : 0 ≤ N - 1)
  have h1 : N * Λ ≤ N ^ 2 * (Λ + 1) := by nlinarith
  have h2 : Λ ≤ N ^ 2 * (Λ + 1) := by nlinarith
  have h3 : N * (N * Λ) ≤ N ^ 2 * (Λ + 1) := by nlinarith
  refine ⟨mul_le_mul_of_nonneg_right h1 hP, mul_le_mul_of_nonneg_right h2 hP, ?_⟩
  have := mul_le_mul_of_nonneg_right h3 hP
  linarith

theorem phi_num_B {m : ℕ} {Mφ Λ M₀ N R Eb W U₁ U₂ H₂ : ℝ} (hN1 : 1 ≤ N) (_hmN : (m : ℝ) ≤ N)
    (_hm0 : (0 : ℝ) ≤ m) (hΛ : 0 ≤ Λ) (hR : 0 < R) (_hR1 : R ≤ 1) (hR2 : R ^ 2 ≤ 1)
    (hMφ : 0 ≤ Mφ) (hM₀ : 0 ≤ M₀) (hEb0 : 0 ≤ Eb) (hW : 0 ≤ W) (_hU₁ : 0 ≤ U₁) (_hU₂ : 0 ≤ U₂)
    (_hH₂ : 0 ≤ H₂) (hP1 : R * U₁ ≤ 4096 * W) (hP2 : R ^ 2 * U₂ ≤ 4096 * W) :
    (Mφ + (Λ * M₀ + Λ * U₁) + N * (U₁ * Λ + Eb * U₂)) * R ^ 2 ≤
      Mφ + Λ * M₀ + 16 * 4096 * N ^ 2 * (Λ + 1) * R * W + 4097 * N * Eb * W := by
    have e1 : Mφ * R ^ 2 ≤ Mφ := mul_le_of_le_one_right hMφ hR2
    have e2 : Λ * M₀ * R ^ 2 ≤ Λ * M₀ := mul_le_of_le_one_right (by positivity) hR2
    have e3 : Λ * U₁ * R ^ 2 ≤ Λ * R * (4096 * W) := by
      have : Λ * U₁ * R ^ 2 = Λ * R * (R * U₁) := by ring
      rw [this]; gcongr
    have e4 : N * (U₁ * Λ + Eb * U₂) * R ^ 2 ≤
        N * Λ * R * (4096 * W) + N * Eb * (4096 * W) := by
      have : N * (U₁ * Λ + Eb * U₂) * R ^ 2 = N * Λ * R * (R * U₁) +
        N * Eb * (R ^ 2 * U₂) := by ring
      rw [this]; gcongr
    obtain ⟨c1, c2, -⟩ := coef_aux hN1 hΛ (mul_nonneg hR.le hW)
    have : 0 ≤ N * Eb * W := by positivity
    have hx : (Mφ + (Λ * M₀ + Λ * U₁) + N * (U₁ * Λ + Eb * U₂)) * R ^ 2 =
        Mφ * R ^ 2 + Λ * M₀ * R ^ 2 + Λ * U₁ * R ^ 2 + N * (U₁ * Λ + Eb * U₂) * R ^ 2 := by
      ring
    rw [hx]
    have : 0 ≤ N ^ 2 * (Λ + 1) * (R * W) := by positivity
    nlinarith [e1, e2, e3, e4, c1, c2, this]

theorem phi_num_H {m : ℕ} {Mφ Λ M₀ N R Eb W U₁ U₂ H₂ : ℝ} (hN1 : 1 ≤ N) (hmN : (m : ℝ) ≤ N)
    (_hm0 : (0 : ℝ) ≤ m) (hΛ : 0 ≤ Λ) (hR : 0 < R) (hR1 : R ≤ 1) (hR2 : R ^ 2 ≤ 1)
    (hMφ : 0 ≤ Mφ) (hM₀ : 0 ≤ M₀) (hEb0 : 0 ≤ Eb) (hW : 0 ≤ W) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂)
    (_hH₂ : 0 ≤ H₂) (hP1 : R * U₁ ≤ 4096 * W) (hP2 : R ^ 2 * U₂ ≤ 4096 * W) {s₁ r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hs₁ : 0 ≤ s₁) (hs₁r : s₁ * r ≤ 3 * R) (hRH : R ^ 2 * r * H₂ ≤ W) :
    (Mφ + (Λ * M₀ + Λ * (m * U₁ * s₁) + (m * Λ * s₁ * U₁ + Λ * (m * U₂ * s₁))) +
        N * (m * U₂ * s₁ * Λ + U₁ * Λ + (m * Λ * s₁ * U₂ + Eb * H₂))) * (R ^ 2 * r) ≤
      Mφ + Λ * M₀ + 16 * 4096 * N ^ 2 * (Λ + 1) * R * W + 4097 * N * Eb * W := by
    have hR2r : R ^ 2 * r ≤ 1 := (mul_le_mul hR2 hr1 hr0 zero_le_one).trans_eq (one_mul 1)
    have hm1 : (m : ℝ) ≤ N := hmN
    -- every term
    have t1 : Mφ * (R ^ 2 * r) ≤ Mφ := mul_le_of_le_one_right hMφ hR2r
    have t2 : (Λ * M₀ + (Λ * (m * U₁ * s₁))) * (R ^ 2 * r) ≤
        Λ * M₀ + 3 * N * Λ * R * (4096 * W) := by
      have a1 : Λ * M₀ * (R ^ 2 * r) ≤ Λ * M₀ := mul_le_of_le_one_right (by positivity) hR2r
      have a2 : Λ * (m * U₁ * s₁) * (R ^ 2 * r) ≤ 3 * N * Λ * R * (4096 * W) := by
        have : Λ * (m * U₁ * s₁) * (R ^ 2 * r) = m * Λ * (R * (s₁ * r)) * (R * U₁) := by ring
        rw [this]
        have : R * (s₁ * r) ≤ 3 * R := by
          calc R * (s₁ * r) ≤ 1 * (3 * R) := mul_le_mul hR1 hs₁r (by positivity) zero_le_one
            _ = 3 * R := one_mul _
        have : m * Λ * (R * (s₁ * r)) ≤ 3 * N * Λ * R := by
          calc m * Λ * (R * (s₁ * r)) ≤ N * Λ * (3 * R) := by gcongr
            _ = 3 * N * Λ * R := by ring
        gcongr
      nlinarith
    have t3 : (m * Λ * s₁ * U₁ + Λ * (m * U₂ * s₁)) * (R ^ 2 * r) ≤
        6 * N * Λ * R * (4096 * W) := by
      have : (m * Λ * s₁ * U₁ + Λ * (m * U₂ * s₁)) * (R ^ 2 * r) =
          m * Λ * R * (s₁ * r) * (R * U₁) + m * Λ * (s₁ * r) * (R ^ 2 * U₂) := by ring
      rw [this]
      have b1 : m * Λ * R * (s₁ * r) * (R * U₁) ≤ 3 * N * Λ * R * (4096 * W) := by
        have ha1 : m * Λ * R * (s₁ * r) ≤ N * Λ * R * (3 * R) := by gcongr
        have ha2 : N * Λ * R * (3 * R) ≤ 3 * N * Λ * R := by
          have : N * Λ * R * (3 * R) = 3 * N * Λ * R * R := by ring
          rw [this]
          exact mul_le_of_le_one_right (by positivity) hR1
        exact mul_le_mul (ha1.trans ha2) hP1 (by positivity) (by positivity)
      have b2 : m * Λ * (s₁ * r) * (R ^ 2 * U₂) ≤ 3 * N * Λ * R * (4096 * W) := by
        calc m * Λ * (s₁ * r) * (R ^ 2 * U₂) ≤ N * Λ * (3 * R) * (4096 * W) := by gcongr
          _ = _ := by ring
      linarith
    have inner : (m * U₂ * s₁ * Λ + U₁ * Λ + (m * Λ * s₁ * U₂ + Eb * H₂)) * (R ^ 2 * r) ≤
        7 * N * Λ * R * (4096 * W) + Eb * W := by
      have : (m * U₂ * s₁ * Λ + U₁ * Λ + (m * Λ * s₁ * U₂ + Eb * H₂)) * (R ^ 2 * r) =
          2 * (m * Λ * (s₁ * r) * (R ^ 2 * U₂)) + Λ * r * R * (R * U₁) +
            Eb * (R ^ 2 * r * H₂) := by ring
      rw [this]
      have c1 : m * Λ * (s₁ * r) * (R ^ 2 * U₂) ≤ 3 * N * Λ * R * (4096 * W) := by
        calc m * Λ * (s₁ * r) * (R ^ 2 * U₂) ≤ N * Λ * (3 * R) * (4096 * W) := by gcongr
          _ = _ := by ring
      have c2 : Λ * r * R * (R * U₁) ≤ N * Λ * R * (4096 * W) := by
        have : Λ * r * R ≤ N * Λ * R := by
          calc Λ * r * R ≤ Λ * 1 * R := by gcongr
            _ ≤ N * Λ * R := by nlinarith [mul_nonneg hΛ hR.le]
        gcongr
      have c3 : Eb * (R ^ 2 * r * H₂) ≤ Eb * W := mul_le_mul_of_nonneg_left hRH hEb0
      linarith
    have t4 : N * (m * U₂ * s₁ * Λ + U₁ * Λ + (m * Λ * s₁ * U₂ + Eb * H₂)) * (R ^ 2 * r) ≤
        N * (7 * N * Λ * R * (4096 * W) + Eb * W) := by
      calc N * (m * U₂ * s₁ * Λ + U₁ * Λ + (m * Λ * s₁ * U₂ + Eb * H₂)) * (R ^ 2 * r) =
          N * ((m * U₂ * s₁ * Λ + U₁ * Λ + (m * Λ * s₁ * U₂ + Eb * H₂)) * (R ^ 2 * r)) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left inner (by positivity)
    obtain ⟨c1, c2, c3⟩ := coef_aux hN1 hΛ (mul_nonneg hR.le hW)
    have h0 : 0 ≤ N * Eb * W := by positivity
    have h00 : 0 ≤ N ^ 2 * (Λ + 1) * (R * W) := by positivity
    have hx : (Mφ + (Λ * M₀ + Λ * (m * U₁ * s₁) + (m * Λ * s₁ * U₁ + Λ * (m * U₂ * s₁))) +
        N * (m * U₂ * s₁ * Λ + U₁ * Λ + (m * Λ * s₁ * U₂ + Eb * H₂))) * (R ^ 2 * r) =
        Mφ * (R ^ 2 * r) + (Λ * M₀ + Λ * (m * U₁ * s₁)) * (R ^ 2 * r) +
        (m * Λ * s₁ * U₁ + Λ * (m * U₂ * s₁)) * (R ^ 2 * r) +
        N * (m * U₂ * s₁ * Λ + U₁ * Λ + (m * Λ * s₁ * U₂ + Eb * H₂)) * (R ^ 2 * r) := by
      ring
    rw [hx]
    nlinarith [t1, t2, t3, t4, c1, c2, c3, h0, h00]

/-- **Bounds for the frozen boundary datum.** -/
theorem phi0_bound {T' : Set (EuclideanSpace ℝ (Fin m))} (hTo : IsOpen T') (hTc : Convex ℝ T')
    {σ : ℝ} (hσ : |σ| = 1) {bt : EuclideanSpace ℝ (Fin (m + 1))}
    {φ γ U0 : EuclideanSpace ℝ (Fin m) → ℝ}
    {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
    {V : Fin (m + 1) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Zt : Fin (m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin m) → ℝ}
    {U0' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {V' : Fin (m + 1) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {R W Λ M₀ Mφ U₁ U₂ H₂ Eb : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hα1 : α < 1) (hΛ : 0 ≤ Λ)
    (hdiam : ∀ x ∈ T', ∀ y ∈ T', dist x y ≤ 3 * R)
    (hφ1 : ContDiffOn ℝ 1 φ T') (hγ1 : ContDiffOn ℝ 1 γ T')
    (hβ1 : ∀ i, ContDiffOn ℝ 1 (fun y ↦ β y i) T')
    (hU0 : ∀ x ∈ T', HasFDerivAt U0 (U0' x) x) (hU0c : ContinuousOn U0' T')
    (hU0e : ∀ x ∈ T', ∀ j, U0' x (EuclideanSpace.single j 1) = V j.castSucc x)
    (hV : ∀ i, ∀ x ∈ T', HasFDerivAt (V i) (V' i x) x) (hVc : ∀ i, ContinuousOn (V' i) T')
    (hVe : ∀ i, ∀ x ∈ T', ∀ j, V' i x (EuclideanSpace.single j 1) = Zt j.castSucc i x)
    (hφ0 : ∀ x ∈ T', |φ x| ≤ Mφ)
    (hφ : ∀ j, BH α T' (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) Mφ Mφ)
    (hγ0 : ∀ x ∈ T', |γ x| ≤ Λ)
    (hγ : ∀ j, BH α T' (fun x ↦ fderiv ℝ γ x (EuclideanSpace.single j 1)) Λ Λ)
    (hβ : ∀ i j, BH α T' (fun x ↦ fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)) Λ Λ)
    (hu0 : ∀ x ∈ T', |U0 x| ≤ M₀) (hV0 : ∀ i, ∀ x ∈ T', |V i x| ≤ U₁)
    (hZ0 : ∀ k i, ∀ x ∈ T', |Zt k i x| ≤ U₂)
    (hZH : ∀ k i, ∀ x ∈ T', ∀ y ∈ T', |Zt k i x - Zt k i y| ≤ H₂ * dist x y ^ (α : ℝ))
    (hEb : ∀ i, ∀ x ∈ T', |σ * β x i - bt i| ≤ Eb)
    (hM₀ : 0 ≤ M₀) (hMφ : 0 ≤ Mφ) (hH₂ : 0 ≤ H₂) (hEb0 : 0 ≤ Eb)
    (hP1 : R * U₁ ≤ 4096 * W) (hP2 : R ^ 2 * U₂ ≤ 4096 * W) (hHW : R ^ (2 + (α : ℝ)) * H₂ ≤ W)
    (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) :
    ContDiffOn ℝ 1 (fun x ↦ σ * φ x - σ * (γ x * U0 x) - ∑ i, V i x * (σ * β x i - bt i)) T' ∧
    (∀ x ∈ T', R * |σ * φ x - σ * (γ x * U0 x) - ∑ i, V i x * (σ * β x i - bt i)| ≤
      Mφ + Λ * M₀ + 65536 * (m + 1) ^ 2 * (Λ + 1) * (R + Eb) * W) ∧
    ∀ j, BH α T' (fun x ↦ fderiv ℝ (fun x ↦ σ * φ x - σ * (γ x * U0 x) -
        ∑ i, V i x * (σ * β x i - bt i)) x (EuclideanSpace.single j 1))
      ((Mφ + Λ * M₀ + 65536 * (m + 1) ^ 2 * (Λ + 1) * (R + Eb) * W) / R ^ 2)
      ((Mφ + Λ * M₀ + 65536 * (m + 1) ^ 2 * (Λ + 1) * (R + Eb) * W) / R ^ (2 + (α : ℝ))) := by
  have hW : 0 ≤ W := by
    have := mul_nonneg hR.le hU₁; linarith
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.succ_pos m
  have hmN : (m : ℝ) ≤ N := by rw [hN]; push_cast; linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hN2 : N ^ 2 = (m + 1 : ℝ) ^ 2 := by rw [hN]; push_cast; ring
  set Q := Mφ + Λ * M₀ + 65536 * (m + 1) ^ 2 * (Λ + 1) * (R + Eb) * W with hQ
  -- differentiability of the pieces
  have hdφ : ∀ x ∈ T', HasFDerivAt φ (fderiv ℝ φ x) x := fun x hx ↦
    ((hφ1.contDiffAt (hTo.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hdγ : ∀ x ∈ T', HasFDerivAt γ (fderiv ℝ γ x) x := fun x hx ↦
    ((hγ1.contDiffAt (hTo.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hdβ : ∀ i, ∀ x ∈ T', HasFDerivAt (fun y ↦ β y i) (fderiv ℝ (fun y ↦ β y i) x) x :=
    fun i x hx ↦ (((hβ1 i).contDiffAt (hTo.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hderiv : ∀ x ∈ T', HasFDerivAt
      (fun x ↦ σ * φ x - σ * (γ x * U0 x) - ∑ i, V i x * (σ * β x i - bt i))
      (σ • fderiv ℝ φ x - σ • (γ x • U0' x + U0 x • fderiv ℝ γ x) -
        ∑ i, (V i x • (σ • fderiv ℝ (fun y ↦ β y i) x) + (σ * β x i - bt i) • V' i x)) x := by
    intro x hx
    refine (((hdφ x hx).const_mul σ).sub (((hdγ x hx).mul (hU0 x hx)).const_mul σ)).sub ?_
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact (hV i x hx).mul (((hdβ i x hx).const_mul σ).sub_const (bt i)) |>.congr_fderiv
      (by ext; simp)
  have hformula : ∀ x ∈ T', ∀ j, fderiv ℝ (fun x ↦ σ * φ x - σ * (γ x * U0 x) -
      ∑ i, V i x * (σ * β x i - bt i)) x (EuclideanSpace.single j 1) =
      σ * fderiv ℝ φ x (EuclideanSpace.single j 1) -
        σ * (γ x * V j.castSucc x + U0 x * fderiv ℝ γ x (EuclideanSpace.single j 1)) -
        ∑ i, (V i x * (σ * fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)) +
          (σ * β x i - bt i) * Zt j.castSucc i x) := by
    intro x hx j
    rw [(hderiv x hx).fderiv]
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply]
    rw [hU0e x hx j]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hVe i x hx j]
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · -- `C¹`
    have hU0c1 := contDiffOn_one_of_hasFDerivAt hTo hU0 hU0c
    have hVc1 := fun i ↦ contDiffOn_one_of_hasFDerivAt hTo (hV i) (hVc i)
    refine ((contDiffOn_const.mul hφ1).sub (contDiffOn_const.mul (hγ1.mul hU0c1))).sub ?_
    exact ContDiffOn.sum fun i _ ↦ (hVc1 i).mul ((contDiffOn_const.mul (hβ1 i)).sub
      contDiffOn_const)
  · intro x hx
    have h1 : |σ * φ x - σ * (γ x * U0 x) - ∑ i, V i x * (σ * β x i - bt i)| ≤
        Mφ + Λ * M₀ + N * (U₁ * Eb) := by
      have hs : |∑ i, V i x * (σ * β x i - bt i)| ≤ N * (U₁ * Eb) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |V i x * (σ * β x i - bt i)| ≤ ∑ _i : Fin (m + 1), U₁ * Eb :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul]; exact mul_le_mul (hV0 i x hx) (hEb i x hx) (abs_nonneg _) hU₁
          _ = N * (U₁ * Eb) := by simp [hN]
      have h2 : |σ * φ x| ≤ Mφ := by rw [abs_mul, hσ, one_mul]; exact hφ0 x hx
      have h3 : |σ * (γ x * U0 x)| ≤ Λ * M₀ := by
        rw [abs_mul, hσ, one_mul, abs_mul]
        exact mul_le_mul (hγ0 x hx) (hu0 x hx) (abs_nonneg _) hΛ
      have := abs_sub (σ * φ x - σ * (γ x * U0 x)) (∑ i, V i x * (σ * β x i - bt i))
      have := abs_sub (σ * φ x) (σ * (γ x * U0 x))
      linarith
    calc R * |_| ≤ R * (Mφ + Λ * M₀ + N * (U₁ * Eb)) := mul_le_mul_of_nonneg_left h1 hR.le
      _ ≤ Mφ + Λ * M₀ + 4096 * N * Eb * W := by
          have e1 : R * Mφ ≤ Mφ := mul_le_of_le_one_left hMφ hR1
          have e2 : R * (Λ * M₀) ≤ Λ * M₀ := mul_le_of_le_one_left (by positivity) hR1
          have e3 : R * (N * (U₁ * Eb)) ≤ N * Eb * (4096 * W) := by
            have : R * (N * (U₁ * Eb)) = N * Eb * (R * U₁) := by ring
            rw [this]; gcongr
          nlinarith
      _ ≤ Q := by
          rw [hQ, ← hN2]
          refine num_phi hN1 hΛ hR.le hEb0 hW ?_
          have : 0 ≤ (16 * 4096) * N ^ 2 * (Λ + 1) * R * W := by positivity
          have : 0 ≤ N * Eb * W := by positivity
          linarith
  · -- the derivative
    set s₁ := (3 * R) ^ (1 - (α : ℝ)) with hs₁
    set r := R ^ (α : ℝ) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := Real.rpow_le_one hR.le hR1 (by positivity)
    have hs₁r : s₁ * r ≤ 3 * R := by
      have e : s₁ * (3 * R) ^ (α : ℝ) = 3 * R := by
        rw [hs₁, ← Real.rpow_add (by positivity)]; simp
      have hrt : r ≤ (3 * R) ^ (α : ℝ) := by
        rw [hr]; exact Real.rpow_le_rpow hR.le (by linarith) (by positivity)
      calc s₁ * r ≤ s₁ * (3 * R) ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrt (by positivity)
        _ = 3 * R := e
    have hR2α : R ^ (2 + (α : ℝ)) = R ^ 2 * r := by rw [Real.rpow_add hR, Real.rpow_two]
    have hR2 : R ^ 2 ≤ 1 := pow_le_one₀ hR.le hR1
    -- `BH` of the pieces
    have PU0 : BH α T' U0 M₀ (m * U₁ * s₁) :=
      BH.of_lip hα1'.le (by positivity) (by positivity) hu0
        (fun x hx y hy ↦ abs_sub_le_of_hasFDerivAt hTc hU0
          (fun z hz k ↦ by rw [hU0e z hz k]; exact hV0 _ z hz) hx hy) hdiam
    have PV : ∀ i, BH α T' (V i) U₁ (m * U₂ * s₁) := fun i ↦
      BH.of_lip hα1'.le (by positivity) (by positivity) (hV0 i)
        (fun x hx y hy ↦ abs_sub_le_of_hasFDerivAt hTc (hV i)
          (fun z hz k ↦ by rw [hVe i z hz k]; exact hZ0 _ i z hz) hx hy) hdiam
    have Pγ : BH α T' γ Λ (m * Λ * s₁) :=
      BH.of_lip hα1'.le (by positivity) (by positivity) hγ0
        (fun x hx y hy ↦ abs_sub_le_of_hasFDerivAt hTc hdγ
          (fun z hz k ↦ (hγ k).1 z hz) hx hy) hdiam
    have Pβ : ∀ i, BH α T' (fun x ↦ σ * β x i - bt i) Eb (m * Λ * s₁) := fun i ↦
      BH.of_lip hα1'.le (by positivity) (by positivity) (hEb i)
        (fun x hx y hy ↦ by
          rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, hσ, one_mul]
          exact abs_sub_le_of_hasFDerivAt hTc (hdβ i) (fun z hz k ↦ (hβ i k).1 z hz) hx hy)
        hdiam
    have PZ : ∀ k i, BH α T' (Zt k i) U₂ H₂ := fun k i ↦ ⟨hZ0 k i, hZH k i⟩
    have Pall := (((hφ j).const_mul σ).sub ((((hγ j).mul PU0 hΛ).add
      (Pγ.mul (PV j.castSucc) hΛ)).const_mul σ)).sub
      (BH.sum Finset.univ fun i _ ↦ ((PV i).mul ((hβ i j).const_mul σ) hU₁).add
        ((Pβ i).mul (PZ j.castSucc i) hEb0))
    rw [hσ] at Pall
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at Pall
    have Pf := Pall.congr (g := fun x ↦ fderiv ℝ (fun x ↦ σ * φ x - σ * (γ x * U0 x) -
        ∑ i, V i x * (σ * β x i - bt i)) x (EuclideanSpace.single j 1))
      fun x hx ↦ by rw [hformula x hx j]; ring
    rw [← hN] at Pf
    refine Pf.mono ?_ ?_
    · rw [le_div_iff₀ (by positivity), hQ, ← hN2]
      exact num_phi hN1 hΛ hR.le hEb0 hW (phi_num_B hN1 hmN hm0 hΛ hR hR1 hR2 hMφ hM₀ hEb0 hW
        hU₁ hU₂ hH₂ hP1 hP2)
    · rw [le_div_iff₀ (by positivity), hR2α, hQ, ← hN2]
      exact num_phi hN1 hΛ hR.le hEb0 hW (phi_num_H hN1 hmN hm0 hΛ hR hR1 hR2 hMφ hM₀ hEb0 hW
        hU₁ hU₂ hH₂ hP1 hP2 hr0 hr1 (by positivity) hs₁r (by rw [← hR2α]; exact hHW))

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
