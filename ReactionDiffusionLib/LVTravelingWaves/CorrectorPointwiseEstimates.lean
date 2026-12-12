/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.CorrectorWeightedBounds
public import ReactionDiffusionLib.LVTravelingWaves.CorrectorSolutionOperators

/-!
# Pointwise estimates for the corrector fixed-point map

* `weightQ_le_exp`: `ω_Q ≤ C e^{−μ s}` for some `μ > 0`;
* `rest1_le`, `rest2_le`: the coupling terms `k₁₂ q + k₁₁ p` and `k₂₂ q + k₂₁ p`, for
  `|p| ≤ A ω_P`, `|q| ≤ B M ω_Q`, in the forms accepted by `correctorSolP_bound` and
  `correctorSolQ_bound`;
* `boundP_exp`: the fast `S_P` bound with weight `e^{−λξ}` instead of `ω_P`;
* `correctorSolP_le_neg`: `S_P[h] ≤ −κ₀ (ξ − X − (Λ−λ)⁻¹) e^{−λξ}/(Λ−λ)` when `h ≤ −κ₀ e^{−λs}`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set MeasureTheory Real

private theorem nuStar_le_min {lam γ s : ℝ} (hs : 0 ≤ s) :
    nuStar lam γ s ≤ (1 + s) * exp (-(min lam γ * s)) := by
  rcases lt_trichotomy lam γ with hl | hl | hl
  · rw [nuStar_of_lt hl, min_eq_left hl.le]
    nlinarith [exp_pos (-(lam * s))]
  · subst hl; rw [nuStar_self, min_self]
  · rw [nuStar_of_gt hl, min_eq_right hl.le]
    nlinarith [exp_pos (-(γ * s))]

/-- `ω_Q ≤ C e^{−μ s}` on `[0, ∞)`. -/
theorem weightQ_le_exp {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) :
    ∃ C μ, 0 ≤ C ∧ 0 < μ ∧ ∀ s, 0 ≤ s → weightQ lam γ s ≤ C * exp (-(μ * s)) := by
  have hm : 0 < min lam γ := lt_min hlam hγ
  refine ⟨(2 : ℕ).factorial * (2 / min lam γ) ^ 2 * exp (min lam γ / 2), min lam γ / 2,
    by positivity, by positivity, fun s hs => ?_⟩
  have h1 := pow_mul_exp_neg_le 2 hm (by linarith : (-1 : ℝ) ≤ s)
  have h2 := nuStar_le_min (lam := lam) (γ := γ) hs
  unfold weightQ
  calc (1 + s) * nuStar lam γ s ≤ (1 + s) * ((1 + s) * exp (-(min lam γ * s))) := by
        gcongr
    _ = (1 + s) ^ 2 * exp (-(min lam γ * s)) := by ring
    _ ≤ _ := h1

/-- The `P`-equation coupling `k₁₂ q + k₁₁ p`. -/
theorem rest1_le {lam γ θ K Cω μ δ M A B s a b k₁₁ k₁₂ : ℝ}
    (hs : 0 ≤ s) (hK : 0 ≤ K) (hCω : 0 ≤ Cω) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : 0 < θ) (hδμ : δ ≤ μ) (hδθ : δ ≤ θ / 2)
    (hω : weightQ lam γ s ≤ Cω * exp (-(μ * s)))
    (h11 : |k₁₁| ≤ K * exp (-(θ * s))) (h12 : |k₁₂| ≤ K * exp (-(lam * s)))
    (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |k₁₂ * (M * weightQ lam γ s * b) + k₁₁ * (weightP lam s * a)| ≤
      (K * Cω * M * B + K * ((1 : ℕ).factorial * (2 / θ) ^ 1 * exp (θ / 2)) * A) *
        exp (-((lam + δ) * s)) := by
  have hω0 : 0 ≤ weightQ lam γ s := (weightQ_pos hs).le
  have hP0 : 0 ≤ weightP lam s := (weightP_pos hs).le
  set cθ := (1 : ℕ).factorial * (2 / θ) ^ 1 * exp (θ / 2)
  have hcθ0 : 0 ≤ cθ := by positivity
  have hcθ := pow_mul_exp_neg_le 1 hθ (by linarith : (-1 : ℝ) ≤ s)
  have e1 : |k₁₂ * (M * weightQ lam γ s * b)| ≤ K * Cω * M * B * exp (-((lam + δ) * s)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hM, abs_of_nonneg hω0]
    calc |k₁₂| * (M * weightQ lam γ s * |b|)
        ≤ (K * exp (-(lam * s))) * (M * (Cω * exp (-(μ * s))) * B) := by gcongr
      _ = K * Cω * M * B * (exp (-(lam * s)) * exp (-(μ * s))) := by ring
      _ ≤ K * Cω * M * B * exp (-((lam + δ) * s)) := by
        gcongr
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  have e2 : |k₁₁ * (weightP lam s * a)| ≤ K * cθ * A * exp (-((lam + δ) * s)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    calc |k₁₁| * (weightP lam s * |a|)
        ≤ (K * exp (-(θ * s))) * (weightP lam s * A) := by gcongr
      _ = K * A * ((1 + s) ^ 1 * exp (-(θ * s))) * exp (-(lam * s)) := by unfold weightP; ring
      _ ≤ K * A * (cθ * exp (-(θ / 2 * s))) * exp (-(lam * s)) := by gcongr
      _ = K * cθ * A * (exp (-(θ / 2 * s)) * exp (-(lam * s))) := by ring
      _ ≤ K * cθ * A * exp (-((lam + δ) * s)) := by
        gcongr
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  calc _ ≤ |k₁₂ * (M * weightQ lam γ s * b)| + |k₁₁ * (weightP lam s * a)| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The `Q`-equation coupling `k₂₂ q + k₂₁ p`. -/
theorem rest2_le {lam γ θ K M A B s a b k₂₁ k₂₂ : ℝ}
    (hs : 0 ≤ s) (hM : 0 ≤ M)
    (h21 : |k₂₁| ≤ K) (h22 : |k₂₂| ≤ K * exp (-(θ * s))) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |k₂₂ * (M * weightQ lam γ s * b) + k₂₁ * (weightP lam s * a)| ≤
      K * A * ((1 + s) * exp (-(lam * s))) + K * M * B * (exp (-(θ * s)) * weightQ lam γ s) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans h21
  have hω0 : 0 ≤ weightQ lam γ s := (weightQ_pos hs).le
  have hP0 : 0 ≤ weightP lam s := (weightP_pos hs).le
  have e1 : |k₂₂ * (M * weightQ lam γ s * b)| ≤ K * M * B * (exp (-(θ * s)) * weightQ lam γ s) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hM, abs_of_nonneg hω0]
    calc |k₂₂| * (M * weightQ lam γ s * |b|)
        ≤ (K * exp (-(θ * s))) * (M * weightQ lam γ s * B) := by gcongr
      _ = _ := by ring
  have e2 : |k₂₁ * (weightP lam s * a)| ≤ K * A * ((1 + s) * exp (-(lam * s))) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    calc |k₂₁| * (weightP lam s * |a|) ≤ K * (weightP lam s * A) := by gcongr
      _ = _ := by unfold weightP; ring
  calc _ ≤ |k₂₂ * (M * weightQ lam γ s * b)| + |k₂₁ * (weightP lam s * a)| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The fast `S_P` bound with weight `e^{−λξ}`. -/
theorem boundP_exp {lam Lam δ ξ₀ ξ H : ℝ} {h : ℝ → ℝ} (hδ : 0 < δ)
    (hδΛ : lam + δ < Lam) (hH : 0 ≤ H) (h₀ : 0 ≤ ξ₀) (hξ : ξ₀ ≤ ξ) (hh : Continuous h)
    (hb : ∀ s, ξ₀ ≤ s → |h s| ≤ H * exp (-((lam + δ) * s))) :
    |halfLineConv lam ξ₀ h ξ| + |halfLineConv Lam ξ₀ h ξ| ≤
      H * (exp (δ / 2) * (2 / δ) + 1 / (Lam - (lam + δ))) * exp (-(lam * ξ)) := by
  have hgt : lam < lam + δ := by linarith
  have h1 := abs_expConv_le_of_gt (k := 0) (m := lam) hgt hH h₀ hξ hh fun s hs => by
    simpa using hb s hs.1
  have h2 := abs_expConv_le_of_lt (k := 0) (m := Lam) hδΛ hH h₀ hξ hh fun s hs => by
    simpa using hb s hs.1
  have hσ : lam + δ - lam = δ := by ring
  rw [hσ] at h1
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul, mul_one] at h1 h2
  change |halfLineConv lam ξ₀ h ξ| ≤ _ at h1
  change |halfLineConv Lam ξ₀ h ξ| ≤ _ at h2
  have hk : 0 < Lam - (lam + δ) := by linarith
  have hE0 : exp (-(δ / 2 * ξ₀)) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
  have hsplit : exp (-((lam + δ) * ξ)) ≤ exp (-(lam * ξ)) := exp_le_exp.2 (by nlinarith)
  have hc : 0 ≤ H * (exp (δ / 2) * (2 / δ)) * exp (-(lam * ξ)) := by positivity
  have h1' : |halfLineConv lam ξ₀ h ξ| ≤ H * (exp (δ / 2) * (2 / δ)) * exp (-(lam * ξ)) := by
    calc _ ≤ _ := h1
      _ = H * (exp (δ / 2) * (2 / δ)) * exp (-(lam * ξ)) * exp (-(δ / 2 * ξ₀)) := by ring
      _ ≤ H * (exp (δ / 2) * (2 / δ)) * exp (-(lam * ξ)) * 1 := by gcongr
      _ = _ := by ring
  have h2' : |halfLineConv Lam ξ₀ h ξ| ≤ H / (Lam - (lam + δ)) * exp (-(lam * ξ)) := by
    calc _ ≤ _ := h2
      _ = H / (Lam - (lam + δ)) * exp (-((lam + δ) * ξ)) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ H * (exp (δ / 2) * (2 / δ)) * exp (-(lam * ξ)) +
        H / (Lam - (lam + δ)) * exp (-(lam * ξ)) := add_le_add h1' h2'
    _ = _ := by ring

/-- **(H3).** `S_P[h] ≤ −κ₀ (ξ − X − (Λ−λ)⁻¹) e^{−λξ}/(Λ−λ)` when `h ≤ −κ₀ e^{−λs}`. -/
theorem correctorSolP_le_neg {lam Lam X ξ κ₀ : ℝ} {h : ℝ → ℝ} (hLam : lam < Lam) (hκ : 0 ≤ κ₀)
    (hX : 0 ≤ X) (hξ : X ≤ ξ) (hh : Continuous h)
    (hneg : ∀ s, X ≤ s → h s ≤ -(κ₀ * exp (-(lam * s)))) :
    correctorSolP lam Lam X h ξ ≤ -(κ₀ * ((ξ - X) - 1 / (Lam - lam)) * exp (-(lam * ξ))) /
    (Lam - lam) := by
  have hk : 0 < Lam - lam := by linarith
  set e : ℝ → ℝ := fun s => exp (-(lam * s))
  have hce : Continuous e := by fun_prop
  set g : ℝ → ℝ := fun s => -(κ₀ * e s)
  have hcg : Continuous g := by fun_prop
  -- `S_P[h − g] ≤ 0`
  have hdiff : halfLineConv lam X (fun s => h s - g s) ξ - halfLineConv Lam X
      (fun s => h s - g s) ξ ≤ 0 := by
    unfold halfLineConv
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s => exp (-(lam * (ξ - s))) * (h s - g s))
        |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => exp (-(Lam * (ξ - s))) * (h s - g s))
        |>.intervalIntegrable _ _)]
    have := intervalIntegral.integral_mono_on hξ
      ((by fun_prop : Continuous fun s =>
        exp (-(lam * (ξ - s))) * (h s - g s) - exp (-(Lam * (ξ - s))) * (h s - g s))
        |>.intervalIntegrable _ _)
      ((continuous_const (y := (0 : ℝ))).intervalIntegrable (μ := volume) _ _)
      (fun s hs => by
        have hk1 : exp (-(Lam * (ξ - s))) ≤ exp (-(lam * (ξ - s))) :=
          exp_le_exp.2 (by nlinarith [hs.2])
        have hu : h s - g s ≤ 0 := by simp only [g, e]; linarith [hneg s hs.1]
        linarith [mul_le_mul_of_nonpos_right hk1 hu])
    simpa using this
  have hsub := correctorSolP_sub (lam := lam) (Lam := Lam) (X := X) hh hcg ξ
  have hSPd : correctorSolP lam Lam X (fun s => h s - g s) ξ ≤ 0 := by
    unfold correctorSolP; exact div_nonpos_of_nonpos_of_nonneg hdiff hk.le
  -- `S_P[g]` explicitly
  have hIl : halfLineConv lam X e ξ = (ξ - X) * exp (-(lam * ξ)) := by
    unfold halfLineConv
    have : ∀ s, exp (-(lam * (ξ - s))) * e s = exp (-(lam * ξ)) := by
      intro s; simp only [e]; rw [← exp_add]; ring_nf
    simp_rw [this]
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hIL : halfLineConv Lam X e ξ ≤ exp (-(lam * ξ)) / (Lam - lam) := by
    have := abs_expConv_le_of_lt (k := 0) (m := Lam) (σ := lam) (H := 1) hLam zero_le_one hX hξ hce
      fun s _ => by simp [e, abs_of_pos (exp_pos _)]
    simp only [pow_zero, mul_one, one_mul] at this
    exact (le_abs_self _).trans this
  have hIL0 : 0 ≤ halfLineConv Lam X e ξ := by
    unfold halfLineConv
    exact intervalIntegral.integral_nonneg hξ fun s _ => by positivity
  have hSPg : correctorSolP lam Lam X g ξ = -κ₀ * correctorSolP lam Lam X e ξ := by
    unfold correctorSolP
    have h1 := halfLineConv_const_mul (m := lam) (ξ₀ := X) (-κ₀) e ξ
    have h2 := halfLineConv_const_mul (m := Lam) (ξ₀ := X) (-κ₀) e ξ
    have hg : g = fun s => -κ₀ * e s := by funext s; simp only [g]; ring
    rw [hg, h1, h2]; ring
  have hSPe : (ξ - X - 1 / (Lam - lam)) * exp (-(lam * ξ)) / (Lam - lam) ≤
      correctorSolP lam Lam X e ξ := by
    unfold correctorSolP
    rw [hIl]
    apply div_le_div_of_nonneg_right _ hk.le
    have : 1 / (Lam - lam) * exp (-(lam * ξ)) = exp (-(lam * ξ)) / (Lam - lam) := by ring
    nlinarith
  have : correctorSolP lam Lam X h ξ = correctorSolP lam Lam X (fun s => h s - g s) ξ +
      correctorSolP lam Lam X g ξ := by
    rw [hsub]; ring
  rw [this, hSPg]
  have h3 : -κ₀ * correctorSolP lam Lam X e ξ ≤
      -κ₀ * ((ξ - X - 1 / (Lam - lam)) * exp (-(lam * ξ)) / (Lam - lam)) :=
    mul_le_mul_of_nonpos_left hSPe (by linarith)
  have h4 : -κ₀ * ((ξ - X - 1 / (Lam - lam)) * exp (-(lam * ξ)) / (Lam - lam)) =
      -(κ₀ * (ξ - X - 1 / (Lam - lam)) * exp (-(lam * ξ))) / (Lam - lam) := by ring
  linarith

end ReactionDiffusionLib.LV
