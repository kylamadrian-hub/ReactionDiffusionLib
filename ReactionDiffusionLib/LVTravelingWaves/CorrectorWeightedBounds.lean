/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.HalfLineConvOperators
public import ReactionDiffusionLib.Foundations.LinearODETools.HalfLineExpConvBounds
public import ReactionDiffusionLib.LVTravelingWaves.TailBoundsV

/-!
# Weighted bounds for the corrector operators

With `ω_P(ξ) = (1+ξ) e^{−λξ}` and `ω_Q(ξ) = (1+ξ) ν_*(ξ)` we bound, for `0 ≤ ξ₀ ≤ ξ`,

* `|I_λ h| + |I_Λ h|` when `|h| ≤ H₁ e^{−λs} + H₂ e^{−(λ+δ)s}` (`correctorSolP_bound`);
* `|I_γ h| + |T_ρ h|` when `|h| ≤ H₁ (1+s) e^{−λs} + H₂ ν_* + H₃ e^{−δs} ω_Q`
  (`correctorSolQ_bound`).

The `H₂` term in `correctorSolP_bound` and the `H₃` term in `correctorSolQ_bound` come with a factor
`e^{−εξ₀}`, which makes the fixed-point map of `CorrectorContraction` a contraction for large `ξ₀`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set MeasureTheory Real

/-- The weight of `P`: `(1+ξ) e^{−λξ}`. -/
@[expose] noncomputable def weightP (lam ξ : ℝ) : ℝ := (1 + ξ) * exp (-(lam * ξ))

/-- The weight of `Q`: `(1+ξ) ν_*(ξ)`. -/
@[expose] noncomputable def weightQ (lam γ ξ : ℝ) : ℝ := (1 + ξ) * nuStar lam γ ξ

private theorem continuous_nuStar (lam γ : ℝ) : Continuous (nuStar lam γ) := by
  unfold nuStar
  split_ifs <;> fun_prop

theorem nuStar_nonneg {lam γ x : ℝ} (hx : 0 ≤ x) : 0 ≤ nuStar lam γ x := by
  unfold nuStar
  split_ifs <;> positivity

theorem exp_le_nuStar {lam γ x : ℝ} (hx : 0 ≤ x) : exp (-(lam * x)) ≤ nuStar lam γ x := by
  unfold nuStar
  split_ifs with h1 h2
  · exact le_rfl
  · nlinarith [exp_pos (-(lam * x))]
  · exact exp_le_exp.2 (by nlinarith [not_lt.1 h1])

theorem nuStar_le_weightQ {lam γ x : ℝ} (hx : 0 ≤ x) : nuStar lam γ x ≤ weightQ lam γ x := by
  unfold weightQ
  nlinarith [nuStar_nonneg (lam := lam) (γ := γ) hx]

private theorem exp_le_omP {lam x : ℝ} (hx : 0 ≤ x) : exp (-(lam * x)) ≤ weightP lam x := by
  unfold weightP
  nlinarith [exp_pos (-(lam * x))]

theorem weightP_pos {lam x : ℝ} (hx : 0 ≤ x) : 0 < weightP lam x := by
  unfold weightP; positivity

theorem weightQ_pos {lam γ x : ℝ} (hx : 0 ≤ x) : 0 < weightQ lam γ x := by
  unfold weightQ
  have : 0 < nuStar lam γ x := lt_of_lt_of_le (exp_pos _) (exp_le_nuStar hx)
  positivity

private theorem exp_mul_le_omQ {lam γ x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * exp (-(lam * x)) ≤ weightQ lam γ x := by
  unfold weightQ
  exact mul_le_mul_of_nonneg_left (exp_le_nuStar hx) (by linarith)

/-- `e^{−a x}` is at most `e^{−a ξ₀}` for `0 ≤ a`, `ξ₀ ≤ x`. -/
private theorem exp_neg_le_of_le {a ξ₀ x : ℝ} (ha : 0 ≤ a) (hx : ξ₀ ≤ x) :
    exp (-(a * x)) ≤ exp (-(a * ξ₀)) :=
  exp_le_exp.2 (by nlinarith)

/-! ### The `P` side -/

private theorem boundP_main {lam Lam ξ₀ ξ H : ℝ} {h : ℝ → ℝ} (hLam : lam < Lam) (hH : 0 ≤ H)
    (h₀ : 0 ≤ ξ₀) (hξ : ξ₀ ≤ ξ) (hh : Continuous h)
    (hb : ∀ s, ξ₀ ≤ s → |h s| ≤ H * exp (-(lam * s))) :
    |halfLineConv lam ξ₀ h ξ| + |halfLineConv Lam ξ₀ h ξ| ≤ H * (1 +
    1 / (Lam - lam)) * weightP lam ξ := by
  have h1 : |halfLineConv lam ξ₀ h ξ| ≤ H * ((1 + ξ) ^ (0 + 1) / ((0 : ℕ) + 1)) *
      exp (-(lam * ξ)) :=
    abs_expConv_le_of_eq (k := 0) hH h₀ hξ hh fun s hs => by simpa using hb s hs.1
  have h2 : |halfLineConv Lam ξ₀ h ξ| ≤ H * (1 + ξ) ^ 0 * exp (-(lam * ξ)) / (Lam - lam) :=
    abs_expConv_le_of_lt (k := 0) hLam hH h₀ hξ hh fun s hs => by simpa using hb s hs.1
  simp only [zero_add, pow_one, Nat.cast_zero, div_one, pow_zero, mul_one] at h1 h2
  have hk : 0 < Lam - lam := by linarith
  have hE := (exp_pos (-(lam * ξ))).le
  have h3 : H * exp (-(lam * ξ)) / (Lam - lam) ≤ H / (Lam - lam) * ((1 + ξ) * exp (-(lam * ξ)))
      := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk]
    nlinarith [mul_nonneg hH hE]
  unfold weightP
  have e : H * (1 + 1 / (Lam - lam)) * ((1 + ξ) * exp (-(lam * ξ))) =
      H * (1 + ξ) * exp (-(lam * ξ)) + H / (Lam - lam) * ((1 + ξ) * exp (-(lam * ξ))) := by
    field_simp
  rw [e]
  linarith

private theorem boundP_fast {lam Lam δ ξ₀ ξ H : ℝ} {h : ℝ → ℝ} (hδ : 0 < δ)
    (hδΛ : lam + δ < Lam) (hH : 0 ≤ H) (h₀ : 0 ≤ ξ₀) (hξ : ξ₀ ≤ ξ) (hh : Continuous h)
    (hb : ∀ s, ξ₀ ≤ s → |h s| ≤ H * exp (-((lam + δ) * s))) :
    |halfLineConv lam ξ₀ h ξ| + |halfLineConv Lam ξ₀ h ξ| ≤
      H * (exp (δ / 2) * (2 / δ) + 1 / (Lam - (lam + δ))) * exp (-(δ / 2 * ξ₀)) *
        weightP lam ξ := by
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
  have hE := (exp_pos (-(lam * ξ))).le
  have hE0 := (exp_pos (-(δ / 2 * ξ₀))).le
  have hsplit : exp (-((lam + δ) * ξ)) ≤ exp (-(δ / 2 * ξ₀)) * exp (-(lam * ξ)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
  have hω := exp_le_omP (lam := lam) (le_trans h₀ hξ)
  have hA : 0 ≤ H * (exp (δ / 2) * (2 / δ)) * exp (-(δ / 2 * ξ₀)) := by positivity
  have hB : 0 ≤ H / (Lam - (lam + δ)) * exp (-(δ / 2 * ξ₀)) := by positivity
  calc |halfLineConv lam ξ₀ h ξ| + |halfLineConv Lam ξ₀ h ξ|
      ≤ H * (exp (δ / 2) * (2 / δ)) * exp (-(δ / 2 * ξ₀)) * exp (-(lam * ξ)) +
          H / (Lam - (lam + δ)) * exp (-(δ / 2 * ξ₀)) * exp (-(lam * ξ)) := by
        have h2' : H * exp (-((lam + δ) * ξ)) / (Lam - (lam + δ)) ≤
            H / (Lam - (lam + δ)) * exp (-(δ / 2 * ξ₀)) * exp (-(lam * ξ)) := by
          rw [mul_div_right_comm, mul_assoc]
          exact mul_le_mul_of_nonneg_left hsplit (by positivity)
        have h1' : H * (exp (δ / 2) * (2 / δ) * exp (-(δ / 2 * ξ₀))) * exp (-(lam * ξ)) =
            H * (exp (δ / 2) * (2 / δ)) * exp (-(δ / 2 * ξ₀)) * exp (-(lam * ξ)) := by ring
        linarith
    _ ≤ H * (exp (δ / 2) * (2 / δ)) * exp (-(δ / 2 * ξ₀)) * weightP lam ξ +
          H / (Lam - (lam + δ)) * exp (-(δ / 2 * ξ₀)) * weightP lam ξ := by
        gcongr
    _ = _ := by ring

/-- **The `P` bound.** -/
theorem correctorSolP_bound {lam Lam δ : ℝ} (hLam : lam < Lam) (hδ : 0 < δ) (hδΛ : lam + δ < Lam) :
    ∃ C ε, 0 ≤ C ∧ 0 < ε ∧ ∀ (ξ₀ ξ H₁ H₂ : ℝ) (h : ℝ → ℝ), 0 ≤ ξ₀ → ξ₀ ≤ ξ → 0 ≤ H₁ →
      0 ≤ H₂ → Continuous h →
      (∀ s, ξ₀ ≤ s → |h s| ≤ H₁ * exp (-(lam * s)) + H₂ * exp (-((lam + δ) * s))) →
      |halfLineConv lam ξ₀ h ξ| + |halfLineConv Lam ξ₀ h ξ| ≤
        C * (H₁ + H₂ * exp (-(ε * ξ₀))) * weightP lam ξ := by
  set C₁ := 1 + 1 / (Lam - lam)
  set C₂ := exp (δ / 2) * (2 / δ) + 1 / (Lam - (lam + δ))
  have hk : 0 < Lam - lam := by linarith
  have hk' : 0 < Lam - (lam + δ) := by linarith
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, δ / 2, by positivity, by positivity, ?_⟩
  intro ξ₀ ξ H₁ H₂ h h₀ hξ hH₁ hH₂ hh hb
  set e₁ : ℝ → ℝ := fun s => exp (-(lam * s))
  set e₂ : ℝ → ℝ := fun s => exp (-((lam + δ) * s))
  have hc₁ : Continuous e₁ := by fun_prop
  have hc₂ : Continuous e₂ := by fun_prop
  have hB : Continuous fun s => H₁ * e₁ s + H₂ * e₂ s := by fun_prop
  have hsplit : ∀ m, halfLineConv m ξ₀ (fun s => H₁ * e₁ s + H₂ * e₂ s) ξ =
      H₁ * halfLineConv m ξ₀ e₁ ξ + H₂ * halfLineConv m ξ₀ e₂ ξ := by
    intro m
    have := halfLineConv_add (m := m) (ξ₀ := ξ₀) (h₁ := fun s => H₁ * e₁ s)
        (h₂ := fun s => H₂ * e₂ s)
      (by fun_prop) (by fun_prop) ξ
    beta_reduce at this
    rw [this, halfLineConv_const_mul, halfLineConv_const_mul]
  have hle : ∀ m, |halfLineConv m ξ₀ h ξ| ≤ H₁ * |halfLineConv m ξ₀ e₁ ξ| + H₂ *
      |halfLineConv m ξ₀ e₂ ξ| := by
    intro m
    refine (abs_halfLineConv_le hξ hB fun s hs _ => hb s hs).trans ?_
    rw [hsplit]
    gcongr <;> exact le_abs_self _
  have hP1 := boundP_main (h := e₁) hLam zero_le_one h₀ hξ hc₁ fun s _ => by
    simp [e₁, abs_of_pos (exp_pos _)]
  have hP2 := boundP_fast (h := e₂) (Lam := Lam) hδ hδΛ zero_le_one h₀ hξ hc₂ fun s _ => by
    simp [e₂, abs_of_pos (exp_pos _)]
  have hω := (weightP_pos (lam := lam) (le_trans h₀ hξ)).le
  have hE := (exp_pos (-(δ / 2 * ξ₀))).le
  have hm1 := hle lam
  have hm2 := hle Lam
  have hfin : H₁ * (|halfLineConv lam ξ₀ e₁ ξ| + |halfLineConv Lam ξ₀ e₁ ξ|) +
      H₂ * (|halfLineConv lam ξ₀ e₂ ξ| + |halfLineConv Lam ξ₀ e₂ ξ|) ≤
      H₁ * (1 * C₁ * weightP lam ξ) + H₂ * (1 * C₂ * exp (-(δ / 2 * ξ₀)) * weightP lam ξ) := by
    gcongr
  calc |halfLineConv lam ξ₀ h ξ| + |halfLineConv Lam ξ₀ h ξ|
      ≤ H₁ * C₁ * weightP lam ξ + H₂ * C₂ * exp (-(δ / 2 * ξ₀)) * weightP lam ξ := by nlinarith
    _ ≤ (C₁ + C₂) * (H₁ + H₂ * exp (-(δ / 2 * ξ₀))) * weightP lam ξ := by
        have : 0 ≤ H₁ * C₂ * weightP lam ξ := by positivity
        have : 0 ≤ H₂ * exp (-(δ / 2 * ξ₀)) * C₁ * weightP lam ξ := by positivity
        nlinarith

/-! ### The `Q` side -/

theorem nuStar_of_lt {lam γ x : ℝ} (h : lam < γ) : nuStar lam γ x = exp (-(lam * x)) := by
  simp [nuStar, h]

theorem nuStar_self {lam x : ℝ} : nuStar lam lam x = (1 + x) * exp (-(lam * x)) := by
  simp [nuStar]

theorem nuStar_of_gt {lam γ x : ℝ} (h : γ < lam) : nuStar lam γ x = exp (-(γ * x)) := by
  simp [nuStar, not_lt.2 h.le, h.ne']

/-- The tail bound for one piece `|b| ≤ (1+s)^k e^{−σ s}`, with `(1+ξ)^k e^{−σξ} ≤ A ω_Q`. -/
private theorem tail_piece {lam γ ρ σ ξ A : ℝ} {k : ℕ} {b : ℝ → ℝ} (hσρ : 0 < σ + ρ) (hξ : 0 ≤ ξ)
    (hc : Continuous b) (hb : ∀ s, ξ ≤ s → |b s| ≤ 1 * (1 + s) ^ k * exp (-(σ * s)))
    (hA : (1 + ξ) ^ k * exp (-(σ * ξ)) ≤ A * weightQ lam γ ξ) :
    IntegrableOn (fun s => exp (ρ * (ξ - s)) * b s) (Ioi ξ) ∧
      |tailConv ρ b ξ| ≤ ((k.factorial * (2 / (σ + ρ)) ^ k * exp ((σ + ρ) / 2)) * (2 / (σ + ρ))) *
        A * weightQ lam γ ξ := by
  obtain ⟨hi, hT⟩ := abs_expTail_le (ρ := ρ) (σ := σ) (H := 1) (k := k) hσρ zero_le_one hξ hc hb
  refine ⟨hi, ?_⟩
  have hC : 0 ≤ (k.factorial * (2 / (σ + ρ)) ^ k * exp ((σ + ρ) / 2)) * (2 / (σ + ρ)) := by
    positivity
  calc |tailConv ρ b ξ| ≤ _ := hT
    _ = ((k.factorial * (2 / (σ + ρ)) ^ k * exp ((σ + ρ) / 2)) * (2 / (σ + ρ))) *
          ((1 + ξ) ^ k * exp (-(σ * ξ))) := by ring
    _ ≤ ((k.factorial * (2 / (σ + ρ)) ^ k * exp ((σ + ρ) / 2)) * (2 / (σ + ρ))) *
          (A * weightQ lam γ ξ) := mul_le_mul_of_nonneg_left hA hC
    _ = _ := by ring

/-- Piece `(1+s) e^{−λs}`. -/
private theorem pieceQ1 {lam γ ρ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hρ : 0 < ρ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ₀ ξ, 0 ≤ ξ₀ → ξ₀ ≤ ξ →
      IntegrableOn (fun s => exp (ρ * (ξ - s)) * ((1 + s) * exp (-(lam * s)))) (Ioi ξ) ∧
      |halfLineConv γ ξ₀ (fun s => (1 + s) * exp (-(lam * s))) ξ| +
        |tailConv ρ (fun s => (1 + s) * exp (-(lam * s))) ξ| ≤ C * weightQ lam γ ξ := by
  set b : ℝ → ℝ := fun s => (1 + s) * exp (-(lam * s))
  have hc : Continuous b := by fun_prop
  have hbb : ∀ s, 0 ≤ s → |b s| ≤ 1 * (1 + s) ^ 1 * exp (-(lam * s)) := by
    intro s hs
    rw [pow_one, one_mul, abs_of_nonneg (mul_nonneg (by linarith) (exp_pos _).le)]
  set Ct := ((1 : ℕ).factorial * (2 / (lam + ρ)) ^ 1 * exp ((lam + ρ) / 2)) * (2 / (lam + ρ))
  have hCt : 0 ≤ Ct := by positivity
  have htail : ∀ ξ₀ ξ, 0 ≤ ξ₀ → ξ₀ ≤ ξ →
      IntegrableOn (fun s => exp (ρ * (ξ - s)) * b s) (Ioi ξ) ∧
        |tailConv ρ b ξ| ≤ Ct * 1 * weightQ lam γ ξ := by
    intro ξ₀ ξ h₀ hξ
    exact tail_piece (by linarith) (le_trans h₀ hξ) hc
      (fun s hs => hbb s (by linarith)) (by simpa using exp_mul_le_omQ (le_trans h₀ hξ))
  rcases lt_trichotomy lam γ with hl | hl | hl
  · refine ⟨1 / (γ - lam) + Ct, by have := sub_pos.2 hl; positivity, ?_⟩
    intro ξ₀ ξ h₀ hξ
    obtain ⟨hi, hT⟩ := htail ξ₀ ξ h₀ hξ
    refine ⟨hi, ?_⟩
    have hI : |halfLineConv γ ξ₀ b ξ| ≤ 1 * (1 + ξ) ^ 1 * exp (-(lam * ξ)) / (γ - lam) :=
      abs_expConv_le_of_lt hl zero_le_one h₀ hξ hc fun s hs => hbb s (by linarith [hs.1])
    have hω : weightQ lam γ ξ = (1 + ξ) * exp (-(lam * ξ)) := by rw [weightQ, nuStar_of_lt hl]
    have hI' : |halfLineConv γ ξ₀ b ξ| ≤ 1 / (γ - lam) * weightQ lam γ ξ := by
      rw [hω]; calc _ ≤ _ := hI
        _ = _ := by ring
    rw [add_mul]; linarith
  · subst hl
    refine ⟨1 / 2 + Ct, by positivity, ?_⟩
    intro ξ₀ ξ h₀ hξ
    obtain ⟨hi, hT⟩ := htail ξ₀ ξ h₀ hξ
    refine ⟨hi, ?_⟩
    have hI : |halfLineConv lam ξ₀ b ξ| ≤
        1 * ((1 + ξ) ^ (1 + 1) / ((1 : ℕ) + 1)) * exp (-(lam * ξ)) :=
      abs_expConv_le_of_eq zero_le_one h₀ hξ hc fun s hs => hbb s (by linarith [hs.1])
    have hI' : |halfLineConv lam ξ₀ b ξ| ≤ 1 / 2 * weightQ lam lam ξ := by
      rw [weightQ, nuStar_self]
      calc _ ≤ _ := hI
        _ = _ := by push_cast; ring
    rw [add_mul]; linarith
  · set Cg := ((1 : ℕ).factorial * (2 / (lam - γ)) ^ 1 * exp ((lam - γ) / 2)) * (2 / (lam - γ))
    have hCg : 0 ≤ Cg := by have := sub_pos.2 hl; positivity
    refine ⟨Cg + Ct, by positivity, ?_⟩
    intro ξ₀ ξ h₀ hξ
    obtain ⟨hi, hT⟩ := htail ξ₀ ξ h₀ hξ
    refine ⟨hi, ?_⟩
    have hI : |halfLineConv γ ξ₀ b ξ| ≤ 1 * (Cg * exp (-((lam - γ) / 2 * ξ₀))) * exp (-(γ * ξ)) :=
      abs_expConv_le_of_gt hl zero_le_one h₀ hξ hc fun s hs => hbb s (by linarith [hs.1])
    have h1 : exp (-((lam - γ) / 2 * ξ₀)) ≤ 1 := by
      rw [exp_le_one_iff]; have := sub_pos.2 hl; nlinarith
    have h2 : exp (-(γ * ξ)) ≤ weightQ lam γ ξ := by
      rw [← nuStar_of_gt hl]; exact nuStar_le_weightQ (le_trans h₀ hξ)
    have hI' : |halfLineConv γ ξ₀ b ξ| ≤ Cg * weightQ lam γ ξ := by
      calc _ ≤ _ := hI
        _ ≤ 1 * (Cg * 1) * weightQ lam γ ξ := by gcongr
        _ = _ := by ring
    rw [add_mul]; linarith

/-- Piece `ν_*`. -/
private theorem pieceQ2 {lam γ ρ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hρ : 0 < ρ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ₀ ξ, 0 ≤ ξ₀ → ξ₀ ≤ ξ →
      IntegrableOn (fun s => exp (ρ * (ξ - s)) * nuStar lam γ s) (Ioi ξ) ∧
      |halfLineConv γ ξ₀ (nuStar lam γ) ξ| + |tailConv ρ (nuStar lam
          γ) ξ| ≤ C * weightQ lam γ ξ := by
  have hc := continuous_nuStar lam γ
  rcases lt_trichotomy lam γ with hl | hl | hl
  · have hbb : ∀ s, 0 ≤ s → |nuStar lam γ s| ≤ 1 * (1 + s) ^ 0 * exp (-(lam * s)) := by
      intro s _; rw [nuStar_of_lt hl, abs_of_pos (exp_pos _)]; simp
    set Ct := ((0 : ℕ).factorial * (2 / (lam + ρ)) ^ 0 * exp ((lam + ρ) / 2)) * (2 / (lam + ρ))
    have hCt : 0 ≤ Ct := by positivity
    refine ⟨1 / (γ - lam) + Ct * 1, by have := sub_pos.2 hl; positivity, ?_⟩
    intro ξ₀ ξ h₀ hξ
    have hξ0 : 0 ≤ ξ := le_trans h₀ hξ
    have he : exp (-(lam * ξ)) ≤ weightQ lam γ ξ :=
      (exp_le_nuStar hξ0).trans (nuStar_le_weightQ hξ0)
    obtain ⟨hi, hT⟩ := tail_piece (ρ := ρ) (k := 0) (A := 1) (by linarith) hξ0 hc
      (fun s hs => hbb s (by linarith)) (by simpa using he)
    have hT' : |tailConv ρ (nuStar lam γ) ξ| ≤ Ct * 1 * weightQ lam γ ξ := hT
    refine ⟨hi, ?_⟩
    have hI : |halfLineConv γ ξ₀ (nuStar lam γ) ξ| ≤ 1 * (1 + ξ) ^ 0 *
        exp (-(lam * ξ)) / (γ - lam) :=
      abs_expConv_le_of_lt hl zero_le_one h₀ hξ hc fun s hs => hbb s (by linarith [hs.1])
    have hI' : |halfLineConv γ ξ₀ (nuStar lam γ) ξ| ≤ 1 / (γ - lam) * weightQ lam γ ξ := by
      have := sub_pos.2 hl
      calc _ ≤ _ := hI
        _ = 1 / (γ - lam) * exp (-(lam * ξ)) := by ring
        _ ≤ _ := by gcongr
    rw [add_mul]; linarith
  · subst hl
    have hbb : ∀ s, 0 ≤ s → |nuStar lam lam s| ≤ 1 * (1 + s) ^ 1 * exp (-(lam * s)) := by
      intro s hs
      rw [nuStar_self, abs_of_nonneg (mul_nonneg (by linarith) (exp_pos _).le)]; simp
    set Ct := ((1 : ℕ).factorial * (2 / (lam + ρ)) ^ 1 * exp ((lam + ρ) / 2)) * (2 / (lam + ρ))
    have hCt : 0 ≤ Ct := by positivity
    refine ⟨1 / 2 + Ct * 1, by positivity, ?_⟩
    intro ξ₀ ξ h₀ hξ
    have hξ0 : 0 ≤ ξ := le_trans h₀ hξ
    obtain ⟨hi, hT⟩ := tail_piece (ρ := ρ) (k := 1) (A := 1) (by linarith) hξ0 hc
      (fun s hs => hbb s (by linarith)) (by simpa using exp_mul_le_omQ (γ := lam) hξ0)
    have hT' : |tailConv ρ (nuStar lam lam) ξ| ≤ Ct * 1 * weightQ lam lam ξ := hT
    refine ⟨hi, ?_⟩
    have hI : |halfLineConv lam ξ₀ (nuStar lam lam) ξ| ≤
        1 * ((1 + ξ) ^ (1 + 1) / ((1 : ℕ) + 1)) * exp (-(lam * ξ)) :=
      abs_expConv_le_of_eq zero_le_one h₀ hξ hc fun s hs => hbb s (by linarith [hs.1])
    have hI' : |halfLineConv lam ξ₀ (nuStar lam lam) ξ| ≤ 1 / 2 * weightQ lam lam ξ := by
      rw [weightQ, nuStar_self]
      calc _ ≤ _ := hI
        _ = _ := by push_cast; ring
    rw [add_mul]; linarith
  · have hbb : ∀ s, 0 ≤ s → |nuStar lam γ s| ≤ 1 * (1 + s) ^ 0 * exp (-(γ * s)) := by
      intro s _; rw [nuStar_of_gt hl, abs_of_pos (exp_pos _)]; simp
    set Ct := ((0 : ℕ).factorial * (2 / (γ + ρ)) ^ 0 * exp ((γ + ρ) / 2)) * (2 / (γ + ρ))
    have hCt : 0 ≤ Ct := by positivity
    refine ⟨1 + Ct * 1, by positivity, ?_⟩
    intro ξ₀ ξ h₀ hξ
    have hξ0 : 0 ≤ ξ := le_trans h₀ hξ
    have he : exp (-(γ * ξ)) ≤ weightQ lam γ ξ := by
      rw [← nuStar_of_gt hl]; exact nuStar_le_weightQ hξ0
    obtain ⟨hi, hT⟩ := tail_piece (ρ := ρ) (k := 0) (A := 1) (by linarith) hξ0 hc
      (fun s hs => hbb s (by linarith)) (by simpa using he)
    have hT' : |tailConv ρ (nuStar lam γ) ξ| ≤ Ct * 1 * weightQ lam γ ξ := hT
    refine ⟨hi, ?_⟩
    have hI : |halfLineConv γ ξ₀ (nuStar lam γ) ξ| ≤
        1 * ((1 + ξ) ^ (0 + 1) / ((0 : ℕ) + 1)) * exp (-(γ * ξ)) :=
      abs_expConv_le_of_eq zero_le_one h₀ hξ hc fun s hs => hbb s (by linarith [hs.1])
    have hI' : |halfLineConv γ ξ₀ (nuStar lam γ) ξ| ≤ 1 * weightQ lam γ ξ := by
      rw [weightQ, nuStar_of_gt hl]
      calc _ ≤ _ := hI
        _ = _ := by push_cast; ring
    rw [add_mul]; linarith

theorem continuous_weightQ (lam γ : ℝ) : Continuous (weightQ lam γ) := by
  unfold weightQ
  exact (continuous_const.add continuous_id).mul (continuous_nuStar lam γ)

/-- `e^{−(λ+ε) ξ}(1+ξ)^k ≤ e^{−ε ξ₀} (1+ξ)^k e^{−λ ξ}` for `ξ₀ ≤ ξ`, `0 ≤ ε`. -/
private theorem exp_split_le {lam ε ξ₀ ξ : ℝ} (k : ℕ) (hε : 0 ≤ ε) (h₀ : 0 ≤ ξ₀) (hξ : ξ₀ ≤ ξ) :
    (1 + ξ) ^ k * exp (-((lam + ε) * ξ)) ≤
      exp (-(ε * ξ₀)) * ((1 + ξ) ^ k * exp (-(lam * ξ))) := by
  have h1 : exp (-((lam + ε) * ξ)) = exp (-(ε * ξ)) * exp (-(lam * ξ)) := by
    rw [← exp_add]; ring_nf
  have h2 : exp (-(ε * ξ)) ≤ exp (-(ε * ξ₀)) := exp_neg_le_of_le hε hξ
  have h3 : 0 ≤ (1 + ξ) ^ k := pow_nonneg (by linarith) k
  rw [h1]
  calc (1 + ξ) ^ k * (exp (-(ε * ξ)) * exp (-(lam * ξ)))
      = exp (-(ε * ξ)) * ((1 + ξ) ^ k * exp (-(lam * ξ))) := by ring
    _ ≤ _ := by gcongr

/-- Piece `e^{−δs} ω_Q`. -/
private theorem pieceQ3 {lam γ ρ δ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C ε, 0 ≤ C ∧ 0 < ε ∧ ∀ ξ₀ ξ, 0 ≤ ξ₀ → ξ₀ ≤ ξ →
      IntegrableOn (fun s => exp (ρ * (ξ - s)) * (exp (-(δ * s)) * weightQ lam γ s)) (Ioi ξ) ∧
      |halfLineConv γ ξ₀ (fun s => exp (-(δ * s)) * weightQ lam γ s) ξ| +
        |tailConv ρ (fun s => exp (-(δ * s)) * weightQ lam γ s) ξ| ≤
          C * exp (-(ε * ξ₀)) * weightQ lam γ ξ := by
  set b : ℝ → ℝ := fun s => exp (-(δ * s)) * weightQ lam γ s
  have hc : Continuous b := (by fun_prop : Continuous fun s => exp (-(δ * s))).mul
    (continuous_weightQ lam γ)
  have hbpos : ∀ s, 0 ≤ s → 0 ≤ b s := fun s hs => mul_nonneg (exp_pos _).le (weightQ_pos hs).le
  rcases lt_trichotomy lam γ with hl | hl | hl
  · set δ' := min δ ((γ - lam) / 2)
    have hδ' : 0 < δ' := lt_min hδ (by linarith)
    have hδ'δ : δ' ≤ δ := min_le_left _ _
    have hσ : lam + δ' < γ := by have := min_le_right δ ((γ - lam) / 2); linarith
    have hbb : ∀ s, 0 ≤ s → |b s| ≤ 1 * (1 + s) ^ 1 * exp (-((lam + δ') * s)) := by
      intro s hs
      rw [abs_of_nonneg (hbpos s hs)]
      simp only [b, weightQ, nuStar_of_lt hl, pow_one, one_mul]
      have : exp (-(δ * s)) * exp (-(lam * s)) ≤ exp (-((lam + δ') * s)) := by
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
      nlinarith [exp_pos (-(δ * s)), exp_pos (-(lam * s))]
    set Ct := ((1 : ℕ).factorial * (2 / (lam + δ' + ρ)) ^ 1 * exp ((lam + δ' + ρ) / 2)) *
      (2 / (lam + δ' + ρ))
    have hCt : 0 ≤ Ct := by positivity
    have hg : 0 < γ - (lam + δ') := by linarith
    refine ⟨1 / (γ - (lam + δ')) + Ct, δ', by positivity, hδ', ?_⟩
    intro ξ₀ ξ h₀ hξ
    have hξ0 : 0 ≤ ξ := le_trans h₀ hξ
    have hA : (1 + ξ) ^ 1 * exp (-((lam + δ') * ξ)) ≤ exp (-(δ' * ξ₀)) * weightQ lam γ ξ := by
      have := exp_split_le (lam := lam) 1 hδ'.le h₀ hξ
      rw [weightQ, nuStar_of_lt hl]; simpa using this
    obtain ⟨hi, hT⟩ := tail_piece (ρ := ρ) (k := 1) (by linarith) hξ0 hc
      (fun s hs => hbb s (by linarith)) hA
    refine ⟨hi, ?_⟩
    have hI : |halfLineConv γ ξ₀ b ξ| ≤ 1 * (1 + ξ) ^ 1 * exp (-((lam + δ') * ξ)) /
        (γ - (lam + δ')) :=
      abs_expConv_le_of_lt hσ zero_le_one h₀ hξ hc fun s hs => hbb s (by linarith [hs.1])
    have hI' : |halfLineConv γ ξ₀ b ξ| ≤ 1 / (γ - (lam + δ')) * exp (-(δ' * ξ₀)) *
        weightQ lam γ ξ := by
      calc _ ≤ _ := hI
        _ = 1 / (γ - (lam + δ')) * ((1 + ξ) ^ 1 * exp (-((lam + δ') * ξ))) := by ring
        _ ≤ 1 / (γ - (lam + δ')) * (exp (-(δ' * ξ₀)) * weightQ lam γ ξ) := by gcongr
        _ = _ := by ring
    have hT' : |tailConv ρ b ξ| ≤ Ct * exp (-(δ' * ξ₀)) * weightQ lam γ ξ := hT
    rw [add_mul, add_mul]; linarith
  · subst hl
    have hbb : ∀ s, 0 ≤ s → |b s| ≤ 1 * (1 + s) ^ 2 * exp (-((lam + δ) * s)) := by
      intro s hs
      rw [abs_of_nonneg (hbpos s hs)]
      simp only [b, weightQ, nuStar_self, one_mul]
      have : exp (-(δ * s)) * exp (-(lam * s)) = exp (-((lam + δ) * s)) := by
        rw [← exp_add]; ring_nf
      rw [← this]; ring_nf; exact le_rfl
    have hgt : lam < lam + δ := by linarith
    have hσ : lam + δ - lam = δ := by ring
    set Cg := ((2 : ℕ).factorial * (2 / δ) ^ 2 * exp (δ / 2)) * (2 / δ)
    set Ct := ((2 : ℕ).factorial * (2 / (lam + δ + ρ)) ^ 2 * exp ((lam + δ + ρ) / 2)) *
      (2 / (lam + δ + ρ))
    have hCg : 0 ≤ Cg := by positivity
    have hCt : 0 ≤ Ct := by positivity
    refine ⟨Cg + Ct, δ / 2, by positivity, by positivity, ?_⟩
    intro ξ₀ ξ h₀ hξ
    have hξ0 : 0 ≤ ξ := le_trans h₀ hξ
    have hA : (1 + ξ) ^ 2 * exp (-((lam + δ) * ξ)) ≤ exp (-(δ / 2 * ξ₀)) * weightQ lam lam ξ := by
      have h1 := exp_split_le (lam := lam) 2 hδ.le h₀ hξ
      have h2 : exp (-(δ * ξ₀)) ≤ exp (-(δ / 2 * ξ₀)) := exp_le_exp.2 (by nlinarith)
      have h3 : 0 ≤ (1 + ξ) ^ 2 * exp (-(lam * ξ)) := by positivity
      rw [weightQ, nuStar_self]
      calc _ ≤ _ := h1
        _ ≤ exp (-(δ / 2 * ξ₀)) * ((1 + ξ) ^ 2 * exp (-(lam * ξ))) := by gcongr
        _ = _ := by ring
    obtain ⟨hi, hT⟩ := tail_piece (ρ := ρ) (k := 2) (by linarith) hξ0 hc
      (fun s hs => hbb s (by linarith)) hA
    refine ⟨hi, ?_⟩
    have hI := abs_expConv_le_of_gt (k := 2) (m := lam) hgt zero_le_one h₀ hξ hc fun s hs =>
      hbb s (by linarith [hs.1])
    rw [hσ] at hI
    change |halfLineConv lam ξ₀ b ξ| ≤ 1 * (Cg * exp (-(δ / 2 * ξ₀))) * exp (-(lam * ξ)) at hI
    have he : exp (-(lam * ξ)) ≤ weightQ lam lam ξ :=
      (exp_le_nuStar hξ0).trans (nuStar_le_weightQ hξ0)
    have hI' : |halfLineConv lam ξ₀ b ξ| ≤ Cg * exp (-(δ / 2 * ξ₀)) * weightQ lam lam ξ := by
      calc _ ≤ _ := hI
        _ = Cg * exp (-(δ / 2 * ξ₀)) * exp (-(lam * ξ)) := by ring
        _ ≤ _ := by gcongr
    have hT' : |tailConv ρ b ξ| ≤ Ct * exp (-(δ / 2 * ξ₀)) * weightQ lam lam ξ := hT
    rw [add_mul, add_mul]; linarith
  · have hbb : ∀ s, 0 ≤ s → |b s| ≤ 1 * (1 + s) ^ 1 * exp (-((γ + δ) * s)) := by
      intro s hs
      rw [abs_of_nonneg (hbpos s hs)]
      simp only [b, weightQ, nuStar_of_gt hl, one_mul, pow_one]
      have : exp (-(δ * s)) * exp (-(γ * s)) = exp (-((γ + δ) * s)) := by
        rw [← exp_add]; ring_nf
      rw [← this]; ring_nf; exact le_rfl
    have hgt : γ < γ + δ := by linarith
    have hσ : γ + δ - γ = δ := by ring
    set Cg := ((1 : ℕ).factorial * (2 / δ) ^ 1 * exp (δ / 2)) * (2 / δ)
    set Ct := ((1 : ℕ).factorial * (2 / (γ + δ + ρ)) ^ 1 * exp ((γ + δ + ρ) / 2)) *
      (2 / (γ + δ + ρ))
    have hCg : 0 ≤ Cg := by positivity
    have hCt : 0 ≤ Ct := by positivity
    refine ⟨Cg + Ct, δ / 2, by positivity, by positivity, ?_⟩
    intro ξ₀ ξ h₀ hξ
    have hξ0 : 0 ≤ ξ := le_trans h₀ hξ
    have hA : (1 + ξ) ^ 1 * exp (-((γ + δ) * ξ)) ≤ exp (-(δ / 2 * ξ₀)) * weightQ lam γ ξ := by
      have h1 := exp_split_le (lam := γ) 1 hδ.le h₀ hξ
      have h2 : exp (-(δ * ξ₀)) ≤ exp (-(δ / 2 * ξ₀)) := exp_le_exp.2 (by nlinarith)
      have h3 : 0 ≤ (1 + ξ) ^ 1 * exp (-(γ * ξ)) := by positivity
      rw [weightQ, nuStar_of_gt hl]
      calc _ ≤ _ := h1
        _ ≤ exp (-(δ / 2 * ξ₀)) * ((1 + ξ) ^ 1 * exp (-(γ * ξ))) := by gcongr
        _ = _ := by ring
    obtain ⟨hi, hT⟩ := tail_piece (ρ := ρ) (k := 1) (by linarith) hξ0 hc
      (fun s hs => hbb s (by linarith)) hA
    refine ⟨hi, ?_⟩
    have hI := abs_expConv_le_of_gt (k := 1) (m := γ) hgt zero_le_one h₀ hξ hc fun s hs =>
      hbb s (by linarith [hs.1])
    rw [hσ] at hI
    change |halfLineConv γ ξ₀ b ξ| ≤ 1 * (Cg * exp (-(δ / 2 * ξ₀))) * exp (-(γ * ξ)) at hI
    have he : exp (-(γ * ξ)) ≤ weightQ lam γ ξ := by
      rw [← nuStar_of_gt hl]; exact nuStar_le_weightQ hξ0
    have hI' : |halfLineConv γ ξ₀ b ξ| ≤ Cg * exp (-(δ / 2 * ξ₀)) * weightQ lam γ ξ := by
      calc _ ≤ _ := hI
        _ = Cg * exp (-(δ / 2 * ξ₀)) * exp (-(γ * ξ)) := by ring
        _ ≤ _ := by gcongr
    have hT' : |tailConv ρ b ξ| ≤ Ct * exp (-(δ / 2 * ξ₀)) * weightQ lam γ ξ := hT
    rw [add_mul, add_mul]; linarith

private theorem integrableOn_tail_const_mul {ρ ξ : ℝ} {b : ℝ → ℝ} (c : ℝ)
    (hi : IntegrableOn (fun s => exp (ρ * (ξ - s)) * b s) (Ioi ξ)) :
    IntegrableOn (fun s => exp (ρ * (ξ - s)) * (c * b s)) (Ioi ξ) :=
  (hi.const_mul c).congr (Filter.Eventually.of_forall fun s => by ring)

private theorem integrableOn_tail_add {ρ ξ : ℝ} {b₁ b₂ : ℝ → ℝ}
    (h1 : IntegrableOn (fun s => exp (ρ * (ξ - s)) * b₁ s) (Ioi ξ))
    (h2 : IntegrableOn (fun s => exp (ρ * (ξ - s)) * b₂ s) (Ioi ξ)) :
    IntegrableOn (fun s => exp (ρ * (ξ - s)) * (b₁ s + b₂ s)) (Ioi ξ) :=
  (h1.add h2).congr (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply]; ring)

/-- **The `Q` bound.** -/
theorem correctorSolQ_bound {lam γ ρ δ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ C ε, 0 ≤ C ∧ 0 < ε ∧ ∀ (ξ₀ ξ H₁ H₂ H₃ : ℝ) (h : ℝ → ℝ), 0 ≤ ξ₀ → ξ₀ ≤ ξ → 0 ≤ H₁ →
      0 ≤ H₂ → 0 ≤ H₃ → Continuous h →
      (∀ s, ξ₀ ≤ s → |h s| ≤ H₁ * ((1 + s) * exp (-(lam * s))) + H₂ * nuStar lam γ s +
        H₃ * (exp (-(δ * s)) * weightQ lam γ s)) →
      IntegrableOn (fun s => exp (ρ * (ξ - s)) * h s) (Ioi ξ) ∧
      |halfLineConv γ ξ₀ h ξ| + |tailConv ρ h ξ| ≤ C * (H₁ + H₂ + H₃ *
          exp (-(ε * ξ₀))) * weightQ lam γ ξ := by
  obtain ⟨C₁, hC₁, h1⟩ := pieceQ1 (ρ := ρ) (γ := γ) hlam hγ hρ
  obtain ⟨C₂, hC₂, h2⟩ := pieceQ2 (ρ := ρ) (γ := γ) hlam hγ hρ
  obtain ⟨C₃, ε, hC₃, hε, h3⟩ := pieceQ3 (ρ := ρ) (γ := γ) hlam hγ hρ hδ
  refine ⟨C₁ + C₂ + C₃, ε, by positivity, hε, ?_⟩
  intro ξ₀ ξ H₁ H₂ H₃ h h₀ hξ hH₁ hH₂ hH₃ hh hb
  set b₁ : ℝ → ℝ := fun s => (1 + s) * exp (-(lam * s))
  set b₂ : ℝ → ℝ := nuStar lam γ
  set b₃ : ℝ → ℝ := fun s => exp (-(δ * s)) * weightQ lam γ s
  have hc₁ : Continuous b₁ := by fun_prop
  have hc₂ : Continuous b₂ := continuous_nuStar lam γ
  have hc₃ : Continuous b₃ := (by fun_prop : Continuous fun s => exp (-(δ * s))).mul
    (continuous_weightQ lam γ)
  obtain ⟨i1, e1⟩ := h1 ξ₀ ξ h₀ hξ
  obtain ⟨i2, e2⟩ := h2 ξ₀ ξ h₀ hξ
  obtain ⟨i3, e3⟩ := h3 ξ₀ ξ h₀ hξ
  set B : ℝ → ℝ := fun s => H₁ * b₁ s + H₂ * b₂ s + H₃ * b₃ s
  have hBc : Continuous B := by fun_prop
  have j1 := integrableOn_tail_const_mul H₁ i1
  have j2 := integrableOn_tail_const_mul H₂ i2
  have j3 := integrableOn_tail_const_mul H₃ i3
  have j12 := integrableOn_tail_add j1 j2
  have hBi : IntegrableOn (fun s => exp (ρ * (ξ - s)) * B s) (Ioi ξ) :=
    integrableOn_tail_add j12 j3
  have hbB : ∀ s, ξ₀ ≤ s → |h s| ≤ B s := hb
  have hint := integrableOn_tail_of_le hh hBi fun s hs => hbB s (le_trans hξ hs)
  refine ⟨hint, ?_⟩
  have hT := abs_tailConv_le hBi fun s hs => hbB s (le_trans hξ hs)
  have hI := abs_halfLineConv_le (m := γ) hξ hBc fun s hs _ => hbB s hs
  have hTB : tailConv ρ B ξ = H₁ * tailConv ρ b₁ ξ + H₂ * tailConv ρ b₂ ξ + H₃ *
      tailConv ρ b₃ ξ := by
    have f1 := tailConv_add (h₁ := fun s => H₁ * b₁ s + H₂ * b₂ s) (h₂ := fun s => H₃ * b₃ s)
      j12 j3
    have f2 := tailConv_add (h₁ := fun s => H₁ * b₁ s) (h₂ := fun s => H₂ * b₂ s) j1 j2
    beta_reduce at f1 f2
    rw [f1, f2, tailConv_const_mul, tailConv_const_mul, tailConv_const_mul]
  have hIB : halfLineConv γ ξ₀ B ξ = H₁ * halfLineConv γ ξ₀ b₁ ξ + H₂ * halfLineConv γ ξ₀ b₂ ξ +
      H₃ * halfLineConv γ ξ₀ b₃ ξ := by
    have f1 := halfLineConv_add (m := γ) (ξ₀ := ξ₀) (h₁ := fun s => H₁ * b₁ s + H₂ * b₂ s)
      (h₂ := fun s => H₃ * b₃ s) (by fun_prop) (by fun_prop) ξ
    have f2 := halfLineConv_add (m := γ) (ξ₀ := ξ₀) (h₁ := fun s => H₁ * b₁ s)
      (h₂ := fun s => H₂ * b₂ s) (by fun_prop) (by fun_prop) ξ
    beta_reduce at f1 f2
    rw [f1, f2, halfLineConv_const_mul, halfLineConv_const_mul, halfLineConv_const_mul]
  rw [hTB] at hT
  rw [hIB] at hI
  have hω := (weightQ_pos (lam := lam) (γ := γ) (le_trans h₀ hξ)).le
  have hE := (exp_pos (-(ε * ξ₀))).le
  have k1 : H₁ * halfLineConv γ ξ₀ b₁ ξ + H₁ * tailConv ρ b₁ ξ ≤ H₁ * (C₁ * weightQ lam γ ξ) := by
    rw [← mul_add]; gcongr
    exact le_trans (add_le_add (le_abs_self _) (le_abs_self _)) e1
  have k2 : H₂ * halfLineConv γ ξ₀ b₂ ξ + H₂ * tailConv ρ b₂ ξ ≤ H₂ * (C₂ * weightQ lam γ ξ) := by
    rw [← mul_add]; gcongr
    exact le_trans (add_le_add (le_abs_self _) (le_abs_self _)) e2
  have k3 : H₃ * halfLineConv γ ξ₀ b₃ ξ + H₃ * tailConv ρ b₃ ξ ≤ H₃ *
      (C₃ * exp (-(ε * ξ₀)) * weightQ lam γ ξ)
      := by
    rw [← mul_add]; gcongr
    exact le_trans (add_le_add (le_abs_self _) (le_abs_self _)) e3
  have hfin : H₁ * (C₁ * weightQ lam γ ξ) + H₂ * (C₂ * weightQ lam γ ξ) +
      H₃ * (C₃ * exp (-(ε * ξ₀)) * weightQ lam γ ξ) ≤
      (C₁ + C₂ + C₃) * (H₁ + H₂ + H₃ * exp (-(ε * ξ₀))) * weightQ lam γ ξ := by
    have : 0 ≤ H₁ * weightQ lam γ ξ := by positivity
    have : 0 ≤ H₂ * weightQ lam γ ξ := by positivity
    have : 0 ≤ H₃ * exp (-(ε * ξ₀)) * weightQ lam γ ξ := by positivity
    nlinarith
  linarith

end ReactionDiffusionLib.LV
