/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.CorrectorPointwiseEstimates

/-!
# The right-hand sides of the corrector fixed-point map

The corrector solves the linear system

    (L1)  p'' + (λ+Λ) p' + λΛ p = f₁ + (k₁₂ q + k₁₁ p),
    (L2)  d q'' + d(γ−ρ) q' − dγρ q = f₂ + (k₂₂ q + k₂₁ p).

For weighted unknowns `p = ω_P u`, `q = M ω_Q v`, the right-hand sides of (L1), (L2) are

* `correctorRhsP u v = f₁ + (k₁₂ q + k₁₁ p)`,
* `correctorRhsQ u v = f₂ + (k₂₂ q + k₂₁ p)`.

Under `CorrectorCoeffBounds` (bounds for the coefficients on `[X, ∞)`) we bound them, and their
differences, in the forms accepted by `correctorSolP_bound` and `correctorSolQ_bound`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set MeasureTheory Real

/-- Right-hand side of the `P` equation. -/
@[expose] noncomputable def correctorRhsP (f₁ k₁₁ k₁₂ : ℝ → ℝ) (lam γ M : ℝ)
    (u v : ℝ → ℝ) (s : ℝ) : ℝ :=
  f₁ s + (k₁₂ s * (M * weightQ lam γ s * v s) + k₁₁ s * (weightP lam s * u s))

/-- Right-hand side of the `Q` equation. -/
@[expose] noncomputable def correctorRhsQ (f₂ k₂₁ k₂₂ : ℝ → ℝ) (lam γ M : ℝ)
    (u v : ℝ → ℝ) (s : ℝ) : ℝ :=
  f₂ s + (k₂₂ s * (M * weightQ lam γ s * v s) + k₂₁ s * (weightP lam s * u s))

/-- Bounds for the data of (L1), (L2) on `[X, ∞)`. -/
@[expose] def CorrectorCoeffBounds (lam γ θ K X : ℝ) (f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ) : Prop :=
  ∀ s, X ≤ s → |f₁ s| ≤ K * exp (-(lam * s)) ∧ |f₂ s| ≤ K * nuStar lam γ s ∧
    |k₁₁ s| ≤ K * exp (-(θ * s)) ∧ |k₁₂ s| ≤ K * exp (-(lam * s)) ∧ |k₂₁ s| ≤ K ∧
    |k₂₂ s| ≤ K * exp (-(θ * s))

theorem CorrectorCoeffBounds.mono {lam γ θ K X X' : ℝ} {f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ}
    (h : CorrectorCoeffBounds lam γ θ K X f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂) (hX : X ≤ X') :
    CorrectorCoeffBounds lam γ θ K X' f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂ :=
  fun s hs => h s (le_trans hX hs)

theorem continuous_weightP (lam : ℝ) : Continuous (weightP lam) := by
  unfold weightP; fun_prop

variable {lam γ θ K X Cω μ δ M A B D : ℝ} {f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂ u v u' v' : ℝ → ℝ}

theorem continuous_correctorRhsP (cf₁ : Continuous f₁) (c₁₁ : Continuous k₁₁) (c₁₂ : Continuous k₁₂)
    (hu : Continuous u) (hv : Continuous v) : Continuous
    (correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v) := by
  unfold correctorRhsP
  have := continuous_weightQ lam γ
  have := continuous_weightP lam
  fun_prop

theorem continuous_correctorRhsQ (cf₂ : Continuous f₂) (c₂₁ : Continuous k₂₁) (c₂₂ : Continuous k₂₂)
    (hu : Continuous u) (hv : Continuous v) : Continuous
    (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v) := by
  unfold correctorRhsQ
  have := continuous_weightQ lam γ
  have := continuous_weightP lam
  fun_prop

/-- The constant of `rest1_le`. -/
@[expose] noncomputable def couplingConst (θ : ℝ) : ℝ := (1 : ℕ).factorial *
    (2 / θ) ^ 1 * exp (θ / 2)

theorem couplingConst_nonneg (θ : ℝ)
    (hθ : 0 < θ) : 0 ≤ couplingConst θ := by unfold couplingConst; positivity

theorem correctorRhsP_le (hX : 0 ≤ X) (hcb : CorrectorCoeffBounds lam γ θ K X f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂)
    (hK : 0 ≤ K) (hCω : 0 ≤ Cω) (hM : 0 ≤ M) (hθ : 0 < θ) (hδμ : δ ≤ μ) (hδθ : δ ≤ θ / 2)
    (hω : ∀ s, 0 ≤ s → weightQ lam γ s ≤ Cω * exp (-(μ * s)))
    (hu : ∀ s, |u s| ≤ A) (hv : ∀ s, |v s| ≤ B) (s : ℝ) (hs : X ≤ s) :
    |correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v s| ≤
      K * exp (-(lam * s)) +
          (K * Cω * M * B + K * couplingConst θ * A) * exp (-((lam + δ) * s)) := by
  obtain ⟨h1, -, h11, h12, -, -⟩ := hcb s hs
  have hs0 : 0 ≤ s := le_trans hX hs
  have hA : 0 ≤ A := (abs_nonneg _).trans (hu 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv 0)
  have hr := rest1_le hs0 hK hCω hM hA hB hθ hδμ hδθ (hω s hs0) h11 h12 (hu s) (hv s)
  unfold correctorRhsP
  calc _ ≤ |f₁ s| + |k₁₂ s * (M * weightQ lam γ s * v s) + k₁₁ s * (weightP lam s * u s)| :=
        abs_add_le _ _
    _ ≤ _ := by unfold couplingConst; linarith

theorem correctorRhsP_sub_le (hX : 0 ≤ X)
    (hcb : CorrectorCoeffBounds lam γ θ K X f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂)
    (hK : 0 ≤ K) (hCω : 0 ≤ Cω) (hM : 0 ≤ M) (hθ : 0 < θ) (hδμ : δ ≤ μ) (hδθ : δ ≤ θ / 2)
    (hω : ∀ s, 0 ≤ s → weightQ lam γ s ≤ Cω * exp (-(μ * s)))
    (hu : ∀ s, |u s - u' s| ≤ D) (hv : ∀ s, |v s - v' s| ≤ D) (s : ℝ) (hs : X ≤ s) :
    |correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v s - correctorRhsP f₁ k₁₁ k₁₂ lam γ M u' v' s| ≤
      0 * exp (-(lam * s)) +
          (K * Cω * M * D + K * couplingConst θ * D) * exp (-((lam + δ) * s)) := by
  obtain ⟨-, -, h11, h12, -, -⟩ := hcb s hs
  have hs0 : 0 ≤ s := le_trans hX hs
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0)
  have hr := rest1_le hs0 hK hCω hM hD hD hθ hδμ hδθ (hω s hs0) h11 h12 (hu s) (hv s)
  have e : correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v s - correctorRhsP f₁ k₁₁ k₁₂ lam γ M u' v' s =
      k₁₂ s * (M * weightQ lam γ s * (v s - v' s)) + k₁₁ s * (weightP lam s * (u s - u' s)) := by
    unfold correctorRhsP; ring
  rw [e, zero_mul, zero_add]
  unfold couplingConst
  exact hr

theorem correctorRhsQ_le (hX : 0 ≤ X) (hcb : CorrectorCoeffBounds lam γ θ K X f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂)
    (hM : 0 ≤ M) (hu : ∀ s, |u s| ≤ A) (hv : ∀ s, |v s| ≤ B) (s : ℝ) (hs : X ≤ s) :
    |correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v s| ≤
      K * A * ((1 + s) * exp (-(lam * s))) + K * nuStar lam γ s +
        K * M * B * (exp (-(θ * s)) * weightQ lam γ s) := by
  obtain ⟨-, h2, -, -, h21, h22⟩ := hcb s hs
  have hs0 : 0 ≤ s := le_trans hX hs
  have hr := rest2_le (lam := lam) (γ := γ) hs0 hM h21 h22 (hu s) (hv s)
  unfold correctorRhsQ
  calc _ ≤ |f₂ s| + |k₂₂ s * (M * weightQ lam γ s * v s) + k₂₁ s * (weightP lam s * u s)| :=
        abs_add_le _ _
    _ ≤ _ := by linarith

theorem correctorRhsQ_sub_le (hX : 0 ≤ X)
    (hcb : CorrectorCoeffBounds lam γ θ K X f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂)
    (hM : 0 ≤ M) (hu : ∀ s, |u s - u' s| ≤ D) (hv : ∀ s, |v s - v' s| ≤ D) (s : ℝ)
    (hs : X ≤ s) :
    |correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v s - correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u' v' s| ≤
      K * D * ((1 + s) * exp (-(lam * s))) + 0 * nuStar lam γ s +
        K * M * D * (exp (-(θ * s)) * weightQ lam γ s) := by
  obtain ⟨-, -, -, -, h21, h22⟩ := hcb s hs
  have hs0 : 0 ≤ s := le_trans hX hs
  have hr := rest2_le (lam := lam) (γ := γ) hs0 hM h21 h22 (hu s) (hv s)
  have e : correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v s - correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u' v' s =
      k₂₂ s * (M * weightQ lam γ s * (v s - v' s)) + k₂₁ s * (weightP lam s * (u s - u' s)) := by
    unfold correctorRhsQ; ring
  rw [e, zero_mul, add_zero]
  exact hr

end ReactionDiffusionLib.LV
