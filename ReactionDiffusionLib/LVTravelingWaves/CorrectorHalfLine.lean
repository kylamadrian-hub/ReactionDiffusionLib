/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.CorrectorContraction
public import ReactionDiffusionLib.LVTravelingWaves.TailBoundsV

/-!
# The corrector on a half-line

For the linear system

    p'' + (λ+Λ) p' + λΛ p = f₁ + (k₁₂ q + k₁₁ p),
    d q'' + d(γ−ρ) q' − dγρ q = f₂ + (k₂₂ q + k₂₁ p),

with data bounded as in `CorrectorCoeffBounds` on `[X₀, ∞)`, `exists_corrector_halfLine` gives a
solution on `[X, ∞)` (for some `X ≥ X₀`) with `|p| + |p'| ≲ (1+ξ) e^{−λξ}`,
`|q| + |q'| ≲ (1+ξ) ν_*`, and `p < 0` near `+∞` when `f₁ ≤ −κ₀ e^{−λs}`. The functions are `C²` on
`ℝ`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set MeasureTheory Real

/-- `P = a + b < 0` near `+∞` when `a ≤ −κ₀(ξ − X − (Λ−λ)⁻¹)e^{−λξ}/(Λ−λ)` and `|b| ≤ C e^{−λξ}`. -/
private theorem eventually_neg_of {lam Lam X κ₀ Cs : ℝ} {P a b : ℝ → ℝ} (hLam : lam < Lam)
    (hκ₀ : 0 < κ₀) (hCs : 0 ≤ Cs) (hsum : ∀ ξ, X ≤ ξ → P ξ = a ξ + b ξ)
    (ha : ∀ ξ, X ≤ ξ →
      a ξ ≤ -(κ₀ * (ξ - X - 1 / (Lam - lam)) * exp (-(lam * ξ))) / (Lam - lam))
    (hb : ∀ ξ, X ≤ ξ → |b ξ| ≤ Cs * exp (-(lam * ξ))) :
    ∃ ξ₃, ∀ ξ, ξ₃ ≤ ξ → P ξ < 0 := by
  have hk : 0 < Lam - lam := by linarith
  refine ⟨X + 1 / (Lam - lam) + Cs * (Lam - lam) / κ₀ + 1, fun ξ hξ => ?_⟩
  have h1 : 0 ≤ 1 / (Lam - lam) := by positivity
  have h2 : 0 ≤ Cs * (Lam - lam) / κ₀ := by positivity
  have hξX : X ≤ ξ := by linarith
  set t := ξ - X - 1 / (Lam - lam)
  have ht : Cs * (Lam - lam) / κ₀ + 1 ≤ t := by simp only [t]; linarith
  have hκt : Cs * (Lam - lam) + κ₀ ≤ κ₀ * t := by
    have := mul_le_mul_of_nonneg_left ht hκ₀.le
    have e : κ₀ * (Cs * (Lam - lam) / κ₀ + 1) = Cs * (Lam - lam) + κ₀ := by field_simp
    linarith
  set E := exp (-(lam * ξ))
  have hE : 0 < E := exp_pos _
  have hA := ha ξ hξX
  have hB := (le_abs_self (b ξ)).trans (hb ξ hξX)
  have e2 : -(κ₀ * t * E) / (Lam - lam) = -(κ₀ * t) / (Lam - lam) * E := by ring
  have hlt : -(κ₀ * t) / (Lam - lam) + Cs < 0 := by
    rw [div_add' _ _ _ hk.ne', div_neg_iff]
    right
    exact ⟨by linarith, hk⟩
  have : (-(κ₀ * t) / (Lam - lam) + Cs) * E < 0 := mul_neg_of_neg_of_pos hlt hE
  rw [hsum ξ hξX]
  nlinarith

theorem exists_corrector_halfLine {lam Lam γ ρ d θ K X₀ κ₀ : ℝ} {f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hLam : lam < Lam) (hγ : 0 < γ) (hρ : 0 < ρ) (hd : 0 < d) (hθ : 0 < θ)
    (hK : 0 ≤ K) (hX₀ : 0 ≤ X₀) (hκ₀ : 0 < κ₀)
    (cf₁ : Continuous f₁) (cf₂ : Continuous f₂) (c₁₁ : Continuous k₁₁) (c₁₂ : Continuous k₁₂)
    (c₂₁ : Continuous k₂₁) (c₂₂ : Continuous k₂₂)
    (hcb : CorrectorCoeffBounds lam γ θ K X₀ f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂)
    (hneg : ∀ s, X₀ ≤ s → f₁ s ≤ -(κ₀ * exp (-(lam * s)))) :
    ∃ X, X₀ ≤ X ∧ ∃ p p₁ p₂ q q₁ q₂ : ℝ → ℝ,
      (∀ ξ, HasDerivAt p (p₁ ξ) ξ) ∧ (∀ ξ, HasDerivAt p₁ (p₂ ξ) ξ) ∧ Continuous p₂ ∧
      (∀ ξ, HasDerivAt q (q₁ ξ) ξ) ∧ (∀ ξ, HasDerivAt q₁ (q₂ ξ) ξ) ∧ Continuous q₂ ∧
      (∀ ξ, X ≤ ξ → p₂ ξ + (lam + Lam) * p₁ ξ + lam * Lam * p ξ =
        f₁ ξ + (k₁₂ ξ * q ξ + k₁₁ ξ * p ξ)) ∧
      (∀ ξ, X ≤ ξ → d * q₂ ξ + d * (γ - ρ) * q₁ ξ - d * γ * ρ * q ξ =
        f₂ ξ + (k₂₂ ξ * q ξ + k₂₁ ξ * p ξ)) ∧
      (∃ C, ∀ ξ, X ≤ ξ →
        |p ξ| + |p₁ ξ| ≤ C * weightP lam ξ ∧ |q ξ| + |q₁ ξ| ≤ C * weightQ lam γ ξ) ∧
      (∃ ξ₃, ∀ ξ, ξ₃ ≤ ξ → p ξ < 0) := by
  obtain ⟨Cω, μ, hCω, hμ, hω⟩ := weightQ_le_exp hlam hγ
  set δ := min (min μ (θ / 2)) ((Lam - lam) / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hμ (by linarith)) (by linarith)
  have hδμ : δ ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have hδθ : δ ≤ θ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδΛ : lam + δ < Lam := by have := min_le_right (min μ (θ / 2)) ((Lam - lam) / 2); linarith
  obtain ⟨CP, εP, hCP, hεP, hP⟩ := correctorSolP_bound hLam hδ hδΛ
  obtain ⟨CQ, εQ, hCQ, hεQ, hQ⟩ := correctorSolQ_bound (ρ := ρ) (γ := γ) hlam hγ hρ hθ
  have hk : 0 < Lam - lam := by linarith
  set AP := (1 + Lam) / (Lam - lam) with hAP
  set AQ := (1 + γ + ρ) / (d * (ρ + γ)) with hAQ
  have hAP0 : 0 ≤ AP := div_nonneg (by linarith) hk.le
  have hAQ0 : 0 ≤ AQ := div_nonneg (by linarith) (by positivity)
  have hcθ := couplingConst_nonneg θ hθ
  set M := 4 * (AQ * CQ * K) + 1 with hMdef
  have hQK : 0 ≤ AQ * CQ * K := mul_nonneg (mul_nonneg hAQ0 hCQ) hK
  have hM : 0 < M := by linarith
  have hsm2 : AQ * CQ * K / M ≤ 1 / 4 := by
    rw [div_le_iff₀ hM]; linarith
  obtain ⟨X₁, hX₁, hs1⟩ := eventually_small (K := AP * (CP * (K * Cω * M + K * couplingConst θ)))
    (ξ₀ := X₀) hεP (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X, hX₁X, hs3⟩ := eventually_small (K := AQ * CQ * K) (ξ₀ := X₁) hεQ
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hX₀X : X₀ ≤ X := le_trans hX₁ hX₁X
  have hX : 0 ≤ X := le_trans hX₀ hX₀X
  have hcbX := hcb.mono hX₀X
  obtain ⟨u, v, cu, cv, ⟨A, hA⟩, ⟨B, hB⟩, hfix⟩ :=
      exists_contraction_fixedPoint (ρ := ρ) (d := d) (μ := μ)
    hlam hLam hγ hρ hd hθ hK hX hCω hM hδμ hδθ cf₁ cf₂ c₁₁ c₁₂ c₂₁ c₂₂ hcbX hω hP hQ
    (hs1 X (le_refl _ |>.trans hX₁X)) hsm2 (hs3 X le_rfl)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set F := correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v with hF
  set G := correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v with hG
  have cF : Continuous F := continuous_correctorRhsP cf₁ c₁₁ c₁₂ cu cv
  have cG : Continuous G := continuous_correctorRhsQ cf₂ c₂₁ c₂₂ cu cv
  have hFb := fun s hs => correctorRhsP_le hX hcbX hK hCω hM.le hθ hδμ hδθ hω hA hB s hs
  have hGb := fun s hs => correctorRhsQ_le (u := u) (v := v) hX hcbX hM.le hA hB s hs
  have hH₂ : 0 ≤ K * Cω * M * B + K * couplingConst θ * A := by
    have := mul_nonneg (mul_nonneg hK hcθ) hA0
    have := mul_nonneg (mul_nonneg (mul_nonneg hK hCω) hM.le) hB0
    linarith
  have hKA : 0 ≤ K * A := mul_nonneg hK hA0
  have hKMB : 0 ≤ K * M * B := mul_nonneg (mul_nonneg hK hM.le) hB0
  have iG : IntegrableOn (fun s => exp (-(ρ * s)) * G s) (Ioi X) :=
    integrableOn_tail_iff.1 (hQ X X (K * A) K (K * M * B) G hX le_rfl hKA hK hKMB cG hGb).1
  refine ⟨X, hX₀X, correctorSolP lam Lam X F, correctorSolP' lam Lam X F,
      correctorSolP'' lam Lam X F, correctorSolQ γ ρ d X G,
    correctorSolQ' γ ρ d X G, correctorSolQ'' γ ρ d X G, fun ξ => hasDerivAt_correctorSolP cF ξ,
    fun ξ => hasDerivAt_correctorSolP' hLam cF ξ, continuous_correctorSolP'' cF, fun ξ =>
        hasDerivAt_correctorSolQ cG iG ξ,
    fun ξ => hasDerivAt_correctorSolQ' cG iG ξ, continuous_correctorSolQ'' cG iG, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    rw [correctorSolP_ode hLam ξ]
    obtain ⟨e1, e2⟩ := hfix ξ hξ
    simp only [F, correctorRhsP]
    rw [e1, e2]
  · intro ξ hξ
    rw [correctorSolQ_ode hd hγ hρ ξ]
    obtain ⟨e1, e2⟩ := hfix ξ hξ
    simp only [G, correctorRhsQ]
    rw [e1, e2]
  · refine ⟨AP * (CP * (K + (K * Cω * M * B + K * couplingConst θ * A) * exp (-(εP * X)))) +
      AQ * (CQ * (K * A + K + K * M * B * exp (-(εQ * X)))), fun ξ hξ => ⟨?_, ?_⟩⟩
    · have h1 := abs_correctorSolP_add_le (X := X) (h := F) hlam hLam ξ
      have h2 := hP X ξ K _ F hX hξ hK hH₂ cF hFb
      have hω0 := (weightP_pos (lam := lam) (le_trans hX hξ)).le
      have hq0 : 0 ≤ AQ * (CQ * (K * A + K + K * M * B * exp (-(εQ * X)))) := by positivity
      calc _ ≤ AP * (|halfLineConv lam X F ξ| + |halfLineConv Lam X F ξ|) := h1
        _ ≤ AP * (CP * (K + (K * Cω * M * B + K * couplingConst θ * A) * exp (-(εP * X))) *
            weightP lam ξ) := mul_le_mul_of_nonneg_left h2 hAP0
        _ = AP * (CP * (K + (K * Cω * M * B + K * couplingConst θ * A) * exp (-(εP * X)))) *
            weightP lam ξ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq0) hω0
    · have h1 := abs_correctorSolQ_add_le (X := X) (h := G) hd hγ hρ ξ
      have h2 := (hQ X ξ (K * A) K (K * M * B) G hX hξ hKA hK hKMB cG hGb).2
      have hω0 := (weightQ_pos (lam := lam) (γ := γ) (le_trans hX hξ)).le
      have hp0 : 0 ≤ AP * (CP * (K + (K * Cω * M * B + K * couplingConst θ * A) *
          exp (-(εP * X)))) := by positivity
      calc _ ≤ AQ * (|halfLineConv γ X G ξ| + |tailConv ρ G ξ|) := h1
        _ ≤ AQ * (CQ * (K * A + K + K * M * B * exp (-(εQ * X))) * weightQ lam γ ξ) :=
            mul_le_mul_of_nonneg_left h2 hAQ0
        _ = AQ * (CQ * (K * A + K + K * M * B * exp (-(εQ * X)))) * weightQ lam γ ξ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp0) hω0
  · -- the sign of `p` near `+∞`
    set R : ℝ → ℝ := fun s => k₁₂ s * (M * weightQ lam γ s * v s) + k₁₁ s * (weightP lam s * u s)
    have cR : Continuous R := by
      have := continuous_weightQ lam γ
      have := continuous_weightP lam
      fun_prop
    have hFR : F = fun s => f₁ s + R s := rfl
    have hRb : ∀ s, X ≤ s → |R s| ≤ (K * Cω * M * B + K * couplingConst θ * A) *
        exp (-((lam + δ) * s)) := by
      intro s hs
      obtain ⟨-, -, h11, h12, -, -⟩ := hcbX s hs
      have := rest1_le (le_trans hX hs) hK hCω hM.le hA0 hB0 hθ hδμ hδθ
        (hω s (le_trans hX hs)) h11 h12 (hA s) (hB s)
      unfold couplingConst; exact this
    set cf := exp (δ / 2) * (2 / δ) + 1 / (Lam - (lam + δ))
    set Cs := AP * ((K * Cω * M * B + K * couplingConst θ * A) * cf)
    have hCs : 0 ≤ Cs := by
      have : 0 < Lam - (lam + δ) := by linarith
      positivity
    refine eventually_neg_of hLam hκ₀ hCs (a := correctorSolP lam Lam X f₁)
        (b := correctorSolP lam Lam X R)
      (fun ξ _ => by rw [hFR]; exact correctorSolP_add cf₁ cR ξ)
      (fun ξ hξ => correctorSolP_le_neg (Lam := Lam) hLam hκ₀.le hX hξ cf₁
        fun s hs => hneg s (le_trans hX₀X hs)) (fun ξ hξ => ?_)
    have h1 := abs_correctorSolP_add_le (X := X) (h := R) hlam hLam ξ
    have h2 := boundP_exp hδ hδΛ hH₂ hX hξ cR hRb
    have h3 := abs_nonneg (correctorSolP' lam Lam X R ξ)
    calc _ ≤ AP * (|halfLineConv lam X R ξ| + |halfLineConv Lam X R ξ|) := by linarith
      _ ≤ AP * ((K * Cω * M * B + K * couplingConst θ * A) * cf * exp (-(lam * ξ))) :=
          mul_le_mul_of_nonneg_left h2 hAP0
      _ = _ := by ring

end ReactionDiffusionLib.LV
