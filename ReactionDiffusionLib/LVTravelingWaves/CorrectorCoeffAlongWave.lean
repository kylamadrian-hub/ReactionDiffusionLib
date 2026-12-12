/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.WaveC3TranslationMode

/-!
# The coefficients of the corrector system along a wave

Along a wave of the Lotka–Volterra system with competition coefficient `β`, with `W = 1 − V`,
the corrector system (`CorrectorRightHandSides`) has

    f₁ = U',  k₁₁ = 2U − aW,  k₁₂ = aU,  f₂ = V',  k₂₁ = rβV,  k₂₂ = r(βU − 2W).

From the tail asymptotics of `WaveTailAsymptotics` and `U ≤ C e^{−λs}` these satisfy
`CorrectorCoeffBounds`, and `U' ≤ −(λ a₀/2) e^{−λs}` near `+∞` (`correctorCoeffBounds_wave`).
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Real

theorem nonneg_of_le_mul_exp {x K e : ℝ} (hx : 0 ≤ x) (he : 0 < e) (h : x ≤ K * e) : 0 ≤ K := by
  by_contra hK
  have : K * e < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hK) he
  linarith

/-- The six bounds of `CorrectorCoeffBounds` at one point, for numbers. -/
private theorem coef_point {lam a r β C K₁ K₂ Cω a₀ u v u' v' E Eε Eθ ν K : ℝ}
    (hE : 0 < E) (hEθ : 0 < Eθ) (hν0 : 0 ≤ ν) (hEε : Eε ≤ E) (hEl : E ≤ Eθ)
    (hνθ : ν ≤ Cω * Eθ) (ha0 : 0 ≤ a) (hr : 0 < r) (hβ : 0 < β) (hla : 0 ≤ lam * a₀)
    (hC : 0 ≤ C) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hCω : 0 ≤ Cω)
    (hu : 0 < u) (huC : u ≤ C * E) (hv0 : 0 < v) (hv1 : v < 1) (hv' : 0 < v')
    (hT1 : |u' + lam * a₀ * E| ≤ K₁ * Eε) (hT2a : v' ≤ K₂ * ν) (hT2b : 1 - v ≤ K₂ * ν)
    (hK : K = (lam * a₀ + K₁) + K₂ + (2 * C + a * K₂ * Cω) + a * C + r * β +
      r * (β * C + 2 * K₂ * Cω)) :
    |u'| ≤ K * E ∧ |v'| ≤ K * ν ∧ |2 * u - a * (1 - v)| ≤ K * Eθ ∧ |a * u| ≤ K * E ∧
      |r * β * v| ≤ K ∧ |r * (β * u - 2 * (1 - v))| ≤ K * Eθ := by
  have n1 : 0 ≤ a * K₂ * Cω := mul_nonneg (mul_nonneg ha0 hK₂) hCω
  have n2 : 0 ≤ a * C := mul_nonneg ha0 hC
  have n3 : 0 ≤ r * β := (mul_pos hr hβ).le
  have n4 : 0 ≤ r * (β * C + 2 * K₂ * Cω) :=
    mul_nonneg hr.le (add_nonneg (mul_nonneg hβ.le hC) (mul_nonneg (by linarith) hCω))
  have k1 : lam * a₀ + K₁ ≤ K := by rw [hK]; linarith
  have k2 : K₂ ≤ K := by rw [hK]; linarith
  have k3 : 2 * C + a * K₂ * Cω ≤ K := by rw [hK]; linarith
  have k4 : a * C ≤ K := by rw [hK]; linarith
  have k5 : r * β ≤ K := by rw [hK]; linarith
  have k6 : r * (β * C + 2 * K₂ * Cω) ≤ K := by rw [hK]; linarith
  have uθ : u ≤ C * Eθ := huC.trans (mul_le_mul_of_nonneg_left hEl hC)
  have wθ : 1 - v ≤ K₂ * Cω * Eθ := by
    have := mul_le_mul_of_nonneg_left hνθ hK₂
    calc 1 - v ≤ K₂ * ν := hT2b
      _ ≤ K₂ * (Cω * Eθ) := this
      _ = K₂ * Cω * Eθ := by ring
  have w0 : 0 ≤ 1 - v := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := abs_le.1 hT1
    have h2 : K₁ * Eε ≤ K₁ * E := mul_le_mul_of_nonneg_left hEε hK₁
    have h3 : 0 ≤ lam * a₀ * E := mul_nonneg hla hE.le
    have h4 : |u'| ≤ (lam * a₀ + K₁) * E := by
      rw [abs_le]; constructor <;> nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_right k1 hE.le)
  · rw [abs_of_pos hv']; exact hT2a.trans (mul_le_mul_of_nonneg_right k2 hν0)
  · have h1 : a * (1 - v) ≤ a * (K₂ * Cω * Eθ) := mul_le_mul_of_nonneg_left wθ ha0
    have h2 : 0 ≤ a * (1 - v) := mul_nonneg ha0 w0
    have h4 : |2 * u - a * (1 - v)| ≤ (2 * C + a * K₂ * Cω) * Eθ := by
      rw [abs_le]; constructor <;> nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_right k3 hEθ.le)
  · rw [abs_of_nonneg (mul_nonneg ha0 hu.le)]
    have h1 : a * u ≤ a * (C * E) := mul_le_mul_of_nonneg_left huC ha0
    calc a * u ≤ a * C * E := by linarith [show a * (C * E) = a * C * E by ring]
      _ ≤ K * E := mul_le_mul_of_nonneg_right k4 hE.le
  · rw [abs_of_pos (mul_pos (mul_pos hr hβ) hv0)]
    have : r * β * v ≤ r * β * 1 := mul_le_mul_of_nonneg_left hv1.le n3
    linarith
  · have h1 : β * u ≤ β * (C * Eθ) := mul_le_mul_of_nonneg_left uθ hβ.le
    have h2 : 0 ≤ β * u := mul_nonneg hβ.le hu.le
    have h4 : |β * u - 2 * (1 - v)| ≤ (β * C + 2 * K₂ * Cω) * Eθ := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hr]
    calc r * |β * u - 2 * (1 - v)| ≤ r * ((β * C + 2 * K₂ * Cω) * Eθ) :=
          mul_le_mul_of_nonneg_left h4 hr.le
      _ = r * (β * C + 2 * K₂ * Cω) * Eθ := by ring
      _ ≤ K * Eθ := mul_le_mul_of_nonneg_right k6 hEθ.le

/-- `U' ≤ −(λa₀/2) e^{−λs}` from the asymptotics of `U` and `K₁ e^{−εs} ≤ λa₀/2`. -/
private theorem neg_point {lam a₀ K₁ ε s u' : ℝ}
    (hT1 : |u' + lam * a₀ * exp (-(lam * s))| ≤ K₁ * exp (-((lam + ε) * s)))
    (h4 : K₁ * exp (-(ε * s)) ≤ lam * a₀ / 2) :
    u' ≤ -(lam * a₀ / 2 * exp (-(lam * s))) := by
  have he : exp (-((lam + ε) * s)) = exp (-(ε * s)) * exp (-(lam * s)) := by
    rw [← exp_add]; ring_nf
  have hE := exp_pos (-(lam * s))
  have h5 : K₁ * exp (-((lam + ε) * s)) ≤ lam * a₀ / 2 * exp (-(lam * s)) := by
    rw [he, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h4 hE.le
  have := (abs_le.1 hT1).2
  linarith

theorem correctorCoeffBounds_wave {r a β lam γ : ℝ} {U V : ℝ → ℝ} (ha0 : 0 ≤ a)
    (hr : 0 < r) (hβ : 0 < β)
    (hlam : 0 < lam) (hγ : 0 < γ) (hU : ∀ x, 0 < U x) (hV : ∀ x, 0 < V x ∧ V x < 1)
    (hV' : ∀ x, 0 < deriv V x)
    {C ξs : ℝ} (hb : ∀ ξ, ξs ≤ ξ → U ξ ≤ C * exp (-(lam * ξ)))
    {a₀ ε K₁ ξ₁ : ℝ} (ha₀ : 0 < a₀) (hε : 0 < ε)
    (hT1 : ∀ ξ, ξ₁ ≤ ξ →
      |deriv U ξ + lam * a₀ * exp (-(lam * ξ))| ≤ K₁ * exp (-((lam + ε) * ξ)))
    {ξ₂ K₂ : ℝ}
    (hT2 : ∀ ξ, ξ₂ ≤ ξ → deriv V ξ ≤ K₂ * nuStar lam γ ξ ∧ 1 - V ξ ≤ K₂ * nuStar lam γ ξ) :
    ∃ θ K X₀, 0 < θ ∧ 0 ≤ K ∧ 0 ≤ X₀ ∧
      CorrectorCoeffBounds lam γ θ K X₀ (deriv U) (deriv V) (fun s => 2 * U s - a * (1 - V s))
        (fun s => a * U s) (fun s => r * β * V s) (fun s => r * (β * U s - 2 * (1 - V s))) ∧
      ∀ s, X₀ ≤ s → deriv U s ≤ -(lam * a₀ / 2 * exp (-(lam * s))) := by
  obtain ⟨Cω, μ, hCω, hμ, hω⟩ := weightQ_le_exp hlam hγ
  have hθ : 0 < min lam μ := lt_min hlam hμ
  have hC : 0 ≤ C := nonneg_of_le_mul_exp (hU ξs).le (exp_pos _) (hb ξs le_rfl)
  have hK₁ : 0 ≤ K₁ := nonneg_of_le_mul_exp (abs_nonneg _) (exp_pos _) (hT1 ξ₁ le_rfl)
  have hK₂ : 0 ≤ K₂ := nonneg_of_le_mul_exp (hV' (max ξ₂ 0)).le
    (lt_of_lt_of_le (exp_pos _) (exp_le_nuStar (le_max_right _ _)))
    (hT2 (max ξ₂ 0) (le_max_left _ _)).1
  obtain ⟨ξ₄, -, hξ₄⟩ := eventually_small (K := K₁) (ξ₀ := (0 : ℝ)) hε
    (by positivity : 0 < lam * a₀ / 2)
  obtain ⟨X₀, hX0, hXs, hX1, hX2, hX4⟩ : ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ξs ≤ X₀ ∧ ξ₁ ≤ X₀ ∧ ξ₂ ≤ X₀ ∧
      ξ₄ ≤ X₀ :=
    ⟨max (max (max 0 ξs) (max ξ₁ ξ₂)) ξ₄,
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      le_max_right _ _⟩
  have hla : 0 ≤ lam * a₀ := (mul_pos hlam ha₀).le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (lam * a₀ + K₁) + K₂ + (2 * C + a * K₂ * Cω) + a * C + r * β +
      r * (β * C + 2 * K₂ * Cω) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have n1 : 0 ≤ a * K₂ * Cω := mul_nonneg (mul_nonneg ha0 hK₂) hCω
    have n2 : 0 ≤ a * C := mul_nonneg ha0 hC
    have n3 : 0 ≤ r * β := (mul_pos hr hβ).le
    have n4 : 0 ≤ r * (β * C + 2 * K₂ * Cω) :=
      mul_nonneg hr.le (add_nonneg (mul_nonneg hβ.le hC) (mul_nonneg (by linarith) hCω))
    rw [hK]; linarith
  refine ⟨min lam μ, K, X₀, hθ, hK0, hX0, fun s hs => ?_, fun s hs =>
    neg_point (hT1 s (hX1.trans hs)) (hξ₄ s (hX4.trans hs))⟩
  have hs0 : 0 ≤ s := hX0.trans hs
  have hEl : exp (-(lam * s)) ≤ exp (-(min lam μ * s)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0))
  have hEμ : exp (-(μ * s)) ≤ exp (-(min lam μ * s)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0))
  have hEε : exp (-((lam + ε) * s)) ≤ exp (-(lam * s)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hs0))
  have hν : nuStar lam γ s ≤ Cω * exp (-(min lam μ * s)) :=
    (nuStar_le_weightQ hs0).trans ((hω s hs0).trans (mul_le_mul_of_nonneg_left hEμ hCω))
  obtain ⟨hV's, hWs⟩ := hT2 s (hX2.trans hs)
  exact coef_point (exp_pos _) (exp_pos _) (nuStar_nonneg hs0) hEε hEl hν ha0 hr hβ hla hC
    hK₁ hK₂ hCω (hU s) (hb s (hXs.trans hs)) (hV s).1 (hV s).2 (hV' s) (hT1 s (hX1.trans hs))
    hV's hWs hK

end ReactionDiffusionLib.LV
