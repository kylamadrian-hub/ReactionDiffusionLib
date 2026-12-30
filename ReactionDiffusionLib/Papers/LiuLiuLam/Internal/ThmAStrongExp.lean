/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IPair
import ReactionDiffusionLib.LVTravelingWaves.LVWaveSpeedTailBounds
import ReactionDiffusionLib.Foundations.LinearODETools.AntitoneGlueChoices

/-!
# A wave pair with an exponential tail for strong competition (`b ≥ 1`)

Tools for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma A.2 when
`a₂₃ ≥ 1 − a₂₁`. Let `(U, V)` be a strictly monotone wave of the standard Lotka–Volterra system
with `0 < a < 1 ≤ b` at a speed `c > 0` (no information on the decay rate of `U` is needed),
let `c' > c` and let `λ > 0` with `λ² − c'λ + 1 − a < 0`. For `Q = (1 + a)/2`, `p > 0` small,
`θ = Qp` and `η > 0` small (after `p`), the pair
`Ū = (1 + θ)U + ηe^{−λξ}`, `V̲ = V − p`
is, at speed `c'`, a super-solution in `u` everywhere and a sub-solution in `v` wherever
`V > p` (`exists_expPair`). When `b = 1` this uses `1 − U ≤ V` on a left half-line
(hypothesis `hkey`). The exponential term gives `Ū` the tail `ηe^{−λξ}` with any `λ` between the
roots of `λ² − c'λ + 1 − a`, whatever the tail of `U`.
-/

public section

namespace LiuLiuLam.Internal.ThmAStrong

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.LV ReactionDiffusionLib.ODE
  LiuLiuLam.Internal.PartI

variable {d r a b : ℝ}

/-- **The pair with an exponential tail for `b ≥ 1`** (see the module docstring). The `u`- and
`v`-inequalities are written with the derivatives of `Ū` expanded. -/
theorem exists_expPair (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb1 : 1 ≤ b) {c c' lam : ℝ}
    {U V : ℝ → ℝ} (hw : IsLVTravelingWave d r a b c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) (hc : 0 < c) (hcc : c < c')
    (hlam : 0 < lam) (hδ : lam ^ 2 - c' * lam + (1 - a) < 0)
    (hkey : b = 1 → ∃ ξk, ∀ ξ, ξ ≤ ξk → 1 - U ξ ≤ V ξ) :
    ∃ p θ η : ℝ, 0 < p ∧ p ≤ 1 / 4 ∧ 0 < θ ∧ 0 < η ∧
      (∀ ξ, ((1 + θ) * deriv (deriv U) ξ + η * (lam ^ 2 * exp (-(lam * ξ)))) +
          c' * ((1 + θ) * deriv U ξ + η * (-lam * exp (-(lam * ξ)))) +
          ((1 + θ) * U ξ + η * exp (-(lam * ξ))) *
            (1 - ((1 + θ) * U ξ + η * exp (-(lam * ξ))) - a * (V ξ - p)) ≤ 0) ∧
      (∀ ξ, p < V ξ → 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
          r * (V ξ - p) * (1 - (V ξ - p) - b * ((1 + θ) * U ξ + η * exp (-(lam * ξ))))) := by
  obtain ⟨hUa, hVs, hbU, hbV⟩ := lvWave_bounds hw hmono
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb1]
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb1]
  have hU0 : ∀ ξ, 0 < U ξ := fun ξ => (hbU ξ).1
  have hU1 : ∀ ξ, U ξ < 1 := fun ξ => hus ▸ (hbU ξ).2
  have hV0 : ∀ ξ, 0 < V ξ := fun ξ => hvs ▸ (hbV ξ).1
  have hV1 : ∀ ξ, V ξ < 1 := fun ξ => (hbV ξ).2
  have hUbot : Tendsto U atBot (𝓝 1) := hus ▸ hw.2.2.2.2.1
  have hVbot : Tendsto V atBot (𝓝 0) := hvs ▸ hw.2.2.2.2.2.1
  have hUeq := hw.2.2.1
  have hVeq := hw.2.2.2.1
  have hb0 : 0 < b := by linarith
  set δ := -(lam ^ 2 - c' * lam + (1 - a)) with hδd
  have hδ0 : 0 < δ := by rw [hδd]; linarith
  set Q := (1 + a) / 2 with hQd
  have hQa : a < Q := by rw [hQd]; linarith
  have hQ1 : Q < 1 := by rw [hQd]; linarith
  have hQ0 : 0 < Q := by linarith
  have hcc0 : 0 < c' - c := by linarith
  -- the left cut for `u`: `a ≤ QU`
  obtain ⟨ξL, hξL⟩ := eventually_atBot.1
    (hUbot.eventually (lt_mem_nhds (show a / Q < 1 by rw [div_lt_one hQ0]; exact hQa)))
  have hL : ∀ ξ, ξ ≤ ξL → a ≤ Q * U ξ := fun ξ hξ => by
    have := hξL ξ hξ
    rw [div_lt_iff₀ hQ0] at this
    linarith
  obtain ⟨μ₀, hμ₀, hμ⟩ := lvWave_ratio_lower ha1 hc hw hmono (fun ξ => (hU1 ξ).le) ξL
  -- the right cut for `u`: `a(1 − V) ≤ δ/4`
  obtain ⟨ξV, hξV⟩ := eventually_atTop.1
    (hw.2.2.2.2.2.2.2.eventually (lt_mem_nhds (show 1 - δ / (4 * a) < 1 by
      have : 0 < δ / (4 * a) := by positivity
      linarith)))
  -- the left cut for `v`
  obtain ⟨ξ₁, κE, hκE, hξ₁⟩ : ∃ ξ₁ κE : ℝ, 0 < κE ∧ ∀ ξ, ξ ≤ ξ₁ → ∀ p, 0 < p → p < V ξ →
      κE * (V ξ - p) ≤ -1 + V ξ + b * U ξ + (V ξ - p) * (1 - b * Q * U ξ) := by
    rcases eq_or_lt_of_le hb1 with hb | hb
    · obtain ⟨ξk, hk⟩ := hkey hb.symm
      refine ⟨ξk, 1 - Q, by linarith, fun ξ hξ p hp hpV => ?_⟩
      have h1 := hk ξ hξ
      rw [← hb]
      have : (V ξ - p) * (1 - Q) ≤ (V ξ - p) * (1 - 1 * Q * U ξ) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hU1 ξ]) (by linarith)
      linarith
    · set δ₁ := (b - 1) / (2 * b * (1 + Q)) with hδ₁
      have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; exact div_pos (by linarith) (by positivity)
      obtain ⟨ξ₁, hξ₁⟩ := eventually_atBot.1
        ((hUbot.eventually (lt_mem_nhds (show 1 - δ₁ < 1 by linarith))).and
          (hVbot.eventually (gt_mem_nhds hδ₁0)))
      refine ⟨ξ₁, (b - 1) / 2, by linarith, fun ξ hξ p hp hpV => ?_⟩
      obtain ⟨hUδ, hVδ⟩ := hξ₁ ξ hξ
      have hVp : 0 < V ξ - p := by linarith
      have h2 : -(b * Q) ≤ 1 - b * Q * U ξ := by
        have : b * Q * U ξ ≤ b * Q := mul_le_of_le_one_right (by positivity) (hU1 ξ).le
        linarith
      have h3 : (V ξ - p) * (-(b * Q)) ≤ (V ξ - p) * (1 - b * Q * U ξ) :=
        mul_le_mul_of_nonneg_left h2 hVp.le
      have h4 : (V ξ - p) * (b * Q) ≤ δ₁ * (b * Q) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : b * (1 - δ₁) ≤ b * U ξ := mul_le_mul_of_nonneg_left hUδ.le (by linarith)
      have hδe : δ₁ * (2 * b * (1 + Q)) = b - 1 := by
        rw [hδ₁]; field_simp
      have h6 : (b - 1) / 2 * (V ξ - p) ≤ (b - 1) / 2 := by
        have : V ξ - p ≤ 1 := by linarith [hV1 ξ]
        nlinarith
      nlinarith [hV0 ξ]
  -- the right cut for `v`
  obtain ⟨ξ₂, hξ₂⟩ := eventually_atTop.1
    ((hw.2.2.2.2.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * (b * Q + 1)) by
      positivity))).and (hw.2.2.2.2.2.2.2.eventually (lt_mem_nhds (show (3 : ℝ) / 4 < 1 by
      norm_num))))
  obtain ⟨n₀, hn₀, hn⟩ := exists_pos_le_on_Icc (f := deriv V)
    (hw.2.1.continuous_deriv (by norm_num)) (fun x => (hmono x).2) ξ₁ ξ₂
  -- `p`
  obtain ⟨p, ⟨hp0, hp4⟩, hpa, hpδ, hpr⟩ :=
    ((eventually_pos_le (show (0 : ℝ) < 1 / 4 by norm_num)).and
      ((eventually_mul_le a (half_pos (mul_pos hcc0 hμ₀))).and
        ((eventually_mul_le a (show 0 < δ / 4 by positivity)).and
          (eventually_mul_le (r * (1 + b * Q)) (half_pos (mul_pos hcc0 hn₀)))))).exists
  -- `ξ_p`: `V(ξ_p) < p`
  obtain ⟨ξp, hξp⟩ := eventually_atBot.1 (hVbot.eventually (gt_mem_nhds hp0))
  have hpξ : ∀ ξ, p < V ξ → ξp < ξ := fun ξ hξ => by
    by_contra h
    push Not at h
    have := hVs.monotone h
    linarith [hξp ξp le_rfl]
  -- `η`
  have hUV0 : 0 < U ξV := hU0 ξV
  obtain ⟨η, ⟨hη0, -⟩, hη1, hη2, hη3, hη4⟩ :=
    ((eventually_pos_le one_pos).and
      ((eventually_mul_le (2 * a * exp (-(lam * ξL)))
          (show 0 < U ξV * ((c' - c) * μ₀ / 2) by positivity)).and
        ((eventually_mul_le (b * exp (-(lam * ξp))) (mul_pos hp0 hκE)).and
          ((eventually_mul_le (r * b * exp (-(lam * ξ₁))) (half_pos (mul_pos hcc0 hn₀))).and
            (eventually_mul_le (b * exp (-(lam * ξ₂))) (show 0 < p / 8 by positivity)))))).exists
  refine ⟨p, Q * p, η, hp0, hp4, by positivity, hη0, fun ξ => ?_, fun ξ hpV => ?_⟩
  · -- the `u`-component
    have e := hUeq ξ
    set E := exp (-(lam * ξ)) with hE
    have hE0 : 0 < E := exp_pos _
    set P := (1 + Q * p) * U ξ + η * E with hP
    have hP0 : 0 ≤ P := by have := hU0 ξ; positivity
    have key : ((1 + Q * p) * deriv (deriv U) ξ + η * (lam ^ 2 * E)) +
        c' * ((1 + Q * p) * deriv U ξ + η * (-lam * E)) + P * (1 - P - a * (V ξ - p)) =
        (1 + Q * p) * (c' - c) * deriv U ξ + η * E * (a * (1 - V ξ) - U ξ - δ) +
          P * (a * p - Q * p * U ξ - η * E) := by
      rw [hP, hδd]; linear_combination (1 + Q * p) * e
    rw [key]
    have hm := (hmono ξ).1
    by_cases hξ : ξ ≤ ξL
    · have h1 : (1 + Q * p) * (c' - c) * deriv U ξ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hm.le
      have hQU := hL ξ hξ
      have h2 : η * E * (a * (1 - V ξ) - U ξ - δ) ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
        have h4 : a * (1 - V ξ) ≤ a := by
          have := mul_le_mul_of_nonneg_left (show 1 - V ξ ≤ 1 by linarith [hV0 ξ]) ha0.le
          linarith
        have h5 : Q * U ξ ≤ U ξ := mul_le_of_le_one_left (hU0 ξ).le hQ1.le
        linarith
      have h3 : P * (a * p - Q * p * U ξ - η * E) ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos hP0 ?_
        have h4 : p * a ≤ p * (Q * U ξ) := mul_le_mul_of_nonneg_left hQU hp0.le
        have h5 : 0 ≤ η * E := by positivity
        have e5 : Q * p * U ξ = p * (Q * U ξ) := by ring
        linarith
      linarith
    · push Not at hξ
      have h1 := hμ ξ hξ.le
      have h5 : (1 + Q * p) * (c' - c) * (μ₀ * U ξ) ≤ (1 + Q * p) * (c' - c) * (-deriv U ξ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : P * (a * p - Q * p * U ξ - η * E) ≤ P * (a * p) := by
        refine mul_le_mul_of_nonneg_left ?_ hP0
        have : 0 ≤ Q * p * U ξ := by have := hU0 ξ; positivity
        have : 0 ≤ η * E := by positivity
        linarith
      have hPe : P * (a * p) = (1 + Q * p) * U ξ * (a * p) + η * E * (a * p) := by
        rw [hP]; ring
      have hU' : (1 + Q * p) * U ξ * (a * p) ≤ (1 + Q * p) * U ξ * ((c' - c) * μ₀ / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpa]) (by have := hU0 ξ; positivity)
      by_cases hξV' : ξV ≤ ξ
      · have hVξ := hξV ξ hξV'
        have h6 : a * (1 - V ξ) ≤ δ / 4 := by
          have := mul_lt_mul_of_pos_left hVξ ha0
          have e2 : a * (1 - δ / (4 * a)) = a - δ / 4 := by field_simp
          linarith
        have h7 : η * E * (a * (1 - V ξ) - U ξ - δ) + η * E * (a * p) ≤ 0 := by
          have : η * E * (a * (1 - V ξ) - U ξ - δ + a * p) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hU0 ξ])
          linarith
        have h8 : 0 ≤ (1 + Q * p) * U ξ * ((c' - c) * μ₀ / 2) := by
          have := hU0 ξ; positivity
        linarith
      · push Not at hξV'
        have hUξ : U ξV ≤ U ξ := hUa.antitone hξV'.le
        have hEL : E ≤ exp (-(lam * ξL)) := exp_le_exp.2
          (neg_le_neg (mul_le_mul_of_nonneg_left hξ.le hlam.le))
        have h7 : η * E * (a * (1 - V ξ) - U ξ - δ) + η * E * (a * p) ≤
            η * (2 * a * exp (-(lam * ξL))) := by
          have h8 : a * (1 - V ξ) - U ξ - δ + a * p ≤ 2 * a := by
            have : a * (1 - V ξ) ≤ a := by
              have := mul_le_mul_of_nonneg_left (show 1 - V ξ ≤ 1 by linarith [hV0 ξ]) ha0.le
              linarith
            have : a * p ≤ a := by
              have := mul_le_mul_of_nonneg_left (show p ≤ 1 by linarith) ha0.le
              linarith
            linarith [hU0 ξ]
          have h9 : η * E * (a * (1 - V ξ) - U ξ - δ + a * p) ≤ η * E * (2 * a) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
          have h10 : η * E * (2 * a) ≤ η * exp (-(lam * ξL)) * (2 * a) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEL hη0.le) (by positivity)
          linarith
        have h11 : U ξV * ((c' - c) * μ₀ / 2) ≤ (1 + Q * p) * U ξ * ((c' - c) * μ₀ / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : U ξ ≤ (1 + Q * p) * U ξ := le_mul_of_one_le_left (hU0 ξ).le (by
            have := mul_pos hQ0 hp0; linarith)
          linarith
        have e3 : (1 + Q * p) * (c' - c) * (μ₀ * U ξ) =
            2 * ((1 + Q * p) * U ξ * ((c' - c) * μ₀ / 2)) := by ring
        linarith
  · -- the `v`-component
    have e := hVeq ξ
    set E := exp (-(lam * ξ)) with hE
    have hE0 : 0 < E := exp_pos _
    set F := -1 + V ξ + b * U ξ + (V ξ - p) * (1 - b * Q * U ξ) with hF
    have key : d * deriv (deriv V) ξ + c' * deriv V ξ +
        r * (V ξ - p) * (1 - (V ξ - p) - b * ((1 + Q * p) * U ξ + η * E)) =
        (c' - c) * deriv V ξ + r * (p * F - b * (V ξ - p) * (η * E)) := by
      rw [hF]; linear_combination e
    rw [key]
    have hV' := (hmono ξ).2
    have hVp : 0 < V ξ - p := by linarith
    have hVp1 : V ξ - p ≤ 1 := by linarith [hV1 ξ]
    have hUξ0 := hU0 ξ
    have hUξ1 := hU1 ξ
    have hξp' := hpξ ξ hpV
    have h3 := mul_nonneg hcc0.le hV'.le
    by_cases hI : ξ₁ ≤ ξ ∧ ξ ≤ ξ₂
    · -- the middle
      have hF0 : -(1 + b * Q) ≤ F := by
        have h1 : -(b * Q) ≤ 1 - b * Q * U ξ := by
          have : b * Q * U ξ ≤ b * Q := mul_le_of_le_one_right (by positivity) hUξ1.le
          linarith
        have h2 : (V ξ - p) * (-(b * Q)) ≥ -(b * Q) := by
          have := mul_le_mul_of_nonneg_right hVp1 (mul_pos hb0 hQ0).le
          linarith only [this]
        have h3 : (V ξ - p) * (-(b * Q)) ≤ (V ξ - p) * (1 - b * Q * U ξ) :=
          mul_le_mul_of_nonneg_left h1 hVp.le
        have h4 : 0 ≤ b * U ξ := mul_nonneg hb0.le hUξ0.le
        rw [hF]; linarith [hV0 ξ]
      have hn' : (c' - c) * n₀ ≤ (c' - c) * deriv V ξ :=
        mul_le_mul_of_nonneg_left (hn ξ hI) hcc0.le
      have hEm : E ≤ exp (-(lam * ξ₁)) := exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left hI.1 hlam.le))
      have hbE : b * (V ξ - p) * (η * E) ≤ η * (b * exp (-(lam * ξ₁))) := by
        have h1 : b * (V ξ - p) * (η * E) ≤ b * 1 * (η * E) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVp1 hb0.le) (by positivity)
        have h2 : η * E ≤ η * exp (-(lam * ξ₁)) := mul_le_mul_of_nonneg_left hEm hη0.le
        have h3 := mul_le_mul_of_nonneg_left h2 hb0.le
        linarith only [h1, h3]
      have h4 : r * p * (-(1 + b * Q)) ≤ r * p * F :=
        mul_le_mul_of_nonneg_left hF0 (by positivity)
      have h5 : r * (b * (V ξ - p) * (η * E)) ≤ r * (η * (b * exp (-(lam * ξ₁)))) :=
        mul_le_mul_of_nonneg_left hbE hr.le
      have e4 : r * (η * (b * exp (-(lam * ξ₁)))) = η * (r * b * exp (-(lam * ξ₁))) := by ring
      linarith
    · by_cases h1 : ξ ≤ ξ₁
      · -- behind
        have hF0 := hξ₁ ξ h1 p hp0 hpV
        have hEp : E ≤ exp (-(lam * ξp)) := exp_le_exp.2
          (neg_le_neg (mul_le_mul_of_nonneg_left hξp'.le hlam.le))
        have hbE : b * (η * E) ≤ p * κE := by
          have : b * (η * E) ≤ η * (b * exp (-(lam * ξp))) := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEp hη0.le) hb0.le
            linarith
          linarith
        have h4 : b * (V ξ - p) * (η * E) ≤ p * (κE * (V ξ - p)) := by
          have := mul_le_mul_of_nonneg_left hbE hVp.le
          linarith
        have h5 : p * (κE * (V ξ - p)) ≤ p * F := mul_le_mul_of_nonneg_left hF0 hp0.le
        have h6 : 0 ≤ r * (p * F - b * (V ξ - p) * (η * E)) := mul_nonneg hr.le (by linarith)
        linarith
      · -- ahead
        have h2 : ξ₂ ≤ ξ := by
          by_contra h2
          exact hI ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
        obtain ⟨hUs, hVs'⟩ := hξ₂ ξ h2
        have hbQU : b * Q * U ξ ≤ 1 / 4 := by
          have hk : 0 < 4 * (b * Q + 1) := by positivity
          rw [lt_div_iff₀ hk] at hUs
          linarith only [hUs, hUξ0]
        have h3' : (V ξ - p) * (3 / 4) ≤ (V ξ - p) * (1 - b * Q * U ξ) :=
          mul_le_mul_of_nonneg_left (by linarith) hVp.le
        have h4 : 0 ≤ b * U ξ := mul_nonneg hb0.le hUξ0.le
        have hF8 : 1 / 8 ≤ F := by rw [hF]; linarith
        have hE2 : E ≤ exp (-(lam * ξ₂)) := exp_le_exp.2
          (neg_le_neg (mul_le_mul_of_nonneg_left h2 hlam.le))
        have hbE : b * (V ξ - p) * (η * E) ≤ p / 8 := by
          have h5 : b * (V ξ - p) * (η * E) ≤ b * 1 * (η * E) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVp1 hb0.le) (by positivity)
          have h6 : η * E ≤ η * exp (-(lam * ξ₂)) := mul_le_mul_of_nonneg_left hE2 hη0.le
          have h7 := mul_le_mul_of_nonneg_left h6 hb0.le
          linarith only [h5, h7, hη4]
        have h5 : p * (1 / 8) ≤ p * F := mul_le_mul_of_nonneg_left hF8 hp0.le
        have h6 : 0 ≤ r * (p * F - b * (V ξ - p) * (η * E)) := mul_nonneg hr.le (by linarith)
        linarith

end LiuLiuLam.Internal.ThmAStrong

end
