/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVICompare
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.IsRhoNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Sigma3

/-!
# Every solution of (1.9) vanishes on `[0, α₃ √(1 - a₃₂)]`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Proposition 6.1, p. 41: "`s_nlp ≥ α₃ √(1 − a₃₂)`", where
`α₃ = 2√(d₃r₃)`. The paper compares `ρ_nlp` with an explicit super-solution (Step 1); here the
envelope bound `IsSpeedSub.le_sq_div_sub` gives the vanishing directly, for every solution
`ρ` of (1.9) (no uniqueness is used), provided `α₃ √(1 − a₃₂) < c₂`, which holds under the
hypothesis `σ₃(λ) < c₂` of Theorem C (`sqrt_lt_c₂_of_sigma3_lt`).

* `calR_locBdd`, `calR_eq_of_lt`: the coefficient `𝓡` is bounded, and `r₃(1 − a₃₂)` below `c₂`;
* `IsRhoNlp.eq_zero_of_le`: `ρ = 0` on `[0, 2√(d₃r₃(1 − a₃₂))]`;
* `IsRhoNlp.bddAbove_zeroSet`, `IsRhoNlp.le_sSup_zeroSet`: the zero set is bounded and its
  supremum is at least `2√(d₃r₃(1 − a₃₂))`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

theorem abs_calR_le (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (s : ℝ) :
    |calR r₃ a₃₁ a₃₂ c₁ c₂ s| ≤ r₃ * (1 + a₃₁ + a₃₂) := by
  unfold calR
  have h1 : (Set.Icc c₂ c₁).indicator (fun _ => (1 : ℝ)) s ∈ Icc (0 : ℝ) 1 := by
    by_cases hs : s ∈ Set.Icc c₂ c₁ <;> simp [hs]
  have h2 : (Set.Iic c₂).indicator (fun _ => (1 : ℝ)) s ∈ Icc (0 : ℝ) 1 := by
    by_cases hs : s ∈ Set.Iic c₂ <;> simp [hs]
  set i₁ := (Set.Icc c₂ c₁).indicator (fun _ => (1 : ℝ)) s
  set i₂ := (Set.Iic c₂).indicator (fun _ => (1 : ℝ)) s
  have e1 : a₃₁ * i₁ ≤ a₃₁ := mul_le_of_le_one_right ha₃₁.le h1.2
  have e2 : a₃₂ * i₂ ≤ a₃₂ := mul_le_of_le_one_right ha₃₂.le h2.2
  have e3 : 0 ≤ a₃₁ * i₁ := mul_nonneg ha₃₁.le h1.1
  have e4 : 0 ≤ a₃₂ * i₂ := mul_nonneg ha₃₂.le h2.1
  rw [abs_mul, abs_of_pos hr₃]
  gcongr
  rw [abs_le]
  constructor <;> linarith

theorem calR_locBdd (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂) (Ω : Set ℝ) :
    LocBdd (calR r₃ a₃₁ a₃₂ c₁ c₂) Ω :=
  fun _ _ => ⟨_, Eventually.of_forall (abs_calR_le hr₃ ha₃₁ ha₃₂)⟩

theorem calR_eq_of_lt {s : ℝ} (hs : s < c₂) : calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₂) := by
  unfold calR
  have h1 : s ∉ Set.Icc c₂ c₁ := fun h => absurd h.1 (not_le.2 hs)
  have h2 : s ∈ Set.Iic c₂ := hs.le
  simp [h1, h2]

/-- **Vanishing on `[0, 2√(d₃r₃(1 − a₃₂))]`** (Proposition 6.1, p. 41, first claim, for every
solution). -/
theorem IsRhoNlp.eq_zero_of_le (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha₃₂ : 0 < a₃₂)
    (hc : 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) < c₂) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂))) : ρ s = 0 := by
  obtain ⟨hnn, hsol, h0, -⟩ := h
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · exact h0
  refine le_antisymm ?_ (hnn s hs0)
  by_contra hpos
  push Not at hpos
  have hsc : s < c₂ := lt_of_le_of_lt hs hc
  have hm : ∀ᶠ t in 𝓝[≠] s, r₃ * (1 - a₃₂) ≤ calR r₃ a₃₁ a₃₂ c₁ c₂ t := by
    have : ∀ᶠ t in 𝓝 s, t < c₂ := eventually_lt_nhds hsc
    filter_upwards [nhdsWithin_le_nhds this] with t ht
    rw [calR_eq_of_lt ht]
  have key := (isSpeedVISolution_iff.1 hsol).2.2.le_sq_div_sub hd₃ isOpen_Ioi
    (calR_locBdd hr₃ ha₃₁ ha₃₂ _) hs0' hpos hm
  have hsq : s ^ 2 ≤ 4 * (d₃ * r₃ * (1 - a₃₂)) := by
    have h1 : s ^ 2 ≤ (2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂))) ^ 2 :=
      pow_le_pow_left₀ hs0 hs 2
    by_cases hneg : 0 ≤ d₃ * r₃ * (1 - a₃₂)
    · rw [mul_pow, Real.sq_sqrt hneg] at h1; linarith
    · push Not at hneg
      have h0 : Real.sqrt (d₃ * r₃ * (1 - a₃₂)) = 0 := Real.sqrt_eq_zero'.2 hneg.le
      have : s ≤ 0 := by linarith [h0 ▸ hs]
      linarith
  have : s ^ 2 / (4 * d₃) ≤ r₃ * (1 - a₃₂) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- The zero set of a solution of (1.9) is bounded above (`ρ(s)/s → λ > 0`). -/
theorem IsRhoNlp.bddAbove_zeroSet (hlam : 0 < lam) (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    BddAbove {s | 0 ≤ s ∧ ρ s = 0} := by
  obtain ⟨-, -, -, htend⟩ := h
  have hev : ∀ᶠ s in atTop, 0 < ENNReal.ofReal (ρ s / s) := htend.eventually (lt_mem_nhds hlam)
  obtain ⟨S, hS⟩ := (hev.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨S, fun s ⟨_, hs⟩ => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 := (hS s hlt.le).1
  rw [hs, zero_div, ENNReal.ofReal_zero] at h1
  exact lt_irrefl _ h1

/-- **`s_nlp ≥ α₃ √(1 − a₃₂)`** (Proposition 6.1, p. 41) for every solution `ρ` of (1.9). -/
theorem IsRhoNlp.le_sSup_zeroSet (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hlam : 0 < lam) (hc : 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) < c₂)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) ≤ sSup {s | 0 ≤ s ∧ ρ s = 0} :=
  le_csSup (IsRhoNlp.bddAbove_zeroSet hlam h)
    ⟨by positivity, IsRhoNlp.eq_zero_of_le hd₃ hr₃ ha₃₁ ha₃₂ hc h (by positivity) le_rfl⟩

/-- `2√(d₃r₃) ≤ σ₃(λ)` ((1.7), p. 4: arithmetic–geometric mean). -/
theorem two_sqrt_le_sigma3 (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (hlam : 0 < lam) :
    2 * Real.sqrt (d₃ * r₃) ≤ sigma3 d₃ r₃ lam := by
  unfold sigma3
  split_ifs with hlt
  · have hfin : lam ≠ ⊤ := ne_top_of_lt hlt
    set l := lam.toReal with hl
    have hl0 : 0 < l := ENNReal.toReal_pos hlam.ne' hfin
    have hx : 0 ≤ d₃ * l + r₃ / l := by positivity
    have hsq : 4 * (d₃ * r₃) ≤ (d₃ * l + r₃ / l) ^ 2 := by
      have : (d₃ * l + r₃ / l) ^ 2 - 4 * (d₃ * r₃) = (d₃ * l - r₃ / l) ^ 2 := by
        field_simp; ring
      nlinarith [sq_nonneg (d₃ * l - r₃ / l)]
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hx, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h
  · exact le_rfl

/-- Under `σ₃(λ) < c₂` (Theorem C), `2√(d₃r₃(1 − a₃₂)) < c₂`. -/
theorem sqrt_lt_c₂_of_sigma3_lt (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₂ : 0 < a₃₂)
    (hlam : 0 < lam) (hσ : sigma3 d₃ r₃ lam < c₂) :
    2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) < c₂ := by
  have h1 := two_sqrt_le_sigma3 hd₃ hr₃ hlam
  have h2 : Real.sqrt (d₃ * r₃ * (1 - a₃₂)) ≤ Real.sqrt (d₃ * r₃) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_pos hd₃ hr₃])
  linarith

end LiuLiuLam.Internal
