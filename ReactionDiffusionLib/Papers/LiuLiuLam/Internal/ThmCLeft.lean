/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCMiddle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Solutions of (1.9) on `(0, c₂)`: the free boundary point from above

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Propositions C.1–C.2 (pp. 42–45): on `(0, c₂)` the coefficient is
`𝓡 = r₃(1 − a₃₂)` and `ρ_nlp = max(0, μ(s − s*))`, `s* = d₃μ + r₃(1 − a₃₂)/μ`, where `μ`
(`λ_nlp1` or `λ_nlp2`) is the smaller slope of the line through `(c₂, ρ_nlp(c₂))`.

* `zeroKink`: the smoothing `μ ((s − s*) + √((s − s*)² + ε²))/2` of `max(0, μ(s − s*))`, an
  exact super-solution when `d₃μ² ≤ r₃(1 − a₃₂)` (no rarefaction at `s*`);
* `IsRhoNlp.eq_zero_of_le_left`: if `ρ(c₂) ≤ ℓ_μ(c₂)` then every solution vanishes on `[0, s*]`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

/-- `μ ((s − s*) + √((s − s*)² + ε²))/2`, a smoothing of `max(0, μ (s − s*))`. -/
noncomputable def zeroKink (μ sStar ε : ℝ) (s : ℝ) : ℝ :=
  μ * ((s - sStar) + Real.sqrt ((s - sStar) ^ 2 + ε ^ 2)) / 2

theorem contDiff_zeroKink (μ sStar : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (zeroKink μ sStar ε) := by
  unfold zeroKink
  have h : ContDiff ℝ 1 fun s => Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) :=
    ContDiff.sqrt (by fun_prop) fun s => by positivity
  exact ((contDiff_const.mul ((contDiff_id.sub contDiff_const).add h)).div_const 2)

theorem hasDerivAt_zeroKink (μ sStar : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (zeroKink μ sStar ε)
      (μ * (1 + (s - sStar) / Real.sqrt ((s - sStar) ^ 2 + ε ^ 2)) / 2) s := by
  unfold zeroKink
  have hpos : (s - sStar) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s => (s - sStar) ^ 2 + ε ^ 2) (2 * (s - sStar)) s := by
    simpa using (((hasDerivAt_id s).sub_const sStar).fun_pow 2).add_const (ε ^ 2)
  have h2 := h1.sqrt hpos
  have h3 := ((((hasDerivAt_id s).sub_const sStar).add h2).const_mul μ).div_const 2
  have h4 := h3.congr_of_eventuallyEq
    (f₁ := fun s => μ * (s - sStar + Real.sqrt ((s - sStar) ^ 2 + ε ^ 2)) / 2)
    (Eventually.of_forall fun y => rfl)
  refine h4.congr_deriv ?_
  have hS : 0 < Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem zeroKink_ge (μ sStar ε s : ℝ) (hμ : 0 ≤ μ) :
    max 0 (μ * (s - sStar)) ≤ zeroKink μ sStar ε s := by
  unfold zeroKink
  have h1 : |s - sStar| ≤ Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have h2 := le_abs_self (s - sStar)
  have h3 := neg_abs_le (s - sStar)
  refine max_le ?_ ?_
  · have : 0 ≤ (s - sStar) + Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) := by linarith
    positivity
  · have : (s - sStar) ≤ ((s - sStar) + Real.sqrt ((s - sStar) ^ 2 + ε ^ 2)) / 2 := by linarith
    have := mul_le_mul_of_nonneg_left this hμ
    linarith

theorem zeroKink_le (μ sStar ε s : ℝ) (hμ : 0 ≤ μ) (hε : 0 ≤ ε) :
    zeroKink μ sStar ε s ≤ max 0 (μ * (s - sStar)) + μ * ε / 2 := by
  unfold zeroKink
  have h1 : Real.sqrt ((s - sStar) ^ 2 + ε ^ 2) ≤ |s - sStar| + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_abs (s - sStar), abs_nonneg (s - sStar)]
  rcases le_total 0 (s - sStar) with hx | hx
  · rw [abs_of_nonneg hx] at h1
    have : μ * (s - sStar) ≤ max 0 (μ * (s - sStar)) := le_max_right _ _
    nlinarith
  · rw [abs_of_nonpos hx] at h1
    have : 0 ≤ max 0 (μ * (s - sStar)) := le_max_left _ _
    nlinarith

/-- The smoothed zero kink is a classical super-solution with constant `R₀` when
`0 < μ`, `d μ² ≤ R₀` and `s* = d μ + R₀/μ`. -/
theorem zeroKink_residual {d R₀ μ ε s : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hε : 0 < ε)
    (hμR : d * μ ^ 2 ≤ R₀) :
    0 ≤ zeroKink μ (d * μ + R₀ / μ) ε s - s * (μ * (1 + (s - (d * μ + R₀ / μ)) /
      Real.sqrt ((s - (d * μ + R₀ / μ)) ^ 2 + ε ^ 2)) / 2) +
      d * (μ * (1 + (s - (d * μ + R₀ / μ)) /
      Real.sqrt ((s - (d * μ + R₀ / μ)) ^ 2 + ε ^ 2)) / 2) ^ 2 + R₀ := by
  set sStar := d * μ + R₀ / μ with hsStar
  set x := s - sStar with hx
  set S := Real.sqrt (x ^ 2 + ε ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hxS : |x| ≤ S := by
    rw [hS, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  set θ := (1 + x / S) / 2 with hθ
  have hθ0 : 0 ≤ θ := by
    have : -1 ≤ x / S := by
      rw [le_div_iff₀ hS0]; linarith [neg_abs_le x]
    linarith
  have hθ1 : θ ≤ 1 := by
    have : x / S ≤ 1 := by
      rw [div_le_iff₀ hS0]; linarith [le_abs_self x]
    linarith
  set q := μ * θ with hq
  have hq' : μ * (1 + x / S) / 2 = q := by rw [hq, hθ]; ring
  rw [hq']
  have hqμ : q ≤ μ := by
    calc q = μ * θ := hq
      _ ≤ μ * 1 := mul_le_mul_of_nonneg_left hθ1 hμ.le
      _ = μ := mul_one μ
  have hq0 : 0 ≤ q := mul_nonneg hμ.le hθ0
  have hP := zeroKink_ge μ sStar ε s hμ.le
  set P := zeroKink μ sStar ε s with hPdef
  have hsx : s = sStar + x := by rw [hx]; ring
  -- `P - s q + d q² + R₀ = (P - x q) + (μ - q) (R₀/μ - d q)`
  have hexp : P - s * q + d * q ^ 2 + R₀ = (P - x * q) + (μ - q) * (R₀ / μ - d * q) := by
    rw [hsx, hsStar]; field_simp; ring
  rw [hexp]
  have h1 : 0 ≤ P - x * q := by
    rcases le_total 0 x with hx0 | hx0
    · have : μ * x ≤ P := (le_max_right _ _).trans hP
      have : x * q ≤ x * μ := mul_le_mul_of_nonneg_left hqμ hx0
      linarith
    · have : 0 ≤ P := (le_max_left _ _).trans hP
      have : x * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 hq0
      linarith
  have h2 : 0 ≤ μ - q := by linarith
  have h3 : 0 ≤ R₀ / μ - d * q := by
    rw [sub_nonneg, le_div_iff₀ hμ]
    have : d * q * μ ≤ d * μ * μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqμ hd.le) hμ.le
    nlinarith
  nlinarith [mul_nonneg h2 h3]

theorem liminf_calR_of_lt {s₀ : ℝ} (hs₀ : s₀ < c₂) :
    liminf (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝[≠] s₀) = r₃ * (1 - a₃₂) := by
  have : ∀ᶠ s in 𝓝[≠] s₀, calR r₃ a₃₁ a₃₂ c₁ c₂ s = r₃ * (1 - a₃₂) :=
    nhdsWithin_le_nhds ((eventually_lt_nhds hs₀).mono fun s hs => calR_eq_of_lt hs)
  rw [liminf_congr this, liminf_const]

/-- **The free boundary point from above**: if `ρ(c₂) ≤ μ c₂ − d₃μ² − r₃(1 − a₃₂)` with
`0 < μ`, `d₃μ² ≤ r₃(1 − a₃₂)`, then every solution of (1.9) vanishes on `[0, d₃μ + r₃(1 − a₃₂)/μ]`
(Propositions C.1–C.2, upper half). -/
theorem IsRhoNlp.eq_zero_of_le_left (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃₂1 : a₃₂ < 1) (hc₂ : 0 < c₂)
    (hc₂' : 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) < c₂) {μ : ℝ} (hμ : 0 < μ)
    (hμR : d₃ * μ ^ 2 ≤ r₃ * (1 - a₃₂)) (hμc : d₃ * μ + r₃ * (1 - a₃₂) / μ < c₂)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) (hV : ρ c₂ ≤ clairautLine d₃ (r₃ * (1 - a₃₂)) μ c₂) :
    ∀ s, 0 ≤ s → s ≤ d₃ * μ + r₃ * (1 - a₃₂) / μ → ρ s = 0 := by
  set R₂ := r₃ * (1 - a₃₂) with hR₂
  set sStar := d₃ * μ + R₂ / μ with hsStar
  have hR₂0 : 0 < R₂ := by rw [hR₂]; nlinarith
  have hzero := fun s (hs0 : 0 ≤ s) (hs : s ≤ 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂))) =>
    IsRhoNlp.eq_zero_of_le hd₃ hr₃ ha₃₁ ha₃₂ hc₂' h hs0 hs
  obtain ⟨hnn, hsol, h0, -⟩ := h
  have hsub := (isSpeedVISolution_iff.1 hsol).2.2
  have hsubset : Ioo 0 c₂ ⊆ Ioi 0 := fun s hs => hs.1
  have hline : ∀ s, clairautLine d₃ R₂ μ s = μ * (s - sStar) := by
    intro s; unfold clairautLine; rw [hsStar]; field_simp; ring
  -- comparison with the smoothed kink, for every `ε > 0`
  have hcmp : ∀ ε > (0 : ℝ), ∀ s ∈ Ioo 0 c₂, ρ s ≤ zeroKink μ sStar ε s := by
    intro ε hε
    refine le_of_isSpeedSub_of_isUpperBarrier hd₃ (calR_locBdd hr₃ ha₃₁ ha₃₂ _)
      (hsub.mono isOpen_Ioo hsubset) ⟨(contDiff_zeroKink μ sStar hε).continuous.continuousOn,
        fun s _ => (le_max_left _ _).trans (zeroKink_ge μ sStar ε s hμ.le),
        fun s₀ hs₀ => ⟨zeroKink μ sStar ε, contDiff_zeroKink μ sStar hε, rfl,
          Eventually.of_forall fun _ => le_rfl, ?_⟩⟩ ?_ ?_
    · rw [(hasDerivAt_zeroKink μ sStar hε s₀).deriv, liminf_calR_of_lt hs₀.2]
      exact zeroKink_residual hd₃ hμ hε hμR
    · intro ε' hε'
      have hs2 : 0 < 2 * Real.sqrt (d₃ * r₃ * (1 - a₃₂)) :=
        mul_pos two_pos (Real.sqrt_pos.2 (by nlinarith [mul_pos hd₃ hr₃]))
      filter_upwards [Ioo_mem_nhdsGT hs2] with s hs
      rw [hzero s hs.1.le hs.2.le]
      have := (le_max_left _ _).trans (zeroKink_ge μ sStar ε s hμ.le)
      linarith
    · intro ε' hε'
      have h1 := hsub.1 c₂ hc₂ (ρ c₂ + ε' / 2) (by linarith)
      rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hc₂)] at h1
      have h2 : ∀ᶠ s in 𝓝 c₂, zeroKink μ sStar ε c₂ - ε' / 2 < zeroKink μ sStar ε s :=
        (contDiff_zeroKink μ sStar hε).continuous.continuousAt.eventually
          (eventually_gt_nhds (by linarith))
      have h3 : ρ c₂ ≤ zeroKink μ sStar ε c₂ := by
        have := zeroKink_ge μ sStar ε c₂ hμ.le
        rw [← hline] at this
        exact hV.trans ((le_max_right _ _).trans this)
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with s hs1 hs2
      linarith
  intro s hs0 hs
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · exact h0
  refine le_antisymm ?_ (hnn s hs0)
  have hsc : s < c₂ := lt_of_le_of_lt hs hμc
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := hcmp (δ / μ) (by positivity) s ⟨hs0', hsc⟩
  have h2 := zeroKink_le μ sStar (δ / μ) s hμ.le (by positivity)
  have h3 : max 0 (μ * (s - sStar)) = 0 :=
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith))
  have h4 : μ * (δ / μ) / 2 ≤ δ := by
    rw [mul_div_cancel₀ _ hμ.ne']; linarith
  linarith

end LiuLiuLam.Internal
