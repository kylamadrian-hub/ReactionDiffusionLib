/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCLowerN
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The smoothed barrier is a lower barrier

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Propositions C.1–C.2 (pp. 42–45), lower half, case
`a₃₁ ≥ a₃₂`:

* `calR_le_R₂`: `𝓡 ≤ r₃(1 − a₃₂)` on `(−∞, c₁]` when `a₃₂ ≤ a₃₁`;
* `isSlopedLowerBarrier_barB`: `barB` is a lower barrier on `(0, ∞)` for finite `λ`, provided
  the left branch lies below the middle part on `[0, c₂]`.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}

theorem calR_le_R₂ (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (ha : a₃₂ ≤ a₃₁) {s : ℝ} (hs : s ≤ c₁) :
    calR r₃ a₃₁ a₃₂ c₁ c₂ s ≤ r₃ * (1 - a₃₂) := by
  unfold calR
  by_cases h1 : s ∈ Set.Icc c₂ c₁
  · by_cases h2 : s ∈ Set.Iic c₂
    · simp [h1, h2]; nlinarith
    · simp [h1, h2]; nlinarith
  · have h2 : s ∈ Set.Iic c₂ := by
      by_contra h2
      exact h1 ⟨le_of_lt (not_le.1 h2), hs⟩
    simp [h1, h2]

/-- **The smoothed barrier is a lower barrier** (finite `λ`, `a₃₂ ≤ a₃₁`). -/
theorem isSlopedLowerBarrier_barB (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hfin : lam ≠ ⊤) (hσ : sigma3 d₃ r₃ lam < c₂) (ha : a₃₂ ≤ a₃₁) {μ η δ : ℝ} (hμ : 0 < μ)
    (hδ : 0 < δ) (hδη : 2 * δ ≤ η)
    (hRPM : ∀ s ∈ Icc 0 c₂, rightPart d₃ (r₃ * (1 - a₃₂)) μ s ≤ midE d₃ r₃ a₃₁ c₁ lam s) :
    ∃ m > 0, IsSlopedLowerBarrier d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) (Ioi 0)
      (barB d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ) m := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have hR₁ : 0 < r₃ * (1 - a₃₁) := by nlinarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hR₁₂ : r₃ * (1 - a₃₁) ≤ r₃ * (1 - a₃₂) := by nlinarith
  obtain ⟨hζc₁, hmid, hζ0⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  obtain ⟨hP0c₁, hζl, -⟩ := P0_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ hc₂ hc hlam hσ
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  set M := midE d₃ r₃ a₃₁ c₁ lam with hM
  set RP := rightPart d₃ (r₃ * (1 - a₃₂)) μ with hRP
  set S := smoothS d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ with hS
  set Q := P0 d₃ r₃ lam with hQ
  set L := lam.toReal with hL
  have hL0 : 0 < L := ENNReal.toReal_pos hlam.ne' hfin
  have hQdef : Q = rightPart d₃ r₃ L := by simp only [hQ, P0, hfin, ite_false]; rfl
  have hP0' : ∀ s, P0' d₃ lam s = min (s / (2 * d₃)) L := fun s => by
    simp only [P0', hfin, ite_false]; exact rpDeriv_eq_min hd₃
  have hx : ∀ s ∈ Icc 0 c₂, ((RP s - η) - M s) / 2 ≤ -δ := fun s hs => by
    have := hRPM s hs; linarith
  -- `S ≤ Q` on `[c₁, ∞)`
  have hMQ : ∀ s, c₁ ≤ s → M s ≤ Q s := by
    have hmono : MonotoneOn (fun s => Q s - M s) (Ici c₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici c₁)
        ((continuous_P0.sub continuous_rightPart).continuousOn)
        (fun x _ => ((hasDerivAt_P0 hd₃ x).sub
          (hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₁)) (l := ζ) hd₃ x)).differentiableAt
            |>.differentiableWithinAt) (fun x hx => ?_)
      rw [interior_Ici] at hx
      have hD : HasDerivAt (fun s => Q s - M s) (P0' d₃ lam x - rpDeriv d₃ ζ x) x :=
        (hasDerivAt_P0 hd₃ x).sub (hasDerivAt_rightPart (R₀ := r₃ * (1 - a₃₁)) (l := ζ) hd₃ x)
      rw [hD.deriv]
      have h1 := P0'_mono (lam := lam) hd₃ (le_of_lt (mem_Ioi.1 hx))
      have h2 : rpDeriv d₃ ζ x ≤ ζ := by rw [rpDeriv_eq_min hd₃]; exact min_le_right _ _
      linarith
    intro s hs
    have := hmono (Set.mem_Ici.2 le_rfl) hs hs
    simp only at this
    rw [hP0c₁] at this
    linarith
  have hSQ : ∀ s, c₁ ≤ s → S s ≤ Q s := fun s hs =>
    (smoothS_le_min hδ).trans ((min_le_right _ _).trans (hMQ s hs))
  -- the slope constants
  set m := min (min L (min (c₁ / (2 * d₃)) (r₃ / c₁)))
    (min (min μ (r₃ * (1 - a₃₂) / c₂)) (min (min (c₂ / (2 * d₃)) μ) (min (c₂ / (2 * d₃)) ζ)))
    with hm
  have hm1 : m ≤ L := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ c₁ / (2 * d₃) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm3 : m ≤ r₃ / c₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm4 : m ≤ μ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm5 : m ≤ r₃ * (1 - a₃₂) / c₂ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm6 : m ≤ min (min (c₂ / (2 * d₃)) μ) (min (c₂ / (2 * d₃)) ζ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcont : Continuous (barB d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ) :=
    continuous_const.max ((contDiff_smoothS hd₃ hδ).continuous.max continuous_P0)
  have hc₁0 : 0 < c₁ := hc₂.trans hc
  refine ⟨m, by positivity, hcont.continuousOn, fun s₀ hs₀ hpos => ?_⟩
  have hs₀' : (0 : ℝ) < s₀ := hs₀
  have hB : barB d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ s₀ = max 0 (max (S s₀) (Q s₀)) := rfl
  have hφle : ∀ φ : ℝ → ℝ, (∀ s, φ s ≤ max (S s) (Q s)) →
      ∀ᶠ s in 𝓝 s₀, φ s ≤ barB d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ s :=
    fun φ h => Eventually.of_forall fun s => (h s).trans (le_max_right _ _)
  by_cases hQS : S s₀ ≤ Q s₀
  · -- `Q` touches
    have hQpos : 0 < Q s₀ := by
      rw [hB, max_eq_right hQS] at hpos
      rcases le_or_gt (Q s₀) 0 with h0 | h0
      · rw [max_eq_left h0] at hpos; exact absurd hpos (lt_irrefl _)
      · exact h0
    have hBQ : barB d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ s₀ = Q s₀ := by
      rw [hB, max_eq_right hQS, max_eq_right hQpos.le]
    refine ⟨Q, contDiff_P0 hd₃, hBQ.symm, hφle Q fun s => le_max_right _ _, ?_, ?_⟩
    · rw [(hasDerivAt_P0 hd₃ s₀).deriv, hP0']
      rcases le_or_gt c₁ s₀ with h1 | h1
      · exact le_min (hm2.trans (div_le_div_of_nonneg_right h1 (by positivity))) hm1
      · rcases le_or_gt L (s₀ / (2 * d₃)) with h2 | h2
        · rw [min_eq_right h2]; exact hm1
        · rw [min_eq_left h2.le]
          have hle : s₀ ≤ 2 * d₃ * L := by rw [div_lt_iff₀ (by positivity)] at h2; linarith
          have henv : 0 < envelope d₃ r₃ s₀ := by
            have := hQpos; rw [hQdef] at this; unfold rightPart at this
            rwa [ite_eq_left hle] at this
          unfold envelope at henv
          have h4 : 4 * d₃ * r₃ < s₀ ^ 2 := by
            have : r₃ < s₀ ^ 2 / (4 * d₃) := by linarith
            rw [lt_div_iff₀ (by positivity)] at this; linarith
          refine hm3.trans ?_
          rw [div_le_div_iff₀ hc₁0 (by positivity)]
          nlinarith
    · rw [(hasDerivAt_P0 hd₃ s₀).deriv, hBQ]
      have hlim := limsup_calR_le (c₁ := c₁) (c₂ := c₂) (s₀ := s₀) hr₃ ha₃₁ ha₃₂
        (Eventually.of_forall fun s => calR_le_r hr₃ ha₃₁ ha₃₂ s)
      linarith [P0_residual (r₃ := r₃) (lam := lam) hd₃ s₀]
  · -- `S` touches
    push Not at hQS
    have hs₁ : s₀ < c₁ := by
      by_contra h; push Not at h; exact absurd (hSQ s₀ h) (not_le.2 hQS)
    have hSpos : 0 < S s₀ := by
      rw [hB, max_eq_left hQS.le] at hpos
      rcases le_or_gt (S s₀) 0 with h0 | h0
      · rw [max_eq_left h0] at hpos; exact absurd hpos (lt_irrefl _)
      · exact h0
    have hBS : barB d₃ r₃ a₃₁ a₃₂ c₁ lam μ η δ s₀ = S s₀ := by
      rw [hB, max_eq_left hQS.le, max_eq_right hSpos.le]
    have hdS := hasDerivAt_smoothS (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂) (c₁ := c₁) (lam := lam)
      hd₃ (μ := μ) (η := η) hδ s₀
    set x := ((RP s₀ - η) - M s₀) / 2 with hxdef
    set f' := huberDeriv δ x with hf'def
    set p₁ := rpDeriv d₃ μ s₀ with hp₁
    set p₂ := rpDeriv d₃ ζ s₀ with hp₂
    have hf'm := huberDeriv_mem hδ x
    have hresRP : RP s₀ - s₀ * p₁ + d₃ * p₁ ^ 2 + r₃ * (1 - a₃₂) = 0 := rightPart_residual hd₃ s₀
    have hresM : M s₀ - s₀ * p₂ + d₃ * p₂ ^ 2 + r₃ * (1 - a₃₁) = 0 := rightPart_residual hd₃ s₀
    refine ⟨S, contDiff_smoothS hd₃ hδ, hBS.symm, hφle S fun s => le_max_left _ _, ?_, ?_⟩
    · rw [hdS.deriv]
      rcases le_or_gt s₀ c₂ with h2 | h2
      · obtain ⟨hSeq, hf⟩ := smoothS_eq_left (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂) (c₁ := c₁)
          (lam := lam) (μ := μ) (η := η) (δ := δ) (s := s₀) (hx s₀ ⟨hs₀'.le, h2⟩)
        have hq : (1 - f') / 2 * p₁ + (1 + f') / 2 * p₂ = p₁ := by
          rw [hf'def, hxdef, hf]; ring
        change m ≤ (1 - f') / 2 * p₁ + (1 + f') / 2 * p₂
        rw [hq, hp₁, rpDeriv_eq_min hd₃]
        have hRPpos : η < RP s₀ := by
          have : S s₀ = RP s₀ - η := hSeq
          linarith
        have henv := rightPart_le_envelope (R₀ := r₃ * (1 - a₃₂)) (l := μ) (s := s₀) hd₃
        unfold envelope at henv
        have h4 : 4 * d₃ * (r₃ * (1 - a₃₂)) < s₀ ^ 2 := by
          have : r₃ * (1 - a₃₂) < s₀ ^ 2 / (4 * d₃) := by
            have : RP s₀ = rightPart d₃ (r₃ * (1 - a₃₂)) μ s₀ := rfl
            linarith
          rw [lt_div_iff₀ (by positivity)] at this; linarith
        refine le_min (hm5.trans ?_) hm4
        rw [div_le_div_iff₀ hc₂ (by positivity)]
        nlinarith
      · have hA : min (c₂ / (2 * d₃)) μ ≤ p₁ := by
          rw [hp₁, rpDeriv_eq_min hd₃]
          exact min_le_min_right _ (div_le_div_of_nonneg_right h2.le (by positivity))
        have hB' : min (c₂ / (2 * d₃)) ζ ≤ p₂ := by
          rw [hp₂, rpDeriv_eq_min hd₃]
          exact min_le_min_right _ (div_le_div_of_nonneg_right h2.le (by positivity))
        set A := min (min (c₂ / (2 * d₃)) μ) (min (c₂ / (2 * d₃)) ζ)
        have hA' : A ≤ p₁ := (min_le_left _ _).trans hA
        have hB'' : A ≤ p₂ := (min_le_right _ _).trans hB'
        change m ≤ (1 - f') / 2 * p₁ + (1 + f') / 2 * p₂
        have e1 : (1 - f') / 2 * A ≤ (1 - f') / 2 * p₁ :=
          mul_le_mul_of_nonneg_left hA' (by linarith [hf'm.2])
        have e2 : (1 + f') / 2 * A ≤ (1 + f') / 2 * p₂ :=
          mul_le_mul_of_nonneg_left hB'' (by linarith [hf'm.1])
        have e3 : (1 - f') / 2 * A + (1 + f') / 2 * A = A := by ring
        linarith
    · rw [hdS.deriv, hBS]
      rcases le_or_gt s₀ c₂ with h2 | h2
      · obtain ⟨hSeq, hf⟩ := smoothS_eq_left (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂) (c₁ := c₁)
          (lam := lam) (μ := μ) (η := η) (δ := δ) (s := s₀) (hx s₀ ⟨hs₀'.le, h2⟩)
        have hq : (1 - f') / 2 * p₁ + (1 + f') / 2 * p₂ = p₁ := by
          rw [hf'def, hxdef, hf]; ring
        change S s₀ - s₀ * ((1 - f') / 2 * p₁ + (1 + f') / 2 * p₂) +
          d₃ * ((1 - f') / 2 * p₁ + (1 + f') / 2 * p₂) ^ 2 +
          limsup (calR r₃ a₃₁ a₃₂ c₁ c₂) (𝓝 s₀) ≤ 0
        rw [hq]
        have hlim := limsup_calR_le (c₁ := c₁) (c₂ := c₂) (s₀ := s₀) hr₃ ha₃₁ ha₃₂
          ((eventually_lt_nhds hs₁).mono fun s hs => calR_le_R₂ hr₃ ha₃₁ ha hs.le)
        have : S s₀ = RP s₀ - η := hSeq
        linarith
      · have hRe := calR_envelopes_of_eventually (c₁ := c₁) (r₃ := r₃) (a₃₁ := a₃₁)
          (a₃₂ := a₃₂) (Filter.Eventually.mono (Ioo_mem_nhds h2 hs₁) fun s hs =>
            calR_eq_of_mem hs.1 hs.2.le)
        rw [hRe.1]
        have key := smooth_residual_le (d := d₃) (s := s₀) (P₁ := RP s₀ - η) (P₂ := M s₀)
          (p₁ := p₁) (p₂ := p₂) (f := huber δ x) (f' := f') (R₀ := r₃ * (1 - a₃₁)) hd₃.le hf'm
          (huber_residual_nonneg hδ x)
        have e1 : (1 - f') / 2 * (RP s₀ - η - s₀ * p₁ + d₃ * p₁ ^ 2 + r₃ * (1 - a₃₁)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [hf'm.2]) (by linarith)
        have e2 : (1 + f') / 2 * (M s₀ - s₀ * p₂ + d₃ * p₂ ^ 2 + r₃ * (1 - a₃₁)) = 0 := by
          rw [hresM, mul_zero]
        have hSval : S s₀ = ((RP s₀ - η) + M s₀) / 2 - huber δ x := rfl
        rw [hSval]
        linarith only [key, e1, e2]

end LiuLiuLam.Internal
