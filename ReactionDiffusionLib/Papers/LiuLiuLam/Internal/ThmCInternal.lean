/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCLowerN2
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Theorem C

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, p. 6 (with the hypothesis `σ₃(λ) < c₂`): a solution of
(1.9) exists, and for every solution `ρ`, `sSup {s ≥ 0 | ρ s = 0}` equals the right-hand side of
(1.17).

* `rightPart_le_midE_of_deriv`: comparison of the left branch with the middle part on `[0, c₂]`;
* `IsRhoNlp.pos_of_zeroPt_lt`: for `a₃₂ ≤ a₃₁`, every solution is positive beyond the zero point
  of the left branch (smoothed lower barrier `barB`);
* `configA_facts`, `configB_facts` (in `ThmCInternal2`): identification of the zero point with
  (1.17) in the two configurations of the case `a₃₂ < a₃₁`;
* `thmC_internal` (in `ThmCInternal2`): Theorem C (the type of `LiuLiuLam.III.thmC`).
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {ρ : ℝ → ℝ}

/-- If the left branch has the larger slope on `[0, c₂]` and lies below the middle part at
`c₂`, it lies below it on `[0, c₂]`. -/
theorem rightPart_le_midE_of_deriv (hd₃ : 0 < d₃) {μ : ℝ}
    (hder : ∀ s ∈ Icc 0 c₂, rpDeriv d₃ (zeta1 d₃ r₃ a₃₁ c₁ lam) s ≤ rpDeriv d₃ μ s)
    (hc₂v : rightPart d₃ (r₃ * (1 - a₃₂)) μ c₂ ≤ midE d₃ r₃ a₃₁ c₁ lam c₂) :
    ∀ s ∈ Icc 0 c₂, rightPart d₃ (r₃ * (1 - a₃₂)) μ s ≤ midE d₃ r₃ a₃₁ c₁ lam s := by
  have hmono : MonotoneOn (fun s => rightPart d₃ (r₃ * (1 - a₃₂)) μ s -
      midE d₃ r₃ a₃₁ c₁ lam s) (Icc 0 c₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c₂)
      ((continuous_rightPart.sub continuous_rightPart).continuousOn)
      (fun x _ => ((hasDerivAt_rightPart hd₃ x).sub
        (hasDerivAt_rightPart hd₃ x)).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [interior_Icc] at hx
    have hD : HasDerivAt (fun s => rightPart d₃ (r₃ * (1 - a₃₂)) μ s -
        midE d₃ r₃ a₃₁ c₁ lam s) (rpDeriv d₃ μ x - rpDeriv d₃ (zeta1 d₃ r₃ a₃₁ c₁ lam) x) x :=
      (hasDerivAt_rightPart hd₃ x).sub (hasDerivAt_rightPart hd₃ x)
    rw [hD.deriv]
    have := hder x (Ioo_subset_Icc_self hx)
    linarith
  intro s hs
  have hc₂0 : (0 : ℝ) ≤ c₂ := hs.1.trans hs.2
  have := hmono hs ⟨hc₂0, le_rfl⟩ hs.2
  simp only at this
  linarith

theorem zeroPt_pos {d R μ : ℝ} (hd : 0 < d) (hR : 0 < R) (hμ : 0 < μ) : 0 < zeroPt d R μ := by
  unfold zeroPt; split_ifs
  · positivity
  · have : 0 < Real.sqrt (d * R) := Real.sqrt_pos.2 (by positivity)
    linarith

/-- **Positivity beyond the zero point** (`a₃₂ ≤ a₃₁`), for every solution. -/
theorem IsRhoNlp.pos_of_zeroPt_lt (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂) (ha : a₃₂ ≤ a₃₁) {μ : ℝ} (hμ : 0 < μ)
    (hRPM : ∀ s ∈ Icc 0 c₂, rightPart d₃ (r₃ * (1 - a₃₂)) μ s ≤ midE d₃ r₃ a₃₁ c₁ lam s)
    (h : IsRhoNlp d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam ρ) :
    ∀ t, zeroPt d₃ (r₃ * (1 - a₃₂)) μ < t → 0 < ρ t := by
  intro t ht
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hR₁ : 0 < r₃ * (1 - a₃₁) := by nlinarith
  have ht0 : 0 < t := (zeroPt_pos hd₃ hR₂ hμ).trans ht
  obtain ⟨hlt0, hltop, -, hσeq⟩ := lamTilde_facts (a₃₁ := a₃₁) (c₁ := c₁) hd₃ hr₃ hlam
  set lt := lamTilde d₃ r₃ c₁ lam with hlt
  have hσ' : sigma3 d₃ r₃ lt < c₂ := hσeq ▸ hσ
  have hmidE : midE d₃ r₃ a₃₁ c₁ lt = midE d₃ r₃ a₃₁ c₁ lam := midE_lamTilde hd₃ hr₃ hlam
  obtain ⟨-, hmid, hζ0⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  obtain ⟨-, hζl, -⟩ := P0_facts (a₃₁ := a₃₁) (c₁ := c₁) hd₃ hr₃ ha₃₁ hc₂ hc hlt0 hσ'
  set M := midE d₃ r₃ a₃₁ c₁ lam with hM
  set RP := rightPart d₃ (r₃ * (1 - a₃₂)) μ with hRP
  have hRPt : 0 < RP t := rightPart_pos_of_gt hd₃ hR₂ hμ ht
  set η := RP t / 2 with hη
  have hη0 : 0 < η := by positivity
  -- `M` is positive on `[c₂, ∞)`
  have hMpos : ∀ s, c₂ ≤ s → 0 < M s := fun s hs => by
    have h1 := rightPart_mono (R := r₃ * (1 - a₃₁)) hd₃ hζ0.le hc₂.le hs
      (l := zeta1 d₃ r₃ a₃₁ c₁ lam)
    have h2 := hmid c₂ le_rfl hc.le
    exact lt_of_lt_of_le h2 h1
  set Mt := if c₂ < t then M t else η with hMt
  have hMt0 : 0 < Mt := by
    rw [hMt]; split_ifs with h
    · exact hMpos t h.le
    · exact hη0
  set δ := min (η / 2) Mt / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδη : 2 * δ ≤ η := by
    have : min (η / 2) Mt ≤ η / 2 := min_le_left _ _
    rw [hδ]; linarith
  have hRPM' : ∀ s ∈ Icc 0 c₂, rightPart d₃ (r₃ * (1 - a₃₂)) μ s ≤ midE d₃ r₃ a₃₁ c₁ lt s := by
    rw [hmidE]; exact hRPM
  obtain ⟨m, hm, hlow⟩ := isSlopedLowerBarrier_barB hd₃ hr₃ ha₃₁ ha₃₂ ha₃ hc₂ hc hlt0 hltop hσ'
    ha hμ hδ0 hδη hRPM'
  obtain ⟨hnn, hsol, -, htend⟩ := h
  have hsup := (isSpeedVISolution_iff.1 hsol).2.1
  set B := barB d₃ r₃ a₃₁ a₃₂ c₁ lt μ η δ with hBdef
  have hBcont : Continuous B :=
    continuous_const.max ((contDiff_smoothS hd₃ hδ0).continuous.max continuous_P0)
  set L := lt.toReal with hL
  have hL0 : 0 < L := ENNReal.toReal_pos hlt0.ne' hltop
  have hQdef : P0 d₃ r₃ lt = rightPart d₃ r₃ L := by simp only [P0, hltop, ite_false]; rfl
  have hζL : zeta1 d₃ r₃ a₃₁ c₁ lt < L := by
    have : P0' d₃ lt c₁ ≤ L := by
      simp only [P0', hltop, ite_false]; rw [rpDeriv_eq_min hd₃]; exact min_le_right _ _
    linarith
  have hζeq : zeta1 d₃ r₃ a₃₁ c₁ lt = zeta1 d₃ r₃ a₃₁ c₁ lam :=
    (lamTilde_facts (a₃₁ := a₃₁) (c₁ := c₁) hd₃ hr₃ hlam).2.2.1
  -- comparison
  have hcmp := le_of_isSlopedLowerBarrier_of_isSpeedSuper_Ioi hd₃ hm hlow hsup le_rfl ?_ ?_
  · -- conclusion
    have hBt : 0 < B t := by
      have hS : 0 < smoothS d₃ r₃ a₃₁ a₃₂ c₁ lt μ η δ t := by
        rcases le_or_gt t c₂ with h1 | h1
        · obtain ⟨hSeq, -⟩ := smoothS_eq_left (d₃ := d₃) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
            (c₁ := c₁) (lam := lt) (μ := μ) (η := η) (δ := δ) (s := t)
            (by have := hRPM' t ⟨ht0.le, h1⟩; linarith)
          rw [hSeq]; linarith
        · have h2 := min_sub_le_smoothS (d₃ := d₃) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂) (c₁ := c₁)
            (lam := lt) (μ := μ) (η := η) (s := t) hδ0
          rw [hmidE] at h2
          have hMt' : Mt = M t := by rw [hMt, ite_eq_left h1]
          have h3 : min (η / 2) Mt ≤ Mt := min_le_right _ _
          have h4 : 0 < min (RP t - η) (M t) - δ / 2 := by
            rw [lt_sub_iff_add_lt, zero_add]
            refine lt_min ?_ ?_
            · have : min (η / 2) Mt ≤ η / 2 := min_le_left _ _
              rw [hδ]; linarith
            · rw [hδ, ← hMt']; linarith
          linarith
      exact lt_of_lt_of_le hS ((le_max_left _ _).trans (le_max_right _ _))
    exact lt_of_lt_of_le hBt (hcmp t ht0)
  · -- near `0`
    intro ε hε
    have hB0 : B 0 = 0 := by
      have hS0 : smoothS d₃ r₃ a₃₁ a₃₂ c₁ lt μ η δ 0 ≤ 0 := by
        obtain ⟨hSeq, -⟩ := smoothS_eq_left (d₃ := d₃) (r₃ := r₃) (a₃₁ := a₃₁) (a₃₂ := a₃₂)
          (c₁ := c₁) (lam := lt) (μ := μ) (η := η) (δ := δ) (s := 0)
          (by have := hRPM' 0 ⟨le_rfl, hc₂.le⟩; linarith)
        rw [hSeq]
        have : rightPart d₃ (r₃ * (1 - a₃₂)) μ 0 ≤ 0 := by
          unfold rightPart envelope clairautLine
          split_ifs <;> ring_nf <;> nlinarith [mul_nonneg hd₃.le (sq_nonneg μ)]
        linarith
      have hQ0 : P0 d₃ r₃ lt 0 ≤ 0 := by
        rw [hQdef]
        unfold rightPart envelope clairautLine
        split_ifs <;> ring_nf <;> nlinarith [mul_nonneg hd₃.le (sq_nonneg L)]
      simp only [hBdef, barB]
      exact max_eq_left (max_le hS0 hQ0)
    have hev := hBcont.continuousAt (x := 0) |>.eventually (eventually_lt_nhds
      (by rw [hB0]; exact hε))
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs1 hs2
    have := hnn s (le_of_lt hs2)
    linarith
  · -- growth
    intro ε hε
    have hlam' : ENNReal.ofReal (L - ε / 2) < lam := by
      rcases eq_top_or_lt_top lam with htop | hfin
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have hlt' : lt = lam := by rw [hlt]; unfold lamTilde; rw [ite_eq_right hfin.ne]
        have hL' : L = lam.toReal := by rw [hL, hlt']
        calc ENNReal.ofReal (L - ε / 2) < ENNReal.ofReal L :=
              (ENNReal.ofReal_lt_ofReal_iff hL0).2 (by linarith)
          _ = lam := by rw [hL', ENNReal.ofReal_toReal hfin.ne]
    have h1 : ∀ᶠ s in atTop, ENNReal.ofReal (L - ε / 2) < ENNReal.ofReal (ρ s / s) :=
      htend.eventually (lt_mem_nhds hlam')
    set ζ := zeta1 d₃ r₃ a₃₁ c₁ lt with hζ
    set K := max (max c₁ (2 * d₃ * L)) (max (2 * (d₃ * L ^ 2 + r₃) / ε)
      ((d₃ * L ^ 2 + r₃) / (L - ζ) + 1)) with hK
    filter_upwards [h1, eventually_gt_atTop (max 0 K)] with s hs1 hs2
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs2
    have hsK : K < s := lt_of_le_of_lt (le_max_right _ _) hs2
    have hsc : c₁ < s := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hsK
    have hsL : 2 * d₃ * L ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hsK.le
    have hs2d : 2 * (d₃ * L ^ 2 + r₃) / ε < s :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hsK
    have hsζ : (d₃ * L ^ 2 + r₃) / (L - ζ) < s :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hsK |>.trans' (by linarith)
    have hρs : (L - ε / 2) * s < ρ s := by
      have := ((ENNReal.ofReal_lt_ofReal_iff').1 hs1).1
      rwa [lt_div_iff₀ hs0] at this
    have hQs : P0 d₃ r₃ lt s = L * s - d₃ * L ^ 2 - r₃ := by
      rw [hQdef, rightPart_eq_of_le hsL]; rfl
    -- `B ≤ max 0 (max M Q)` and `M ≤ Q` there
    have hSM : smoothS d₃ r₃ a₃₁ a₃₂ c₁ lt μ η δ s ≤ midE d₃ r₃ a₃₁ c₁ lt s :=
      (smoothS_le_min hδ0).trans (min_le_right _ _)
    have hMline : midE d₃ r₃ a₃₁ c₁ lt s ≤ ζ * s - d₃ * ζ ^ 2 := by
      have := rightPart_le_envelope (R₀ := r₃ * (1 - a₃₁)) (l := ζ) (s := s) hd₃
      simp only [midE, ← hζ]
      have hζs : 2 * d₃ * ζ ≤ s := by
        have : 2 * d₃ * ζ ≤ 2 * d₃ * L :=
          mul_le_mul_of_nonneg_left hζL.le (by positivity)
        linarith
      rw [rightPart_eq_of_le hζs]; unfold clairautLine
      linarith only [hR₁]
    have hMQ : ζ * s - d₃ * ζ ^ 2 ≤ L * s - d₃ * L ^ 2 - r₃ := by
      rw [div_lt_iff₀ (by linarith)] at hsζ
      have : 0 ≤ d₃ * ζ ^ 2 := by positivity
      have e : s * (L - ζ) = L * s - ζ * s := by ring
      linarith
    have hBs : B s ≤ max 0 (L * s - d₃ * L ^ 2 - r₃) := by
      simp only [hBdef, barB]
      refine max_le_max le_rfl (max_le ?_ (le_of_eq hQs))
      linarith
    have hρ0 := hnn s hs0.le
    have hεs : 0 ≤ ε * s := by positivity
    rcases le_total (L * s - d₃ * L ^ 2 - r₃) 0 with h0 | h0
    · rw [max_eq_left h0] at hBs
      linarith
    · rw [max_eq_right h0] at hBs
      have e : (L - ε / 2) * s = L * s - ε * s / 2 := by ring
      have : 0 ≤ d₃ * L ^ 2 + r₃ := by positivity
      linarith

end LiuLiuLam.Internal
