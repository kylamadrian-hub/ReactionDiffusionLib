/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCFormula
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Rate
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVICompare

/-!
# Sub-solutions of (1.9) vanish at the formula (1.17)

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma 3.20, Proposition 3.18 (Steps 1–2)
and Propositions C.1–C.2, upper half (pp. 42–45). Let `ρ` be a viscosity sub-solution on
`(0, ∞)` of `min{ρ − sρ' + d₃|ρ'|² + R, ρ} = 0`, where `R` is locally bounded and coincides with
`𝓡` near every point of `(s, c₂) ∪ (c₂, c₁) ∪ (c₁, ∞)`, `s` the right-hand side of (1.17), and
let `ρ(s) ≤ λs + K` for large `s` (finite `λ`). Then `ρ(s) ≤ 0`. The coefficient on `(0, s]`
and at `c₂, c₁` is arbitrary. Route: the region-wise outflow comparisons of Theorem C from the
right (`(c₁, ∞)`, `(c₂, c₁)`, then the smoothed kink on `(s, c₂)`, an outflow barrier since
`2d₃μ ≤ s`, resp. the envelope bound in the third branch of (1.17)), each followed by the cone
bound at the left end point (`le_at_of_le_right`).

* `le_at_of_le_right`: the cone bound below a positive sub-solution;
* `sub_le_rightPart`, `sub_le_zeta1_fin`, `sub_le_zeta1_top`, `sub_le_middle_c₂`: the chain from
  the right down to `c₂`;
* `sub_le_zero_left`, `sub_le_zero_env`: the value at the free boundary point;
* `sub_le_zero_sNlpFormula`: `ρ ≤ 0` at the right-hand side of (1.17).
-/

public section

namespace LiuLiuLam.Internal.ThmAC

open Set Filter Topology Real LiuLiuLam.III LiuLiuLam.Internal LiuLiuLam.Internal.ThmB
open scoped ENNReal

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞} {R ρ : ℝ → ℝ}

/-- The punctured lower envelope of a function that is eventually constant near `s₀`. -/
theorem liminf_punct_eq {s₀ v : ℝ} (h : ∀ᶠ t in 𝓝 s₀, R t = v) : liminf R (𝓝[≠] s₀) = v := by
  rw [liminf_congr (nhdsWithin_le_nhds h), liminf_const]

/-- **Cone bound**: if a sub-solution lies below a continuous `P ≥ 0` to the right of `b`, then
also at `b`. -/
theorem le_at_of_le_right {d b : ℝ} {P : ℝ → ℝ} (hd : 0 < d) (hR : LocBdd R (Ioi 0))
    (hsub : IsSpeedSub d R (Ioi 0) ρ) (hb : 0 < b) (hP : ContinuousAt P b)
    (hle : ∀ᶠ s in 𝓝[>] b, ρ s ≤ P s) (hPb : 0 ≤ P b) : ρ b ≤ P b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := hsub.eventually_ge hd isOpen_Ioi hR (mem_Ioi.2 hb) (by linarith)
  have ht : Tendsto (fun s => P s + K * |s - b|) (𝓝[>] b) (𝓝 (P b + K * |b - b|)) :=
    ((hP.add (by fun_prop : Continuous fun s => K * |s - b|).continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
  have : ρ b ≤ P b := by
    refine ge_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds hK, hle] with s h1 h2
    linarith
  linarith

/-- **Upper bound on `(c₁, ∞)`, finite `λ = l`** (outflow comparison with the growth bound). -/
theorem sub_le_rightPart (hd₃ : 0 < d₃) (hc₁ : 0 < c₁) {l K : ℝ} (hl : 0 < l)
    (hR : LocBdd R (Ioi 0)) (hsub : IsSpeedSub d₃ R (Ioi 0) ρ)
    (hR1 : ∀ s, c₁ < s → ∀ᶠ t in 𝓝 s, R t = r₃)
    (hpos : ∀ s ∈ Ioi c₁, 0 ≤ rightPart d₃ r₃ l s)
    (hgr : ∀ᶠ s in atTop, ρ s ≤ l * s + K) :
    ∀ s ∈ Ioi c₁, ρ s ≤ rightPart d₃ r₃ l s := by
  have hsubset : Ioi c₁ ⊆ Ioi 0 := fun s hs => hc₁.trans hs
  refine le_of_isSpeedSub_of_isOutflowBarrier_Ioi (S := ρ c₁ + 1) hd₃ (hR.mono hsubset)
    (hsub.mono isOpen_Ioi hsubset)
    (isOutflowBarrier_rightPart hd₃ hl.le (fun s hs => hc₁.trans hs) hpos
      (fun s hs => (liminf_punct_eq (hR1 s hs)).ge)) hc₁.le ?_ ?_
  · have := hsub.1 c₁ hc₁ (ρ c₁ + 1) (by linarith)
    have h2 : ∀ᶠ s in 𝓝[>] c₁, ρ s < ρ c₁ + 1 := nhdsWithin_mono c₁ hsubset this
    exact h2.mono fun s hs => hs.le
  · intro ε hε
    filter_upwards [hgr, eventually_gt_atTop 0,
      eventually_ge_atTop ((|K| + d₃ * l ^ 2 + r₃) / ε)] with s hs hs0 hsε
    have h2 := clairautLine_le_rightPart (R₀ := r₃) (l := l) (s := s) hd₃
    unfold clairautLine at h2
    rw [div_le_iff₀ hε] at hsε
    nlinarith [le_abs_self K]

/-- **The value at `c₁`, finite `λ = l`**: `ρ(c₁) ≤ ℓ_{ζ₁}(c₁)`. -/
theorem sub_le_zeta1_fin (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (hc₂ : 0 < c₂)
    (hc : c₂ < c₁) {l K : ℝ} (hl : 0 < l) (hlam : lam = ENNReal.ofReal l)
    (hposR : ∀ s ∈ Ioi c₁, 0 ≤ rightPart d₃ r₃ l s)
    (hR : LocBdd R (Ioi 0)) (hsub : IsSpeedSub d₃ R (Ioi 0) ρ)
    (hR1 : ∀ s, c₁ < s → ∀ᶠ t in 𝓝 s, R t = r₃) (hgr : ∀ᶠ s in atTop, ρ s ≤ l * s + K) :
    ρ c₁ ≤ clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) c₁ := by
  obtain ⟨hval, -⟩ := clairautLine_zeta1_c₁ (c₁ := c₁) hd₃ hr₃ ha₃₁ hl hlam
  have hc₁ : 0 < c₁ := hc₂.trans hc
  have hposR₁ : 0 ≤ rightPart d₃ r₃ l c₁ := by
    have ht : Tendsto (rightPart d₃ r₃ l) (𝓝[>] c₁) (𝓝 (rightPart d₃ r₃ l c₁)) :=
      (continuous_rightPart.tendsto c₁).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => hposR s hs)
  rw [hval]
  exact le_at_of_le_right hd₃ hR hsub hc₁ continuous_rightPart.continuousAt
    (eventually_nhdsWithin_of_forall fun s hs =>
      sub_le_rightPart hd₃ hc₁ hl hR hsub hR1 hposR hgr s hs) hposR₁

/-- **The value at `c₁`, `λ = ∞`**: `ρ(c₁) ≤ c₁²/(4d₃) − r₃ = ℓ_{ζ₁}(c₁)` (envelope bound). -/
theorem sub_le_zeta1_top (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) (hc₂ : 0 < c₂)
    (hc : c₂ < c₁) (hc₁ : 2 * Real.sqrt (d₃ * r₃) ≤ c₁)
    (hR : LocBdd R (Ioi 0)) (hsub : IsSpeedSub d₃ R (Ioi 0) ρ)
    (hR1 : ∀ s, c₁ < s → ∀ᶠ t in 𝓝 s, R t = r₃) :
    ρ c₁ ≤ clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ ⊤) c₁ := by
  have hz : zeta1 d₃ r₃ a₃₁ c₁ ⊤ = c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃) := by
    unfold zeta1; rw [ite_eq_left le_top]
  have hk := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r₃ * a₃₁ / d₃)
  have hval : clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ ⊤) c₁ =
      envelope d₃ r₃ c₁ := by
    rw [hz, clairautLine_eq_sub_sq _ _ _ _ hd₃.ne']
    unfold envelope
    have : c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃) - c₁ / (2 * d₃) =
        -Real.sqrt (r₃ * a₃₁ / d₃) := by ring
    rw [this, neg_sq, hk]
    field_simp
    ring
  rw [hval]
  have hc₁0 : (0 : ℝ) < c₁ := hc₂.trans hc
  have henvp : ∀ s, c₁ ≤ s → 0 ≤ envelope d₃ r₃ s := by
    intro s hs
    unfold envelope
    have h3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d₃ * r₃)
    have h4 : 2 * Real.sqrt (d₃ * r₃) ≤ s := hc₁.trans hs
    have : 4 * (d₃ * r₃) ≤ s ^ 2 := by nlinarith [Real.sqrt_nonneg (d₃ * r₃)]
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  refine le_at_of_le_right hd₃ hR hsub hc₁0 (contDiff_envelope d₃ r₃).continuous.continuousAt
    (eventually_nhdsWithin_of_forall fun s hs => ?_) (henvp c₁ le_rfl)
  have hs0 : 0 < s := hc₁0.trans hs
  by_cases hpos : 0 < ρ s
  · have hm : ∀ᶠ t in 𝓝[≠] s, r₃ ≤ R t :=
      nhdsWithin_le_nhds ((hR1 s hs).mono fun t ht => ht.ge)
    have := hsub.le_sq_div_sub hd₃ isOpen_Ioi hR hs0 hpos hm
    unfold envelope; exact this
  · push Not at hpos; linarith [henvp s (le_of_lt hs)]

/-- **At `c₂`**: `ρ(c₂) ≤ rightPart d₃ (r₃(1 − a₃₁)) ζ c₂` (outflow comparison on `(c₂, c₁)`, then
the cone bound). -/
theorem sub_le_middle_c₂ (hd₃ : 0 < d₃) (hc₂ : 0 < c₂) (hc : c₂ < c₁) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hR : LocBdd R (Ioi 0)) (hsub : IsSpeedSub d₃ R (Ioi 0) ρ)
    (hR2 : ∀ s ∈ Ioo c₂ c₁, ∀ᶠ t in 𝓝 s, R t = r₃ * (1 - a₃₁))
    (hpos : ∀ s ∈ Ioo c₂ c₁, 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s)
    (hpos₂ : 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂)
    (hc₁ : ρ c₁ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁) :
    ρ c₂ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ := by
  have hsubset : Ioo c₂ c₁ ⊆ Ioi 0 := fun s hs => hc₂.trans hs.1
  have hc₁0 : (0 : ℝ) < c₁ := hc₂.trans hc
  have hle : ∀ s ∈ Ioo c₂ c₁, ρ s ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s := by
    refine le_of_isSpeedSub_of_isOutflowBarrier (S := ρ c₂ + 1) hd₃ (hR.mono hsubset)
      (hsub.mono isOpen_Ioo hsubset)
      (isOutflowBarrier_rightPart hd₃ hζ (fun s hs => hc₂.trans hs.1) hpos
        (fun s hs => (liminf_punct_eq (hR2 s hs)).ge)) hc₂.le ?_ ?_
    · have := hsub.1 c₂ hc₂ (ρ c₂ + 1) (by linarith)
      have h2 : ∀ᶠ s in 𝓝[>] c₂, ρ s < ρ c₂ + 1 :=
        nhdsWithin_mono c₂ (fun s hs => hc₂.trans hs) this
      exact h2.mono fun s hs => hs.le
    · intro ε hε
      have h1 := hsub.1 c₁ hc₁0 (ρ c₁ + ε / 2) (by linarith)
      rw [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds hc₁0)] at h1
      have h2 : ∀ᶠ s in 𝓝 c₁, rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁ - ε / 2 <
          rightPart d₃ (r₃ * (1 - a₃₁)) ζ s :=
        continuous_rightPart.continuousAt.eventually (eventually_gt_nhds (by linarith))
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with s hs1 hs2
      linarith
  refine le_at_of_le_right hd₃ hR hsub hc₂ continuous_rightPart.continuousAt ?_ hpos₂
  filter_upwards [Ioo_mem_nhdsGT hc] with s hs
  exact hle s hs

/-- **The free boundary point, kink branches**: if `ρ(c₂) ≤ ℓ_μ(c₂)`, `d₃μ² ≤ R₂` and
`R = R₂` near every point of `(s*, c₂)`, `s* = d₃μ + R₂/μ < c₂`, then `ρ(s*) ≤ 0`. -/
theorem sub_le_zero_left (hd₃ : 0 < d₃) {R₂ μ : ℝ} (hR₂ : 0 < R₂) (hμ : 0 < μ)
    (hμR : d₃ * μ ^ 2 ≤ R₂) (hμc : d₃ * μ + R₂ / μ < c₂)
    (hR : LocBdd R (Ioi 0)) (hsub : IsSpeedSub d₃ R (Ioi 0) ρ)
    (hR3 : ∀ s ∈ Ioo (d₃ * μ + R₂ / μ) c₂, ∀ᶠ t in 𝓝 s, R t = R₂)
    (hV : ρ c₂ ≤ clairautLine d₃ R₂ μ c₂) :
    ρ (d₃ * μ + R₂ / μ) ≤ 0 := by
  set sStar := d₃ * μ + R₂ / μ with hsStar
  have hs0 : 0 < sStar := by positivity
  have hc₂ : 0 < c₂ := hs0.trans hμc
  have h2d : 2 * d₃ * μ ≤ sStar := by
    have : d₃ * μ ≤ R₂ / μ := by rw [le_div_iff₀ hμ]; nlinarith
    linarith
  have hline : ∀ s, clairautLine d₃ R₂ μ s = μ * (s - sStar) := by
    intro s; unfold clairautLine; rw [hsStar]; field_simp; ring
  have hsubset : Ioo sStar c₂ ⊆ Ioi 0 := fun s hs => hs0.trans hs.1
  have hcmp : ∀ ε > (0 : ℝ), ∀ s ∈ Ioo sStar c₂, ρ s ≤ zeroKink μ sStar ε s := by
    intro ε hε
    refine le_of_isSpeedSub_of_isOutflowBarrier (S := ρ sStar + 1) hd₃ (hR.mono hsubset)
      (hsub.mono isOpen_Ioo hsubset) ⟨(contDiff_zeroKink μ sStar hε).continuous.continuousOn,
        fun t _ => (le_max_left _ _).trans (zeroKink_ge μ sStar ε t hμ.le),
        fun t₀ ht₀ => ⟨zeroKink μ sStar ε, contDiff_zeroKink μ sStar hε, rfl,
          Eventually.of_forall fun _ => le_rfl, ?_, ?_, ?_⟩⟩ hs0.le ?_ ?_
    · rw [(hasDerivAt_zeroKink μ sStar hε t₀).deriv]
      exact (zeroKink_slope hμ.le hε).1
    · rw [(hasDerivAt_zeroKink μ sStar hε t₀).deriv]
      have h1 := (zeroKink_slope (s := t₀) (sStar := sStar) hμ.le hε).2
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d₃)
      linarith [ht₀.1]
    · rw [(hasDerivAt_zeroKink μ sStar hε t₀).deriv, liminf_punct_eq (hR3 t₀ ht₀)]
      exact zeroKink_residual hd₃ hμ hε hμR
    · have := hsub.1 sStar hs0 (ρ sStar + 1) (by linarith)
      have h2 : ∀ᶠ s in 𝓝[>] sStar, ρ s < ρ sStar + 1 :=
        nhdsWithin_mono sStar (fun s hs => hs0.trans hs) this
      exact h2.mono fun s hs => hs.le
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
  have hle : ∀ s ∈ Ioo sStar c₂, ρ s ≤ max 0 (μ * (s - sStar)) := by
    intro s hs
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 := hcmp (δ / μ) (by positivity) s hs
    have h2 := zeroKink_le μ sStar (δ / μ) s hμ.le (by positivity)
    have h4 : μ * (δ / μ) / 2 ≤ δ := by rw [mul_div_cancel₀ _ hμ.ne']; linarith
    linarith
  have h := le_at_of_le_right hd₃ hR hsub hs0
    (continuous_const.max (by fun_prop : Continuous fun s => μ * (s - sStar))).continuousAt
    (by filter_upwards [Ioo_mem_nhdsGT hμc] with s hs; exact hle s hs) (le_max_left _ _)
  simpa using h

/-- **The free boundary point, envelope branch**: if `R = R₂` near every point of
`(2√(d₃R₂), c₂)`, then `ρ(2√(d₃R₂)) ≤ 0`. -/
theorem sub_le_zero_env (hd₃ : 0 < d₃) {R₂ : ℝ} (hR₂ : 0 < R₂)
    (hc : 2 * Real.sqrt (d₃ * R₂) < c₂)
    (hR : LocBdd R (Ioi 0)) (hsub : IsSpeedSub d₃ R (Ioi 0) ρ)
    (hR3 : ∀ s ∈ Ioo (2 * Real.sqrt (d₃ * R₂)) c₂, ∀ᶠ t in 𝓝 s, R t = R₂) :
    ρ (2 * Real.sqrt (d₃ * R₂)) ≤ 0 := by
  set q := 2 * Real.sqrt (d₃ * R₂) with hq
  have hq0 : 0 < q := by rw [hq]; have := Real.sqrt_pos.2 (mul_pos hd₃ hR₂); positivity
  have hq2 : q ^ 2 = 4 * (d₃ * R₂) := by
    rw [hq, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hle : ∀ s ∈ Ioo q c₂, ρ s ≤ max 0 (s ^ 2 / (4 * d₃) - R₂) := by
    intro s hs
    by_cases hpos : 0 < ρ s
    · have hm : ∀ᶠ t in 𝓝[≠] s, R₂ ≤ R t :=
        nhdsWithin_le_nhds ((hR3 s hs).mono fun t ht => ht.ge)
      exact (hsub.le_sq_div_sub hd₃ isOpen_Ioi hR (hq0.trans hs.1) hpos hm).trans
        (le_max_right _ _)
    · push Not at hpos; exact hpos.trans (le_max_left _ _)
  have h := le_at_of_le_right hd₃ hR hsub hq0
    (continuous_const.max (by fun_prop : Continuous fun s => s ^ 2 / (4 * d₃) - R₂)).continuousAt
    (by filter_upwards [Ioo_mem_nhdsGT hc] with s hs; exact hle s hs) (le_max_left _ _)
  have e : q ^ 2 / (4 * d₃) - R₂ = 0 := by rw [hq2]; field_simp; ring
  rw [e, max_self] at h
  exact h

/-- **A sub-solution vanishes at the right-hand side of (1.17)** (hypotheses of Theorem C on
the parameters; coefficient `𝓡` near every point of `(s, c₂) ∪ (c₂, c₁) ∪ (c₁, ∞)`). -/
theorem sub_le_zero_sNlpFormula (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (ha₃ : a₃₁ + a₃₂ < 1) (hc₂ : 0 < c₂) (hc : c₂ < c₁) (hlam : 0 < lam)
    (hσ : sigma3 d₃ r₃ lam < c₂)
    (hR : LocBdd R (Ioi 0)) (hsub : IsSpeedSub d₃ R (Ioi 0) ρ)
    (hR1 : ∀ s, c₁ < s → ∀ᶠ t in 𝓝 s, R t = r₃)
    (hR2 : ∀ s ∈ Ioo c₂ c₁, ∀ᶠ t in 𝓝 s, R t = r₃ * (1 - a₃₁))
    (hR3 : ∀ s, sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam < s → s < c₂ →
      ∀ᶠ t in 𝓝 s, R t = r₃ * (1 - a₃₂))
    (hgr : lam ≠ ⊤ → ∃ K, ∀ᶠ s in atTop, ρ s ≤ lam.toReal * s + K) :
    ρ (sNlpFormula d₃ r₃ a₃₁ a₃₂ c₁ c₂ lam) ≤ 0 := by
  have ha₃₁1 : a₃₁ < 1 := by linarith
  have ha₃₂1 : a₃₂ < 1 := by linarith
  have hR₂ : 0 < r₃ * (1 - a₃₂) := by nlinarith
  have hc₂' := sqrt_lt_c₂_of_sigma3_lt hd₃ hr₃ ha₃₂ hlam hσ
  obtain ⟨hζc₁, hmid, hζ0⟩ := zeta1_facts (c₁ := c₁) hd₃ hr₃ ha₃₁ ha₃₁1 hc₂ hc hlam hσ
  have hc₁v : ρ c₁ ≤ clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta1 d₃ r₃ a₃₁ c₁ lam) c₁ := by
    have h2 : 2 * Real.sqrt (d₃ * r₃) < c₂ := (two_sqrt_le_sigma3 hd₃ hr₃ hlam).trans_lt hσ
    rcases eq_top_or_lt_top lam with rfl | hfin
    · exact sub_le_zeta1_top hd₃ hr₃ ha₃₁ hc₂ hc (h2.trans hc).le hR hsub hR1
    · set l := lam.toReal with hl
      have hl0 : 0 < l := ENNReal.toReal_pos hlam.ne' hfin.ne
      have hlam' : lam = ENNReal.ofReal l := (ENNReal.ofReal_toReal hfin.ne).symm
      obtain ⟨K, hK⟩ := hgr hfin.ne
      refine sub_le_zeta1_fin hd₃ hr₃ ha₃₁ hc₂ hc hl0 hlam' ?_ hR hsub hR1 hK
      intro s hs
      rw [hlam'] at hσ
      exact rightPart_nonneg hd₃ hr₃ hl0 (hσ.trans hc) s (le_of_lt hs)
  set ζ := zeta1 d₃ r₃ a₃₁ c₁ lam with hζ
  have hposM : ∀ s ∈ Ioo c₂ c₁, 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ s :=
    fun s hs => (hmid s hs.1.le hs.2.le).le
  have hposM₂ : 0 ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ := (hmid c₂ le_rfl hc.le).le
  have hV : 0 < rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ := hmid c₂ le_rfl hc.le
  have hc₁r : ρ c₁ ≤ rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₁ := by
    rw [rightPart_eq_of_le hζc₁]; exact hc₁v
  have hc₂v := sub_le_middle_c₂ hd₃ hc₂ hc hζ0.le hR hsub hR2 hposM hposM₂ hc₁r
  have hsqrt : ∀ μ : ℝ, 0 < μ → μ ≤ Real.sqrt (r₃ * (1 - a₃₂) / d₃) →
      d₃ * μ ^ 2 ≤ r₃ * (1 - a₃₂) := by
    intro μ hμ hμR
    have h0 : 0 ≤ r₃ * (1 - a₃₂) / d₃ := by positivity
    have := pow_le_pow_left₀ hμ.le hμR 2
    rw [Real.sq_sqrt h0, le_div_iff₀ hd₃] at this
    linarith
  unfold sNlpFormula at hR3 ⊢
  simp only [← hζ] at hR3 ⊢
  split_ifs at hR3 ⊢ with B1 B2
  · -- branch 1: `c₂/(2d₃) < ζ₁`, `a₃₁ < a₃₂`
    obtain ⟨hlt, ha, hle⟩ := B1
    have hζc : c₂ < 2 * d₃ * ζ := by rw [div_lt_iff₀ (by positivity)] at hlt; linarith
    have he : rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ = envelope d₃ (r₃ * (1 - a₃₁)) c₂ := by
      unfold rightPart; rw [ite_eq_left hζc.le]
    have hline : 0 < clairautLine d₃ (r₃ * (1 - a₃₂)) (lambdaNlp1 d₃ r₃ a₃₁ a₃₂ c₂) c₂ := by
      rw [clairautLine_lambdaNlp1_c₂ hd₃ hr₃ ha.le, ← he]; exact hV
    have hμ := pos_of_clairautLine hd₃ hR₂ hc₂.le hline
    have hμc := lt_of_clairautLine_pos hμ hline
    rw [he, ← clairautLine_lambdaNlp1_c₂ hd₃ hr₃ ha.le] at hc₂v
    exact sub_le_zero_left hd₃ hR₂ hμ (hsqrt _ hμ hle) hμc hR hsub
      (fun s hs => hR3 s hs.1 hs.2) hc₂v
  · -- branch 2: `ζ₁ ≤ c₂/(2d₃)`
    obtain ⟨hle, hμle, hor⟩ := B2
    have hζc : 2 * d₃ * ζ ≤ c₂ := by rw [le_div_iff₀ (by positivity)] at hle; linarith
    have hD : 0 ≤ (c₂ - 2 * d₃ * ζ) ^ 2 + 4 * d₃ * r₃ * (a₃₂ - a₃₁) := by
      rcases hor with ha | ⟨ha, hz⟩
      · have : 0 < 4 * d₃ * r₃ * (a₃₂ - a₃₁) := by
          have := sub_pos.2 ha; positivity
        positivity
      · unfold zeta2 at hz
        set k := Real.sqrt (r₃ * (a₃₁ - a₃₂) / d₃) with hk
        have hk2 : k ^ 2 = r₃ * (a₃₁ - a₃₂) / d₃ :=
          Real.sq_sqrt (div_nonneg (mul_nonneg hr₃.le (sub_nonneg.2 ha)) hd₃.le)
        have hk0 : 0 ≤ k := Real.sqrt_nonneg _
        have h1 : k < c₂ / (2 * d₃) - ζ := by
          have : c₂ / (2 * d₃) + c₂ / (2 * d₃) = c₂ / d₃ := by field_simp; ring
          linarith
        have h2 : c₂ - 2 * d₃ * ζ = 2 * d₃ * (c₂ / (2 * d₃) - ζ) := by field_simp
        have h3 : k ^ 2 < (c₂ / (2 * d₃) - ζ) ^ 2 := pow_lt_pow_left₀ h1 hk0 two_ne_zero
        rw [h2]
        have h4 : 4 * d₃ * r₃ * (a₃₂ - a₃₁) = -(4 * d₃ ^ 2 * k ^ 2) := by
          rw [hk2]; field_simp; ring
        rw [h4]
        nlinarith [sq_nonneg d₃]
    have he : rightPart d₃ (r₃ * (1 - a₃₁)) ζ c₂ = clairautLine d₃ (r₃ * (1 - a₃₁)) ζ c₂ :=
      rightPart_eq_of_le hζc
    have hline : 0 < clairautLine d₃ (r₃ * (1 - a₃₂)) (lambdaNlp2 d₃ r₃ a₃₁ a₃₂ c₂ ζ) c₂ := by
      rw [clairautLine_lambdaNlp2_c₂ hd₃ hD, ← he]; exact hV
    have hμ := pos_of_clairautLine hd₃ hR₂ hc₂.le hline
    have hμc := lt_of_clairautLine_pos hμ hline
    rw [he, ← clairautLine_lambdaNlp2_c₂ hd₃ hD] at hc₂v
    exact sub_le_zero_left hd₃ hR₂ hμ (hsqrt _ hμ hμle) hμc hR hsub
      (fun s hs => hR3 s hs.1 hs.2) hc₂v
  · -- branch 3: the envelope
    have e : d₃ * r₃ * (1 - a₃₂) = d₃ * (r₃ * (1 - a₃₂)) := by ring
    rw [e] at hR3 hc₂' ⊢
    exact sub_le_zero_env hd₃ hR₂ hc₂' hR hsub (fun s hs => hR3 s hs.1 hs.2)

end LiuLiuLam.Internal.ThmAC

end
