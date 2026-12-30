/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmCFinal
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Zeta2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The explicit solution of (1.9) when `ρ(c₂)` would exceed `c₂²/(4d₃) − r₃(1 − a₃₂)`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Theorem C, (1.17)–(1.18), and Appendix C (pp. 42–45). If the
line of slope `ζ₁` takes at `c₂` a value above `E₂(c₂) = c₂²/(4d₃) − r₃(1 − a₃₂)` (possible only
for `a₃₁ > a₃₂`), the solution on `[c₂, c₁]` is the minimum of that function and of the line of
slope `ζ₂` (`zeta2`) through `(c₂, E₂(c₂))` (followed by the envelope), and on `[0, c₂]` it is
`max(0, E₂)`.

* `leftPart`, `lpDeriv`: the line of slope `ν` up to `2dν`, then the envelope;
* `hasDerivAt_min_of_eq`: the minimum of two functions with the same value and slope;
* `rhoN`, `isRhoNlp_rhoN`: existence in this configuration.
-/

@[expose] public section

namespace LiuLiuLam.Internal

open Filter Topology Set LiuLiuLam.III
open scoped ENNReal

/-- The line of slope `ν` up to its tangency point `2dν` with the envelope, then the envelope. -/
noncomputable def leftPart (d R₀ ν : ℝ) (s : ℝ) : ℝ :=
  if s ≤ 2 * d * ν then clairautLine d R₀ ν s else envelope d R₀ s

/-- Its slope. -/
noncomputable def lpDeriv (d ν : ℝ) (s : ℝ) : ℝ := if s ≤ 2 * d * ν then ν else s / (2 * d)

theorem hasDerivAt_leftPart {d R₀ ν : ℝ} (hd : 0 < d) (s : ℝ) :
    HasDerivAt (leftPart d R₀ ν) (lpDeriv d ν s) s := by
  have hga : clairautLine d R₀ ν (2 * d * ν) = envelope d R₀ (2 * d * ν) := by
    unfold envelope clairautLine; field_simp; ring
  exact hasDerivAt_ite_le hga (hasDerivAt_clairautLine d R₀ ν s)
    (hasDerivAt_envelope d R₀ s hd.ne') (fun hx => by rw [hx]; field_simp)

theorem leftPart_residual {d R₀ ν : ℝ} (hd : 0 < d) (s : ℝ) :
    leftPart d R₀ ν s - s * lpDeriv d ν s + d * lpDeriv d ν s ^ 2 + R₀ = 0 := by
  unfold leftPart lpDeriv
  split_ifs
  · rw [clairautLine_residual]; ring
  · rw [envelope_residual _ _ _ _ hd.ne']; ring

theorem continuous_leftPart {d R₀ ν : ℝ} : Continuous (leftPart d R₀ ν) := by
  unfold leftPart
  refine Continuous.if_le (contDiff_clairautLine d R₀ ν).continuous
    (contDiff_envelope d R₀).continuous continuous_id continuous_const ?_
  intro s hs
  have hs' : s = 2 * d * ν := hs
  rw [hs']
  unfold envelope clairautLine
  field_simp
  ring

/-- The minimum of two functions agreeing at `x` with the same derivative there. -/
theorem hasDerivAt_min_of_eq {F G : ℝ → ℝ} {p x : ℝ} (hF : HasDerivAt F p x)
    (hG : HasDerivAt G p x) (hFG : F x = G x) :
    HasDerivAt (fun s => min (F s) (G s)) p x := by
  rw [hasDerivAt_iff_tendsto_slope] at hF hG ⊢
  have h1 := hF.min hG
  have h2 := hF.max hG
  rw [min_self] at h1
  rw [max_self] at h2
  have hm : min (F x) (G x) = F x := by rw [hFG, min_self]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun s => ?_) (fun s => ?_)
  · simp only [slope_def_field, hm]
    rcases min_choice (F s) (G s) with h | h <;> rw [h]
    · exact min_le_left _ _
    · rw [hFG]; exact min_le_right _ _
  · simp only [slope_def_field, hm]
    rcases min_choice (F s) (G s) with h | h <;> rw [h]
    · exact le_max_left _ _
    · rw [hFG]; exact le_max_right _ _

variable {d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ} {lam : ℝ≥0∞}

theorem zeta1_le_sub (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₃₁ : 0 < a₃₁) :
    zeta1 d₃ r₃ a₃₁ c₁ lam ≤ c₁ / (2 * d₃) - Real.sqrt (r₃ * a₃₁ / d₃) := by
  unfold zeta1
  split_ifs
  · exact le_rfl
  · have h1 : Real.sqrt (4 * d₃ * r₃ * a₃₁) ≤
        Real.sqrt ((c₁ - 2 * d₃ * lam.toReal) ^ 2 + 4 * d₃ * r₃ * a₃₁) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c₁ - 2 * d₃ * lam.toReal)])
    have h2 : Real.sqrt (4 * d₃ * r₃ * a₃₁) = 2 * d₃ * Real.sqrt (r₃ * a₃₁ / d₃) := by
      rw [show 4 * d₃ * r₃ * a₃₁ = (2 * d₃) ^ 2 * (r₃ * a₃₁ / d₃) by field_simp; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h3 : Real.sqrt (4 * d₃ * r₃ * a₃₁) / (2 * d₃) = Real.sqrt (r₃ * a₃₁ / d₃) := by
      rw [h2]; field_simp
    have h4 : Real.sqrt (4 * d₃ * r₃ * a₃₁) / (2 * d₃) ≤
        Real.sqrt ((c₁ - 2 * d₃ * lam.toReal) ^ 2 + 4 * d₃ * r₃ * a₃₁) / (2 * d₃) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith

/-- The line of slope `ζ₂` for `r₃(1 − a₃₁)` passes through `(c₂, E₂(c₂))` (`a₃₂ ≤ a₃₁`). -/
theorem clairautLine_zeta2_c₂ (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha : a₃₂ ≤ a₃₁) :
    clairautLine d₃ (r₃ * (1 - a₃₁)) (zeta2 d₃ r₃ a₃₁ a₃₂ c₂) c₂ =
      envelope d₃ (r₃ * (1 - a₃₂)) c₂ := by
  rw [clairautLine_eq_sub_sq _ _ _ _ hd₃.ne']
  unfold zeta2 envelope
  have hk := Real.sq_sqrt (div_nonneg (mul_nonneg hr₃.le (sub_nonneg.2 ha)) hd₃.le)
  have : c₂ / (2 * d₃) + Real.sqrt (r₃ * (a₃₁ - a₃₂) / d₃) - c₂ / (2 * d₃) =
      Real.sqrt (r₃ * (a₃₁ - a₃₂) / d₃) := by ring
  rw [this, hk]
  field_simp
  ring

theorem half_le_zeta2 (hd₃ : 0 < d₃) : c₂ ≤ 2 * d₃ * zeta2 d₃ r₃ a₃₁ a₃₂ c₂ := by
  unfold zeta2
  have := Real.sqrt_nonneg (r₃ * (a₃₁ - a₃₂) / d₃)
  have : 2 * d₃ * (c₂ / (2 * d₃)) = c₂ := by field_simp
  nlinarith

theorem leftPart_mono {d R ν s t : ℝ} (hd : 0 < d) (hν : 0 ≤ ν) (hs : 0 ≤ s) (hst : s ≤ t) :
    leftPart d R ν s ≤ leftPart d R ν t := by
  have hmono : MonotoneOn (leftPart d R ν) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_leftPart.continuousOn
      (fun x _ => (hasDerivAt_leftPart hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [interior_Ici] at hx
    have hx' : (0 : ℝ) < x := hx
    rw [(hasDerivAt_leftPart hd x).deriv]
    unfold lpDeriv; split_ifs
    · exact hν
    · positivity
  exact hmono hs (hs.trans hst) hst

/-- The `ζ₂` part. -/
noncomputable def nfE (d r a₁ a₂ c₂ : ℝ) : ℝ → ℝ :=
  leftPart d (r * (1 - a₁)) (zeta2 d r a₁ a₂ c₂)

/-- **The explicit solution in the configuration `ℓ_{ζ₁}(c₂) > E₂(c₂)`.** -/
noncomputable def rhoN (d r a₁ a₂ c₁ c₂ : ℝ) (lam : ℝ≥0∞) (s : ℝ) : ℝ :=
  if s ≤ c₂ then max 0 (rightPart d (r * (1 - a₂)) (c₂ / (2 * d)) s)
  else if s ≤ c₁ then min (midE d r a₁ c₁ lam s) (nfE d r a₁ a₂ c₂ s) else P0 d r lam s

/-- Data at a point of `(c₂, c₁)` for the minimum of two classical solutions. -/
theorem minData {d R₀ s₀ : ℝ} {R ρ F G : ℝ → ℝ} {pF pG : ℝ} (hd : 0 < d)
    (hF : HasDerivAt F pF s₀) (hG : HasDerivAt G pG s₀)
    (hFc : Continuous F) (hGc : Continuous G)
    (hresF : F s₀ - s₀ * pF + d * pF ^ 2 + R₀ = 0)
    (hresG : G s₀ - s₀ * pG + d * pG ^ 2 + R₀ = 0)
    (heq : ∀ᶠ s in 𝓝 s₀, ρ s = min (F s) (G s))
    (hRs : limsup R (𝓝 s₀) = R₀) (hRi : liminf R (𝓝 s₀) = R₀) :
    SupData d R ρ s₀ ∧ SubData d R ρ s₀ := by
  have hρ₀ : ρ s₀ = min (F s₀) (G s₀) := heq.self_of_nhds
  have hle1 : ∀ᶠ s in 𝓝 s₀, ρ s ≤ F s := heq.mono fun s hs => hs ▸ min_le_left _ _
  have hle2 : ∀ᶠ s in 𝓝 s₀, ρ s ≤ G s := heq.mono fun s hs => hs ▸ min_le_right _ _
  constructor
  · rcases le_total (F s₀) (G s₀) with h | h
    · have h0 : F s₀ = ρ s₀ := by rw [hρ₀, min_eq_left h]
      refine ⟨F, F, pF, pF, hF, hF, h0, h0, nhdsWithin_le_nhds hle1, nhdsWithin_le_nhds hle1,
        fun q h1 h2 => ?_⟩
      rw [le_antisymm h2 h1, ← h0, hRs]; linarith
    · have h0 : G s₀ = ρ s₀ := by rw [hρ₀, min_eq_right h]
      refine ⟨G, G, pG, pG, hG, hG, h0, h0, nhdsWithin_le_nhds hle2, nhdsWithin_le_nhds hle2,
        fun q h1 h2 => ?_⟩
      rw [le_antisymm h2 h1, ← h0, hRs]; linarith
  · rcases lt_trichotomy (F s₀) (G s₀) with h | h | h
    · have heq' : ∀ᶠ s in 𝓝 s₀, ρ s = F s := by
        have hlt : F s₀ - G s₀ < 0 := by linarith
        have : ∀ᶠ s in 𝓝 s₀, F s < G s :=
          ((hFc.sub hGc).continuousAt.eventually (eventually_lt_nhds hlt)).mono
            fun s hs => by simp only [Pi.sub_apply] at hs; linarith
        filter_upwards [heq, this] with s h1 h2
        rw [h1, min_eq_left h2.le]
      refine subData_of_eventuallyEq hF heq' ?_
      rw [heq'.self_of_nhds, hRi]; linarith
    · rcases lt_trichotomy pF pG with hp | hp | hp
      · -- `G` below `F` on the left
        have hD : HasDerivAt (fun s => G s - F s) (pG - pF) s₀ := hG.sub hF
        obtain ⟨hl, hr⟩ := eventually_neg_left_pos_right hD (by linarith) (by simp [h])
        have hsum : d * (pF + pG) = s₀ := by
          have : (pF - pG) * (d * (pF + pG) - s₀) = 0 := by
            rw [h] at hresF; linear_combination hresF - hresG
          rcases mul_eq_zero.1 this with h' | h'
          · exact absurd (by linarith : pF = pG) hp.ne
          · linarith
        have h0F : F s₀ = ρ s₀ := by rw [hρ₀, h, min_self]
        have h0G : G s₀ = ρ s₀ := by rw [hρ₀, h, min_self]
        refine ⟨G, F, pG, pF, hG, hF, h0G, h0F, ?_, ?_, fun q h1 h2 => ?_⟩
        · filter_upwards [nhdsWithin_le_nhds heq, hl] with s h1 h2
          rw [h1, min_eq_right (by linarith)]
        · filter_upwards [nhdsWithin_le_nhds heq, hr] with s h1 h2
          rw [h1, min_eq_left (by linarith)]
        · rw [← h0F, hRi]
          have h3 : d * q ≤ d * pG := mul_le_mul_of_nonneg_left h2 hd.le
          exact residual_nonpos_of_ge hresF h1 (by linarith)
      · have hmin : HasDerivAt (fun s => min (F s) (G s)) pF s₀ :=
          hasDerivAt_min_of_eq hF (hp ▸ hG) h
        refine subData_of_eventuallyEq hmin heq ?_
        rw [hρ₀, h, min_self, ← h, hRi]; linarith
      · -- `F` below `G` on the left
        have hD : HasDerivAt (fun s => F s - G s) (pF - pG) s₀ := hF.sub hG
        obtain ⟨hl, hr⟩ := eventually_neg_left_pos_right hD (by linarith) (by simp [h])
        have hsum : d * (pF + pG) = s₀ := by
          have : (pF - pG) * (d * (pF + pG) - s₀) = 0 := by
            rw [h] at hresF; linear_combination hresF - hresG
          rcases mul_eq_zero.1 this with h' | h'
          · exact absurd (by linarith : pF = pG) hp.ne'
          · linarith
        have h0F : F s₀ = ρ s₀ := by rw [hρ₀, h, min_self]
        have h0G : G s₀ = ρ s₀ := by rw [hρ₀, h, min_self]
        refine ⟨F, G, pF, pG, hF, hG, h0F, h0G, ?_, ?_, fun q h1 h2 => ?_⟩
        · filter_upwards [nhdsWithin_le_nhds heq, hl] with s h1 h2
          rw [h1, min_eq_left (by linarith)]
        · filter_upwards [nhdsWithin_le_nhds heq, hr] with s h1 h2
          rw [h1, min_eq_right (by linarith)]
        · rw [← h0G, hRi]
          have h3 : d * q ≤ d * pF := mul_le_mul_of_nonneg_left h2 hd.le
          exact residual_nonpos_of_ge hresG h1 (by linarith)
    · have heq' : ∀ᶠ s in 𝓝 s₀, ρ s = G s := by
        have hlt : G s₀ - F s₀ < 0 := by linarith
        have : ∀ᶠ s in 𝓝 s₀, G s < F s :=
          ((hGc.sub hFc).continuousAt.eventually (eventually_lt_nhds hlt)).mono
            fun s hs => by simp only [Pi.sub_apply] at hs; linarith
        filter_upwards [heq, this] with s h1 h2
        rw [h1, min_eq_right h2.le]
      refine subData_of_eventuallyEq hG heq' ?_
      rw [heq'.self_of_nhds, hRi]; linarith

end LiuLiuLam.Internal
