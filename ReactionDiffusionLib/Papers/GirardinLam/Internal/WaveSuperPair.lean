/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.Rescale
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# A wave of the `F_δ` system as a super-pair on a moving left half-line

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.4 (super-solution for Proposition 1.5). Our route differs from the paper's:
only the left part of the paper's super-solution is used,
`ū = min(1, φ_δ(x − ct − Y))`, `v̲ = max(0, ψ_δ(x − ct − Y) − ε)`, where `(φ_δ, ψ_δ)` is a
wave of `F_δ : (u, v) ↦ (u(1 + δ − u − av), rv(1 − 2δ − v − bu))`, on a moving left half-line
`{x < X(t)}`; the right part of the paper (`w̄_δ`, `ω_δ`, Lemmas 4.5, 4.14, 4.15) is replaced by the
order on the boundary `x = X(t)`, which is checked in the proof of Proposition 1.5 from the
barriers. The cut `max(0, ψ_δ − ε)` replaces `θ_δ` (§4.1.6, Lemmas 4.10, 4.12): it is a subsolution
of the `v`-equation as soon as `ε ≤ 2δψ_δ` where `φ_δ < 1`, and `b ≥ 1` on `{φ_δ ≥ 1}` (where
`ū = 1`) (residual identity `ψ(h − 2δ) − (ψ − ε)(h + ε) = ε h − 2δψ − ε(ψ − ε)`,
`h = 1 − ψ − bū`). The condition `aε ≤ δ` belongs to the inequality for `ū = φ_δ` in the
`u`-equation, not to the `v`-equation.

## Main statements

* `GirardinLam.Internal.lvClassical_le_superPair_leftHalf`
* `GirardinLam.Internal.hasC21_travel`
* `GirardinLam.Internal.lvClassical_le_deltaWave`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.ODE

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Order against a generalized super-pair on a moving left half-line** `{t > t₀, x < r₂(t)}`
(upper `u`, lower `v`), with the order at `t = t₀` and on `x = r₂(t)`. -/
theorem lvClassical_le_superPair_leftHalf (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {r₂ : ℝ → ℝ}
    (hr₂ : ContinuousOn r₂ (Ici t₀)) {us vs : ℝ × ℝ → ℝ}
    (hsup : IsGenSuperPair 1 d (fun _ => 0) (fun _ => 0) (lvR₁ a) (lvR₂ r b) us vs
      (openLeftHalf t₀ r₂))
    (hcu : ContinuousOn us (closedLeftHalf t₀ r₂)) (hcv : ContinuousOn vs (closedLeftHalf t₀ r₂))
    (hbd : ∃ M : ℝ, ∀ p ∈ closedLeftHalf t₀ r₂, |us p| ≤ M ∧ |vs p| ≤ M)
    (hnn : ∀ p ∈ openLeftHalf t₀ r₂, 0 ≤ us p ∧ 0 ≤ vs p)
    (h0 : ∀ x, x ≤ r₂ t₀ → u t₀ x ≤ us (t₀, x) ∧ vs (t₀, x) ≤ v t₀ x)
    (hbdry : ∀ t, t₀ ≤ t → u t (r₂ t) ≤ us (t, r₂ t) ∧ vs (t, r₂ t) ≤ v t (r₂ t)) :
    ∀ t, t₀ ≤ t → ∀ x, x ≤ r₂ t → u t x ≤ us (t, x) ∧ vs (t, x) ≤ v t x := by
  intro t ht x hx
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hO := isOpen_openLeftHalf hr₂
  have hOs : openLeftHalf t₀ r₂ ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨ht₀.trans_lt hp.1, trivial⟩
  obtain ⟨hsub, -⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol hO hOs
  obtain ⟨M, hM⟩ := hbd
  have hI : closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ t} ⊆ closedLeftHalf t₀ r₂ := inter_subset_left
  have hI0 : closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.trans hp.1.1, trivial⟩
  exact compComparison_leftHalf (t₀ := t₀) (T₁ := t) hr₂ zero_le_one hd.le
    (pairCoeffHyp_lvM ha hr.le hb _) (isCompetitive_lvM ha hr.le hb _)
    (hsol.1.mono hI0) (hsol.2.1.mono hI0) (hcu.mono hI) (hcv.mono hI)
    ⟨max M 1, fun p hp => ⟨
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.1.1], h1.1.2⟩).trans (le_max_right _ _),
      by
        have h1 := hmem p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.2.1], h1.2.2⟩).trans (le_max_right _ _),
      (hM p (hI hp)).1.trans (le_max_left _ _), (hM p (hI hp)).2.trans (le_max_left _ _)⟩⟩
    hsub (isGenSuperPair_lvM hsup hnn) h0 (fun s hs => hbdry s hs.1) (t, x) ⟨ht, hx⟩ le_rfl

/-- `C^{2,1}` structure of the traveling function `q ↦ F(q.2 − c q.1 − Y)`. -/
theorem hasC21_travel {F G H : ℝ → ℝ} {c Y : ℝ} {O : Set (ℝ × ℝ)}
    (hF : ∀ ξ, HasDerivAt F (G ξ) ξ) (hG : ∀ ξ, HasDerivAt G (H ξ) ξ)
    (hGc : Continuous G) (hHc : Continuous H) :
    HasC21 (fun q => F (q.2 - c * q.1 - Y)) (fun q => G (q.2 - c * q.1 - Y) * -c)
      (fun q => G (q.2 - c * q.1 - Y)) (fun q => H (q.2 - c * q.1 - Y)) O := by
  have hξc : Continuous fun q : ℝ × ℝ => q.2 - c * q.1 - Y := by fun_prop
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_, ?_, ?_, ?_⟩
  · have hin : HasDerivAt (fun s => q.2 - c * s - Y) (-c) q.1 := by
      have := (((hasDerivAt_id q.1).const_mul c).const_sub q.2).sub_const Y
      exact this.congr_deriv (by simp)
    exact (hF _).comp q.1 hin
  · have hin : HasDerivAt (fun y => y - c * q.1 - Y) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const _).sub_const _
    exact ((hF _).comp q.2 hin).congr_deriv (mul_one _)
  · have hin : HasDerivAt (fun y => y - c * q.1 - Y) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const _).sub_const _
    exact ((hG _).comp q.2 hin).congr_deriv (mul_one _)
  · exact ((hGc.comp hξc).mul continuous_const).continuousOn
  · exact (hGc.comp hξc).continuousOn
  · exact (hHc.comp hξc).continuousOn

/-- **A wave of the `F_δ` system as a super-pair on a moving left half-line.** Let
`(φ, ψ)` satisfy the wave equations of `F_δ` at speed `c`, with `φ, ψ ≥ 0`, `ψ ≤ 1`, let
`b ≥ 1`, and let `0 ≤ ε`, `aε ≤ δ`, and `ε ≤ 2δψ` wherever `φ < 1`. Then
`u ≤ min(1, φ(x − ct − Y))` and `v ≥ max(0, ψ(x − ct − Y) − ε)` on `{t ≥ T, x ≤ X(t)}` as soon
as this order holds at `t = T` and on `x = X(t)`. -/
theorem lvClassical_le_deltaWave (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {δ c Y ε T : ℝ} (hT : 0 ≤ T)
    {X : ℝ → ℝ} (hX : Continuous X) {φ ψ : ℝ → ℝ}
    (hφ2 : ContDiff ℝ 2 φ) (hψ2 : ContDiff ℝ 2 ψ)
    (hφeq : ∀ ξ, deriv (deriv φ) ξ + c * deriv φ ξ + φ ξ * (1 + δ - φ ξ - a * ψ ξ) = 0)
    (hψeq : ∀ ξ, d * deriv (deriv ψ) ξ + c * deriv ψ ξ +
      r * ψ ξ * (1 - 2 * δ - ψ ξ - b * φ ξ) = 0)
    (hφ0 : ∀ ξ, 0 ≤ φ ξ) (hψ0 : ∀ ξ, 0 ≤ ψ ξ) (hψ1 : ∀ ξ, ψ ξ ≤ 1)
    (hε : 0 ≤ ε) (haε : a * ε ≤ δ) (hεψ : ∀ ξ, φ ξ < 1 → ε ≤ 2 * δ * ψ ξ)
    (h0 : ∀ x, x ≤ X T → u T x ≤ min 1 (φ (x - c * T - Y)) ∧
      max 0 (ψ (x - c * T - Y) - ε) ≤ v T x)
    (hbdry : ∀ t, T ≤ t → u t (X t) ≤ min 1 (φ (X t - c * t - Y)) ∧
      max 0 (ψ (X t - c * t - Y) - ε) ≤ v t (X t)) :
    ∀ t, T ≤ t → ∀ x, x ≤ X t → u t x ≤ min 1 (φ (x - c * t - Y)) ∧
      max 0 (ψ (x - c * t - Y) - ε) ≤ v t x := by
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨hφ1, hφ1'⟩ := hasDerivAt_of_contDiff_two hφ2
  obtain ⟨hψ1', hψ1''⟩ := hasDerivAt_of_contDiff_two hψ2
  have hφd : Continuous (deriv φ) := hφ2.continuous_deriv (by norm_num)
  have hψd : Continuous (deriv ψ) := hψ2.continuous_deriv (by norm_num)
  have hφdd : Continuous (deriv (deriv φ)) := by
    have : ContDiff ℝ 1 (deriv φ) := hφ2.deriv'
    exact this.continuous_deriv le_rfl
  have hψdd : Continuous (deriv (deriv ψ)) := by
    have : ContDiff ℝ 1 (deriv ψ) := hψ2.deriv'
    exact this.continuous_deriv le_rfl
  set ξf : ℝ × ℝ → ℝ := fun q => q.2 - c * q.1 - Y with hξf
  have hξc : Continuous ξf := by fun_prop
  set uS : ℝ × ℝ → ℝ := fun q => min 1 (φ (ξf q)) with huS
  set vS : ℝ × ℝ → ℝ := fun q => max 0 (ψ (ξf q) - ε) with hvS
  have huSc : Continuous uS := continuous_const.min (hφ2.continuous.comp hξc)
  have hvSc : Continuous vS :=
    continuous_const.max ((hψ2.continuous.comp hξc).sub continuous_const)
  set D := openLeftHalf T X with hD
  have hDo : IsOpen D := isOpen_openLeftHalf hX.continuousOn
  have huS0 : ∀ q, 0 ≤ uS q := fun q => le_min zero_le_one (hφ0 _)
  have huS1 : ∀ q, uS q ≤ 1 := fun q => min_le_left _ _
  have hvS0 : ∀ q, 0 ≤ vS q := fun q => le_max_left _ _
  have hvS1 : ∀ q, vS q ≤ 1 := fun q => max_le zero_le_one (by linarith [hψ1 (ξf q)])
  -- the `u`-component
  have hsupU : IsGenSuperD 1 (fun _ => 0) (frozenV (lvR₁ a) vS) uS D := by
    refine ⟨huSc.continuousOn, fun q hq => ?_⟩
    by_cases h1 : φ (ξf q) ≤ 1
    · refine ⟨D, hDo, hq, subset_rfl, fun q => φ (ξf q), _, _, _,
        hasC21_travel (c := c) (Y := Y) hφ1 hφ1' hφd hφdd,
        fun q' _ => min_le_right _ _, by simp only [huS, min_eq_right h1], ?_⟩
      simp only [parabolicOpD, frozenV, lvR₁]
      have hv : a * (ψ (ξf q) - vS q) ≤ δ := by
        have : ψ (ξf q) - vS q ≤ ε := by
          simp only [hvS]; linarith [le_max_right 0 (ψ (ξf q) - ε)]
        nlinarith
      have e : deriv φ (ξf q) * -c - 1 * deriv (deriv φ) (ξf q) - 0 * deriv φ (ξf q) -
          φ (ξf q) * (1 - φ (ξf q) - a * vS q) =
          φ (ξf q) * (δ - a * (ψ (ξf q) - vS q)) := by
        have := hφeq (ξf q)
        linear_combination -this
      rw [e]
      exact mul_nonneg (hφ0 _) (by linarith)
    · push Not at h1
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 1, _, _, _, hasC21_const 1 D,
        fun q' _ => huS1 q', by simp only [huS, min_eq_left h1.le], ?_⟩
      simp only [parabolicOpD, frozenV, lvR₁]
      have := mul_nonneg ha (hvS0 q)
      nlinarith
  -- the `v`-component
  have hsubV : IsGenSubD d (fun _ => 0) (frozenU (lvR₂ r b) uS) vS D := by
    refine ⟨hvSc.continuousOn, fun q hq => ?_⟩
    by_cases h1 : 0 ≤ ψ (ξf q) - ε
    · refine ⟨D, hDo, hq, subset_rfl, fun q => ψ (ξf q) - ε, fun q => deriv ψ (ξf q) * -c,
        fun q => deriv ψ (ξf q), fun q => deriv (deriv ψ) (ξf q), ?_,
        fun q' _ => le_max_right _ _, by simp only [hvS, max_eq_right h1], ?_⟩
      · have h := hasC21_travel (O := D) (c := c) (Y := Y) hψ1' hψ1'' hψd hψdd
        exact ⟨fun q hq => (h.hasDerivAt_t q hq).sub_const ε,
          fun q hq => (h.hasDerivAt_x q hq).sub_const ε, h.hasDerivAt_xx, h.continuousOn_t,
          h.continuousOn_x, h.continuousOn_xx⟩
      · simp only [parabolicOpD, frozenU, lvR₂]
        set p := ψ (ξf q) with hp
        set f := φ (ξf q) with hf
        set w := uS q with hw
        have hwf : w ≤ f := min_le_right _ _
        have hw0 : 0 ≤ w := huS0 q
        have hp0 : 0 ≤ p := hψ0 _
        -- `ε h ≤ 2δψ + ε(ψ − ε)` with `h = 1 − ψ − b w`
        have key : ε * (1 - p - b * w) ≤ 2 * δ * p + ε * (p - ε) := by
          by_cases hf1 : f < 1
          · have h2 := hεψ _ hf1
            have : ε * (1 - p - b * w) ≤ ε := by
              have : 1 - p - b * w ≤ 1 := by nlinarith
              nlinarith
            nlinarith
          · push Not at hf1
            have hw1 : w = 1 := by simp only [hw, huS]; exact min_eq_left hf1
            rw [hw1]
            have : 1 - p - b * 1 ≤ 0 := by linarith
            have : ε * (1 - p - b * 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε this
            have hδ : 0 ≤ δ := by nlinarith
            nlinarith
        have e : deriv ψ (ξf q) * -c - d * deriv (deriv ψ) (ξf q) - 0 * deriv ψ (ξf q) -
            r * (p - ε) * (1 - (p - ε) - b * w) =
            r * (p * (1 - 2 * δ - p - b * f) - (p - ε) * (1 - (p - ε) - b * w)) := by
          have := hψeq (ξf q)
          linear_combination -this
        rw [e]
        have hbw : p * (1 - 2 * δ - p - b * f) ≤ p * (1 - 2 * δ - p - b * w) := by
          have : b * w ≤ b * f := mul_le_mul_of_nonneg_left hwf hb0
          nlinarith
        have : p * (1 - 2 * δ - p - b * f) - (p - ε) * (1 - (p - ε) - b * w) ≤ 0 := by
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos hr.le this
    · push Not at h1
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, _, _, _, hasC21_const 0 D,
        fun q' _ => hvS0 q', by simp only [hvS, max_eq_left h1.le], ?_⟩
      simp [parabolicOpD, frozenU, lvR₂]
  -- comparison on the left half-line
  intro t ht x hx
  exact lvClassical_le_superPair_leftHalf hd hr ha hb0 hu₀I hv₀I hsol hT
    (r₂ := X) hX.continuousOn (us := uS) (vs := vS) ⟨hsupU, hsubV⟩
    huSc.continuousOn hvSc.continuousOn
    ⟨1, fun q _ => ⟨abs_le.2 ⟨by linarith [huS0 q], huS1 q⟩,
      abs_le.2 ⟨by linarith [hvS0 q], hvS1 q⟩⟩⟩
    (fun q _ => ⟨huS0 q, hvS0 q⟩) h0 hbdry t ht x hx

end GirardinLam.Internal

end
