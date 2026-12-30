/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBFinal
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveSuperPair

/-!
# Theorem 1.2 of part III: the pair `(u₂, u₁)` with the forcing `u₃`

Tool for the left part of the middle zone of Q. Liu, S. Liu, K.-Y. Lam III
(arXiv:1910.04217v2), Theorem 1.2. The components `(u₂, u₁)` of a solution of (1.1) form an
exact solution of the competitive system
`u_t − u_xx = u(1 − u − a v) − a₂₃ g u`, `v_t − d v_xx = r v(1 − v − b u) − r a₁₃ g v`,
`g = u₃`, written for all real arguments as `lvF₁`, `lvF₂` (`sol_pairs`); hence it lies below
every generalized super-pair on a moving left half-line with the order at `t = T` and on the
boundary (`sol_le_superPair_leftHalf`), as `GirardinLam.Internal.lvClassical_le_superPair_leftHalf`
for two species.
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison LiuLiuLam.III GirardinLam.Internal

/-- The forced `u`-reaction, for all real arguments. -/
@[expose] noncomputable def lvF₁ (a k : ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ → ℝ → ℝ :=
  fun p z w => lvM₁ a p z w - k * g p * z

/-- The forced `v`-reaction, for all real arguments. -/
@[expose] noncomputable def lvF₂ (r b k : ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ → ℝ → ℝ :=
  fun p z w => lvM₂ r b p z w - r * k * g p * w

theorem isCompetitive_lvF {a k r b k' : ℝ} {g : ℝ × ℝ → ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (D : Set (ℝ × ℝ)) : IsCompetitive (lvF₁ a k g) (lvF₂ r b k' g) D := by
  obtain ⟨h1, h2⟩ := isCompetitive_lvM ha hr hb D
  refine ⟨fun p hp z w w' hww => ?_, fun p hp z z' w hzz => ?_⟩
  · simp only [lvF₁]; linarith [h1 p hp z w w' hww]
  · simp only [lvF₂]; linarith [h2 p hp z z' w hzz]

theorem pairCoeffHyp_lvF {a k r b k' G : ℝ} {g : ℝ × ℝ → ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (D : Set (ℝ × ℝ)) (hg : ∀ p ∈ D, |g p| ≤ G) :
    PairCoeffHyp (fun _ => 0) (fun _ => 0) (lvF₁ a k g) (lvF₂ r b k' g) D := by
  obtain ⟨-, -, hl1, hl2⟩ := pairCoeffHyp_lvM ha hr hb D
  refine ⟨fun _ => ⟨0, fun _ _ _ => by simp⟩, fun _ => ⟨0, fun _ _ _ => by simp⟩,
    fun M hM => ?_, fun M hM => ?_⟩
  · obtain ⟨L, hL⟩ := hl1 M hM
    refine ⟨|L| + |k| * |G|, fun p hp z z' w w' hz hz' hw hw' => ?_⟩
    simp only [lvF₁]
    have h1 := hL p hp z z' w w' hz hz' hw hw'
    have h2 : |k * g p * z - k * g p * z'| ≤ |k| * |G| * (|z - z'| + |w - w'|) := by
      rw [← mul_sub, abs_mul, abs_mul]
      have := (hg p hp).trans (le_abs_self G)
      have h3 : |z - z'| ≤ |z - z'| + |w - w'| := by linarith [abs_nonneg (w - w')]
      exact mul_le_mul (mul_le_mul_of_nonneg_left this (abs_nonneg k)) h3 (abs_nonneg _)
        (by positivity)
    have h4 : L * (|z - z'| + |w - w'|) ≤ |L| * (|z - z'| + |w - w'|) :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
    calc |lvM₁ a p z w - k * g p * z - (lvM₁ a p z' w' - k * g p * z')|
        ≤ |lvM₁ a p z w - lvM₁ a p z' w'| + |k * g p * z - k * g p * z'| := by
          rw [show lvM₁ a p z w - k * g p * z - (lvM₁ a p z' w' - k * g p * z') =
            (lvM₁ a p z w - lvM₁ a p z' w') - (k * g p * z - k * g p * z') by ring]
          exact abs_sub _ _
      _ ≤ (|L| + |k| * |G|) * (|z - z'| + |w - w'|) := by nlinarith
  · obtain ⟨L, hL⟩ := hl2 M hM
    refine ⟨|L| + |r * k'| * |G|, fun p hp z z' w w' hz hz' hw hw' => ?_⟩
    simp only [lvF₂]
    have h1 := hL p hp z z' w w' hz hz' hw hw'
    have h2 : |r * k' * g p * w - r * k' * g p * w'| ≤ |r * k'| * |G| * (|z - z'| + |w - w'|) :=
      by
      rw [← mul_sub, abs_mul, abs_mul]
      have := (hg p hp).trans (le_abs_self G)
      have h3 : |w - w'| ≤ |z - z'| + |w - w'| := by linarith [abs_nonneg (z - z')]
      exact mul_le_mul (mul_le_mul_of_nonneg_left this (abs_nonneg _)) h3 (abs_nonneg _)
        (by positivity)
    have h4 : L * (|z - z'| + |w - w'|) ≤ |L| * (|z - z'| + |w - w'|) :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
    calc |lvM₂ r b p z w - r * k' * g p * w - (lvM₂ r b p z' w' - r * k' * g p * w')|
        ≤ |lvM₂ r b p z w - lvM₂ r b p z' w'| + |r * k' * g p * w - r * k' * g p * w'| := by
          rw [show lvM₂ r b p z w - r * k' * g p * w - (lvM₂ r b p z' w' - r * k' * g p * w') =
            (lvM₂ r b p z w - lvM₂ r b p z' w') - (r * k' * g p * w - r * k' * g p * w') by ring]
          exact abs_sub _ _
      _ ≤ (|L| + |r * k'| * |G|) * (|z - z'| + |w - w'|) := by nlinarith

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **The pair `(u₂, u₁)` solves the forced system.** -/
theorem sol_pairs (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hOs : O ⊆ Ioi 0 ×ˢ univ) :
    IsGenSubPair 1 d₁ (fun _ => 0) (fun _ => 0) (lvF₁ a₂₁ a₂₃ (Function.uncurry (u 2)))
      (lvF₂ r₁ a₁₂ a₁₃ (Function.uncurry (u 2))) (Function.uncurry (u 1))
      (Function.uncurry (u 0)) O := by
  have hUs := isGenSubD_superD_of_eq (D := 1)
    (f := frozenV (lvF₁ a₂₁ a₂₃ (Function.uncurry (u 2))) (Function.uncurry (u 0))) hO
    ((lvn_hasC21 hsol 1).mono hOs) fun p hp => by
      have hp' := hOs hp
      have e := sol_eq₁ hsol p hp'
      have h0 := hmem 0 p.1 (le_of_lt hp'.1) p.2
      have h1 := hmem 1 p.1 (le_of_lt hp'.1) p.2
      change _ = lvF₁ a₂₁ a₂₃ (Function.uncurry (u 2)) p (u 1 p.1 p.2) (u 0 p.1 p.2)
      simp only [lvF₁]
      rw [lvM₁_eq h1.1 h0.1]
      simp only [lvR₁, Function.uncurry]
      linarith
  have hVs := isGenSubD_superD_of_eq (D := d₁)
    (f := frozenU (lvF₂ r₁ a₁₂ a₁₃ (Function.uncurry (u 2))) (Function.uncurry (u 1))) hO
    ((lvn_hasC21 hsol 0).mono hOs) fun p hp => by
      have hp' := hOs hp
      have e := sol_eq₀ hsol p hp'
      have h0 := hmem 0 p.1 (le_of_lt hp'.1) p.2
      have h1 := hmem 1 p.1 (le_of_lt hp'.1) p.2
      change _ = lvF₂ r₁ a₁₂ a₁₃ (Function.uncurry (u 2)) p (u 1 p.1 p.2) (u 0 p.1 p.2)
      simp only [lvF₂]
      rw [lvM₂_eq h1.1 h0.1]
      simp only [lvR₂, Function.uncurry]
      linarith
  exact ⟨hUs.1, hVs.2⟩

/-- **Order against a generalized super-pair on a moving left half-line**, forced system. -/
theorem sol_le_superPair_leftHalf (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (hd₁ : 0 < d₁)
    (hr₁ : 0 < r₁) (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {r₂ : ℝ → ℝ} (hr₂ : ContinuousOn r₂ (Ici t₀)) {us vs : ℝ × ℝ → ℝ}
    (hsup : IsGenSuperPair 1 d₁ (fun _ => 0) (fun _ => 0)
      (lvF₁ a₂₁ a₂₃ (Function.uncurry (u 2))) (lvF₂ r₁ a₁₂ a₁₃ (Function.uncurry (u 2))) us vs
      (openLeftHalf t₀ r₂))
    (hcu : ContinuousOn us (closedLeftHalf t₀ r₂)) (hcv : ContinuousOn vs (closedLeftHalf t₀ r₂))
    (hbd : ∃ M : ℝ, ∀ p ∈ closedLeftHalf t₀ r₂, |us p| ≤ M ∧ |vs p| ≤ M)
    (h0 : ∀ x, x ≤ r₂ t₀ → u 1 t₀ x ≤ us (t₀, x) ∧ vs (t₀, x) ≤ u 0 t₀ x)
    (hbdry : ∀ t, t₀ ≤ t → u 1 t (r₂ t) ≤ us (t, r₂ t) ∧ vs (t, r₂ t) ≤ u 0 t (r₂ t)) :
    ∀ t, t₀ ≤ t → ∀ x, x ≤ r₂ t → u 1 t x ≤ us (t, x) ∧ vs (t, x) ≤ u 0 t x := by
  intro t ht x hx
  have hO := isOpen_openLeftHalf hr₂
  have hOs : openLeftHalf t₀ r₂ ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨ht₀.trans_lt hp.1, trivial⟩
  have hsub := sol_pairs hmem hsol hO hOs
  obtain ⟨M, hM⟩ := hbd
  have hI : closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ t} ⊆ closedLeftHalf t₀ r₂ := inter_subset_left
  have hI0 : closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.trans hp.1.1, trivial⟩
  exact compComparison_leftHalf (t₀ := t₀) (T₁ := t) hr₂ zero_le_one hd₁.le
    (pairCoeffHyp_lvF (k := a₂₃) (k' := a₁₃) (G := 1) (g := Function.uncurry (u 2)) ha₂₁
      hr₁.le ha₁₂ _ fun p hp => by
      have h := hmem 2 p.1 (ht₀.trans (le_of_lt hp.1)) p.2
      change |u 2 p.1 p.2| ≤ 1
      exact abs_le.2 ⟨by linarith [h.1], h.2⟩)
    (isCompetitive_lvF ha₂₁ hr₁.le ha₁₂ _)
    ((hsol 1).1.mono hI0) ((hsol 0).1.mono hI0) (hcu.mono hI) (hcv.mono hI)
    ⟨max M 1, fun p hp => ⟨
      by
        have h1 := hmem 1 p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.1], h1.2⟩).trans (le_max_right _ _),
      by
        have h1 := hmem 0 p.1 (ht₀.trans hp.1.1) p.2
        exact (abs_le.2 ⟨by linarith [h1.1], h1.2⟩).trans (le_max_right _ _),
      (hM p (hI hp)).1.trans (le_max_left _ _), (hM p (hI hp)).2.trans (le_max_left _ _)⟩⟩
    hsub hsup h0 (fun s hs => hbdry s hs.1) (t, x) ⟨ht, hx⟩ le_rfl


/-- **A wave of the `F_δ` system as a super-pair of the forced system on a moving left
half-line.** As `GirardinLam.Internal.lvClassical_le_deltaWave`, with the forcing `u₃`: the
cut `ε` satisfies `ε ≤ δψ` where `φ < 1`, and `a₁₃u₃ ≤ δ` where `ψ ≥ ε`. -/
theorem sol_le_deltaWave (ha₁₂ : 1 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₁₃ : 0 ≤ a₁₃) (ha₂₃ : 0 ≤ a₂₃)
    (hd₁ : 0 < d₁) (hr₁ : 0 < r₁) (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) {δ c Y ε T : ℝ} (hT : 0 ≤ T)
    {X : ℝ → ℝ} (hX : Continuous X) {φ ψ : ℝ → ℝ}
    (hφ2 : ContDiff ℝ 2 φ) (hψ2 : ContDiff ℝ 2 ψ)
    (hφeq : ∀ ξ, deriv (deriv φ) ξ + c * deriv φ ξ + φ ξ * (1 + δ - φ ξ - a₂₁ * ψ ξ) = 0)
    (hψeq : ∀ ξ, d₁ * deriv (deriv ψ) ξ + c * deriv ψ ξ +
      r₁ * ψ ξ * (1 - 2 * δ - ψ ξ - a₁₂ * φ ξ) = 0)
    (hφ0 : ∀ ξ, 0 ≤ φ ξ) (hψ0 : ∀ ξ, 0 ≤ ψ ξ) (hψ1 : ∀ ξ, ψ ξ ≤ 1)
    (hε : 0 ≤ ε) (haε : a₂₁ * ε ≤ δ) (hεψ : ∀ ξ, φ ξ < 1 → ε ≤ δ * ψ ξ)
    (hg : ∀ t, T < t → ∀ x, x < X t → ε ≤ ψ (x - c * t - Y) → a₁₃ * u 2 t x ≤ δ)
    (h0 : ∀ x, x ≤ X T → u 1 T x ≤ min 1 (φ (x - c * T - Y)) ∧
      max 0 (ψ (x - c * T - Y) - ε) ≤ u 0 T x)
    (hbdry : ∀ t, T ≤ t → u 1 t (X t) ≤ min 1 (φ (X t - c * t - Y)) ∧
      max 0 (ψ (X t - c * t - Y) - ε) ≤ u 0 t (X t)) :
    ∀ t, T ≤ t → ∀ x, x ≤ X t → u 1 t x ≤ min 1 (φ (x - c * t - Y)) ∧
      max 0 (ψ (x - c * t - Y) - ε) ≤ u 0 t x := by
  have hb0 : 0 ≤ a₁₂ := by linarith
  obtain ⟨hφ1, hφ1'⟩ := ReactionDiffusionLib.ODE.hasDerivAt_of_contDiff_two hφ2
  obtain ⟨hψ1', hψ1''⟩ := ReactionDiffusionLib.ODE.hasDerivAt_of_contDiff_two hψ2
  have hφd : Continuous (deriv φ) := hφ2.continuous_deriv (by norm_num)
  have hψd : Continuous (deriv ψ) := hψ2.continuous_deriv (by norm_num)
  have hφdd : Continuous (deriv (deriv φ)) := by
    have : ContDiff ℝ 1 (deriv φ) := hφ2.deriv'
    exact this.continuous_deriv le_rfl
  have hψdd : Continuous (deriv (deriv ψ)) := by
    have : ContDiff ℝ 1 (deriv ψ) := hψ2.deriv'
    exact this.continuous_deriv le_rfl
  set g : ℝ × ℝ → ℝ := Function.uncurry (u 2) with hgdef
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
  have hg0 : ∀ q ∈ D, 0 ≤ g q := fun q hq => (hmem 2 q.1 (hT.trans (le_of_lt hq.1)) q.2).1
  -- the `u`-component
  have hsupU : IsGenSuperD 1 (fun _ => 0) (frozenV (lvF₁ a₂₁ a₂₃ g) vS) uS D := by
    refine ⟨huSc.continuousOn, fun q hq => ?_⟩
    have hgq := hg0 q hq
    by_cases h1 : φ (ξf q) ≤ 1
    · refine ⟨D, hDo, hq, subset_rfl, fun q => φ (ξf q), _, _, _,
        hasC21_travel (c := c) (Y := Y) hφ1 hφ1' hφd hφdd,
        fun q' _ => min_le_right _ _, by simp only [huS, min_eq_right h1], ?_⟩
      simp only [parabolicOpD, frozenV, lvF₁]
      rw [lvM₁_eq (hφ0 _) (hvS0 q)]
      simp only [lvR₁]
      have hv : a₂₁ * (ψ (ξf q) - vS q) ≤ δ := by
        have : ψ (ξf q) - vS q ≤ ε := by
          simp only [hvS]; linarith [le_max_right 0 (ψ (ξf q) - ε)]
        nlinarith
      have e : deriv φ (ξf q) * -c - 1 * deriv (deriv φ) (ξf q) - 0 * deriv φ (ξf q) -
          (φ (ξf q) * (1 - φ (ξf q) - a₂₁ * vS q) - a₂₃ * g q * φ (ξf q)) =
          φ (ξf q) * (δ - a₂₁ * (ψ (ξf q) - vS q)) + a₂₃ * g q * φ (ξf q) := by
        have := hφeq (ξf q)
        linear_combination -this
      rw [e]
      have := mul_nonneg (mul_nonneg ha₂₃ hgq) (hφ0 (ξf q))
      have := mul_nonneg (hφ0 (ξf q)) (show 0 ≤ δ - a₂₁ * (ψ (ξf q) - vS q) by linarith)
      linarith
    · push Not at h1
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 1, _, _, _, hasC21_const 1 D,
        fun q' _ => huS1 q', by simp only [huS, min_eq_left h1.le], ?_⟩
      simp only [parabolicOpD, frozenV, lvF₁]
      rw [lvM₁_eq zero_le_one (hvS0 q)]
      simp only [lvR₁]
      have := mul_nonneg ha₂₁ (hvS0 q)
      have := mul_nonneg ha₂₃ hgq
      nlinarith
  -- the `v`-component
  have hsubV : IsGenSubD d₁ (fun _ => 0) (frozenU (lvF₂ r₁ a₁₂ a₁₃ g) uS) vS D := by
    refine ⟨hvSc.continuousOn, fun q hq => ?_⟩
    by_cases h1 : 0 ≤ ψ (ξf q) - ε
    · refine ⟨D, hDo, hq, subset_rfl, fun q => ψ (ξf q) - ε, fun q => deriv ψ (ξf q) * -c,
        fun q => deriv ψ (ξf q), fun q => deriv (deriv ψ) (ξf q), ?_,
        fun q' _ => le_max_right _ _, by simp only [hvS, max_eq_right h1], ?_⟩
      · have h := hasC21_travel (O := D) (c := c) (Y := Y) hψ1' hψ1'' hψd hψdd
        exact ⟨fun q hq => (h.hasDerivAt_t q hq).sub_const ε,
          fun q hq => (h.hasDerivAt_x q hq).sub_const ε, h.hasDerivAt_xx, h.continuousOn_t,
          h.continuousOn_x, h.continuousOn_xx⟩
      · simp only [parabolicOpD, frozenU, lvF₂]
        rw [lvM₂_eq (huS0 q) h1]
        simp only [lvR₂]
        set p := ψ (ξf q) with hp
        set f := φ (ξf q) with hf
        set w := uS q with hw
        have hwf : w ≤ f := min_le_right _ _
        have hw0 : 0 ≤ w := huS0 q
        have hp0 : 0 ≤ p := hψ0 _
        have hkg : a₁₃ * g q ≤ δ := hg q.1 hq.1 q.2 hq.2 (by linarith)
        have hkg0 : 0 ≤ a₁₃ * g q := mul_nonneg ha₁₃ (hg0 q hq)
        have key : ε * (1 - p - a₁₂ * w) + (p - ε) * (a₁₃ * g q) ≤ 2 * δ * p + ε * (p - ε) := by
          have h3 : (p - ε) * (a₁₃ * g q) ≤ (p - ε) * δ := mul_le_mul_of_nonneg_left hkg h1
          by_cases hf1 : f < 1
          · have h2 := hεψ _ hf1
            have : ε * (1 - p - a₁₂ * w) ≤ ε := by
              have : 1 - p - a₁₂ * w ≤ 1 := by nlinarith
              nlinarith
            nlinarith
          · push Not at hf1
            have hw1 : w = 1 := by simp only [hw, huS]; exact min_eq_left hf1
            rw [hw1]
            have : 1 - p - a₁₂ * 1 ≤ 0 := by linarith
            have : ε * (1 - p - a₁₂ * 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε this
            have hδ : 0 ≤ δ := le_trans hkg0 hkg
            nlinarith
        have e : deriv ψ (ξf q) * -c - d₁ * deriv (deriv ψ) (ξf q) - 0 * deriv ψ (ξf q) -
            (r₁ * (p - ε) * (1 - (p - ε) - a₁₂ * w) - r₁ * a₁₃ * g q * (p - ε)) =
            r₁ * (p * (1 - 2 * δ - p - a₁₂ * f) - (p - ε) * (1 - (p - ε) - a₁₂ * w) +
              (p - ε) * (a₁₃ * g q)) := by
          have := hψeq (ξf q)
          linear_combination -this
        rw [e]
        have hbw : p * (1 - 2 * δ - p - a₁₂ * f) ≤ p * (1 - 2 * δ - p - a₁₂ * w) := by
          have : a₁₂ * w ≤ a₁₂ * f := mul_le_mul_of_nonneg_left hwf hb0
          nlinarith
        have : p * (1 - 2 * δ - p - a₁₂ * f) - (p - ε) * (1 - (p - ε) - a₁₂ * w) +
            (p - ε) * (a₁₃ * g q) ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos hr₁.le this
    · push Not at h1
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, _, _, _, hasC21_const 0 D,
        fun q' _ => hvS0 q', by simp only [hvS, max_eq_left h1.le], ?_⟩
      simp [parabolicOpD, frozenU, lvF₂, lvM₂]
  intro t ht x hx
  exact sol_le_superPair_leftHalf hb0 ha₂₁ hd₁ hr₁ hmem hsol hT (r₂ := X) hX.continuousOn
    (us := uS) (vs := vS) ⟨hsupU, hsubV⟩ huSc.continuousOn hvSc.continuousOn
    ⟨1, fun q _ => ⟨abs_le.2 ⟨by linarith [huS0 q], huS1 q⟩,
      abs_le.2 ⟨by linarith [hvS0 q], hvS1 q⟩⟩⟩ h0 hbdry t ht x hx

end LiuLiuLam.Internal.ThmB

end
