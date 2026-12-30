/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveSuperPair
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# Comparison with an enlarged wave pair on a moving right half-line

For a classical solution of the Lotka–Volterra competition system
`u_t = u_xx + u(1 − u − av)`, `v_t = dv_xx + rv(1 − v − bu)` with data in `[0, 1]`, and `C²`
profiles `(U, V)` with constants `p, q₀, θ ≥ 0` such that, at speed `c'`, the branch `U + q₀`
of `Ū = min(U + q₀, (1 + θ)U)` satisfies the super-solution inequality of the `u`-equation
(with `v = V − p`) where `q₀ ≤ θU`, the branch `(1 + θ)U` satisfies it where `θU ≤ q₀`, and
`V − p` satisfies the sub-solution inequality of the `v`-equation (with `u = Ū`): the order
`u ≤ Ū(x − c't − Y)`, `v ≥ V(x − c't − Y) − p` propagates on `{t ≥ T, x ≥ X(t)}` from
`t = T` and the boundary `x = X(t)`. The pair `(Ū, V − p)` is a generalized super-pair: at each
point the active branch of the minimum is the touching test function.

## Main statements

* `LiuLiuLam.Internal.PartI.lvClassical_le_superPair_rightHalf`
* `LiuLiuLam.Internal.PartI.lvClassical_le_enlargedPair`
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.ODE GirardinLam.Internal

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Order against a generalized super-pair on a moving right half-line** `{t > t₀, x > r₁(t)}`
(upper `u`, lower `v`), with the order at `t = t₀` and on `x = r₁(t)`. -/
theorem lvClassical_le_superPair_rightHalf (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {r₁ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Ici t₀)) {us vs : ℝ × ℝ → ℝ}
    (hsup : IsGenSuperPair 1 d (fun _ => 0) (fun _ => 0) (lvR₁ a) (lvR₂ r b) us vs
      (openRightHalf t₀ r₁))
    (hcu : ContinuousOn us (closedRightHalf t₀ r₁))
    (hcv : ContinuousOn vs (closedRightHalf t₀ r₁))
    (hbd : ∃ M : ℝ, ∀ p ∈ closedRightHalf t₀ r₁, |us p| ≤ M ∧ |vs p| ≤ M)
    (hnn : ∀ p ∈ openRightHalf t₀ r₁, 0 ≤ us p ∧ 0 ≤ vs p)
    (h0 : ∀ x, r₁ t₀ ≤ x → u t₀ x ≤ us (t₀, x) ∧ vs (t₀, x) ≤ v t₀ x)
    (hbdry : ∀ t, t₀ ≤ t → u t (r₁ t) ≤ us (t, r₁ t) ∧ vs (t, r₁ t) ≤ v t (r₁ t)) :
    ∀ t, t₀ ≤ t → ∀ x, r₁ t ≤ x → u t x ≤ us (t, x) ∧ vs (t, x) ≤ v t x := by
  intro t ht x hx
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hO := isOpen_openRightHalf hr₁
  have hOs : openRightHalf t₀ r₁ ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨ht₀.trans_lt hp.1, trivial⟩
  obtain ⟨hsub, -⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol hO hOs
  obtain ⟨M, hM⟩ := hbd
  have hI : closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ t} ⊆ closedRightHalf t₀ r₁ := inter_subset_left
  have hI0 : closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.trans hp.1.1, trivial⟩
  exact compComparison_rightHalf (t₀ := t₀) (T₁ := t) hr₁ zero_le_one hd.le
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

/-- **Comparison with the enlarged pair** `Ū = min(U + q₀, (1 + θ)U)`, `V̲ = V − p` travelling
at speed `c'` on a moving right half-line `{t ≥ T, x ≥ X(t)}`: the order
`u ≤ Ū(x − c't − Y)`, `V̲(x − c't − Y) ≤ v` at `t = T` and on `x = X(t)` propagates. -/
theorem lvClassical_le_enlargedPair (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {U V : ℝ → ℝ}
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) {c' p q₀ θ : ℝ}
    (hp : 0 ≤ p) (hq₀ : 0 ≤ q₀) (hθ : 0 ≤ θ)
    (hUb : ∀ ξ, 0 < U ξ ∧ U ξ + q₀ ≤ 1) (hVb : ∀ ξ, p < V ξ ∧ V ξ ≤ 1)
    (hA₁ : ∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + c' * deriv U ξ +
      (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0)
    (hA₂ : ∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
      (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0)
    (hB : ∀ ξ, 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
      r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ)))
    {T Y : ℝ} (hT : 0 ≤ T) {X : ℝ → ℝ} (hX : Continuous X)
    (h0 : ∀ x, X T ≤ x →
      u T x ≤ min (U (x - c' * T - Y) + q₀) ((1 + θ) * U (x - c' * T - Y)) ∧
        V (x - c' * T - Y) - p ≤ v T x)
    (hbdry : ∀ t, T ≤ t →
      u t (X t) ≤ min (U (X t - c' * t - Y) + q₀) ((1 + θ) * U (X t - c' * t - Y)) ∧
        V (X t - c' * t - Y) - p ≤ v t (X t)) :
    ∀ t, T ≤ t → ∀ x, X t ≤ x →
      u t x ≤ min (U (x - c' * t - Y) + q₀) ((1 + θ) * U (x - c' * t - Y)) ∧
        V (x - c' * t - Y) - p ≤ v t x := by
  obtain ⟨hU1, hU1'⟩ := hasDerivAt_of_contDiff_two hU2
  obtain ⟨hV1, hV1'⟩ := hasDerivAt_of_contDiff_two hV2
  have hUd : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
  have hVd : Continuous (deriv V) := hV2.continuous_deriv (by norm_num)
  have hUdd : Continuous (deriv (deriv U)) := by
    have : ContDiff ℝ 1 (deriv U) := hU2.deriv'
    exact this.continuous_deriv le_rfl
  have hVdd : Continuous (deriv (deriv V)) := by
    have : ContDiff ℝ 1 (deriv V) := hV2.deriv'
    exact this.continuous_deriv le_rfl
  have hξc : Continuous fun q : ℝ × ℝ => q.2 - c' * q.1 - Y := by fun_prop
  set D := openRightHalf T X with hD
  have hDo : IsOpen D := isOpen_openRightHalf hX.continuousOn
  have hCU := hasC21_travel (O := D) (c := c') (Y := Y) hU1 hU1' hUd hUdd
  have hCV := hasC21_travel (O := D) (c := c') (Y := Y) hV1 hV1' hVd hVdd
  have huSc : Continuous fun q : ℝ × ℝ =>
      min (U (q.2 - c' * q.1 - Y) + q₀) ((1 + θ) * U (q.2 - c' * q.1 - Y)) :=
    ((hU2.continuous.comp hξc).add continuous_const).min
      (continuous_const.mul (hU2.continuous.comp hξc))
  have hvSc : Continuous fun q : ℝ × ℝ => V (q.2 - c' * q.1 - Y) - p :=
    (hV2.continuous.comp hξc).sub continuous_const
  have huS0 : ∀ ξ, 0 ≤ min (U ξ + q₀) ((1 + θ) * U ξ) := fun ξ => by
    have := (hUb ξ).1
    exact le_min (by linarith) (by positivity)
  have huS1 : ∀ ξ, min (U ξ + q₀) ((1 + θ) * U ξ) ≤ 1 := fun ξ =>
    (min_le_left _ _).trans (hUb ξ).2
  -- the `u`-component
  have hsupU : IsGenSuperD 1 (fun _ => 0) (frozenV (lvR₁ a)
      (fun q : ℝ × ℝ => V (q.2 - c' * q.1 - Y) - p))
      (fun q : ℝ × ℝ =>
        min (U (q.2 - c' * q.1 - Y) + q₀) ((1 + θ) * U (q.2 - c' * q.1 - Y))) D := by
    refine ⟨huSc.continuousOn, fun q hq => ?_⟩
    by_cases h1 : q₀ ≤ θ * U (q.2 - c' * q.1 - Y)
    · refine ⟨D, hDo, hq, subset_rfl, fun q => U (q.2 - c' * q.1 - Y) + q₀,
        fun q => deriv U (q.2 - c' * q.1 - Y) * -c', fun q => deriv U (q.2 - c' * q.1 - Y),
        fun q => deriv (deriv U) (q.2 - c' * q.1 - Y), ?_, fun q' _ => min_le_left _ _,
        (min_eq_left (by linarith)).symm, ?_⟩
      · exact ⟨fun q hq => (hCU.hasDerivAt_t q hq).add_const q₀,
          fun q hq => (hCU.hasDerivAt_x q hq).add_const q₀, hCU.hasDerivAt_xx,
          hCU.continuousOn_t, hCU.continuousOn_x, hCU.continuousOn_xx⟩
      · simp only [parabolicOpD, frozenV, lvR₁]
        linarith [hA₁ _ h1]
    · push Not at h1
      refine ⟨D, hDo, hq, subset_rfl, fun q => (1 + θ) * U (q.2 - c' * q.1 - Y),
        fun q => (1 + θ) * (deriv U (q.2 - c' * q.1 - Y) * -c'),
        fun q => (1 + θ) * deriv U (q.2 - c' * q.1 - Y),
        fun q => (1 + θ) * deriv (deriv U) (q.2 - c' * q.1 - Y), ?_,
        fun q' _ => min_le_right _ _, (min_eq_right (by linarith)).symm, ?_⟩
      · exact ⟨fun q hq => (hCU.hasDerivAt_t q hq).const_mul (1 + θ),
          fun q hq => (hCU.hasDerivAt_x q hq).const_mul (1 + θ),
          fun q hq => (hCU.hasDerivAt_xx q hq).const_mul (1 + θ),
          continuousOn_const.mul hCU.continuousOn_t, continuousOn_const.mul hCU.continuousOn_x,
          continuousOn_const.mul hCU.continuousOn_xx⟩
      · simp only [parabolicOpD, frozenV, lvR₁]
        linarith [hA₂ _ h1.le]
  -- the `v`-component
  have hsubV : IsGenSubD d (fun _ => 0) (frozenU (lvR₂ r b)
      (fun q : ℝ × ℝ =>
        min (U (q.2 - c' * q.1 - Y) + q₀) ((1 + θ) * U (q.2 - c' * q.1 - Y))))
      (fun q : ℝ × ℝ => V (q.2 - c' * q.1 - Y) - p) D := by
    refine ⟨hvSc.continuousOn, fun q hq => ?_⟩
    refine ⟨D, hDo, hq, subset_rfl, fun q => V (q.2 - c' * q.1 - Y) - p,
      fun q => deriv V (q.2 - c' * q.1 - Y) * -c', fun q => deriv V (q.2 - c' * q.1 - Y),
      fun q => deriv (deriv V) (q.2 - c' * q.1 - Y), ?_, fun q' _ => le_rfl, rfl, ?_⟩
    · exact ⟨fun q hq => (hCV.hasDerivAt_t q hq).sub_const p,
        fun q hq => (hCV.hasDerivAt_x q hq).sub_const p, hCV.hasDerivAt_xx,
        hCV.continuousOn_t, hCV.continuousOn_x, hCV.continuousOn_xx⟩
    · simp only [parabolicOpD, frozenU, lvR₂]
      linarith [hB (q.2 - c' * q.1 - Y)]
  intro t ht x hx
  exact lvClassical_le_superPair_rightHalf hd hr ha hb hu₀I hv₀I hsol hT
    (r₁ := X) hX.continuousOn ⟨hsupU, hsubV⟩ huSc.continuousOn hvSc.continuousOn
    ⟨1, fun q _ => ⟨abs_le.2 ⟨by linarith [huS0 (q.2 - c' * q.1 - Y)], huS1 _⟩,
      abs_le.2 ⟨by linarith [(hVb (q.2 - c' * q.1 - Y)).1],
        by linarith [(hVb (q.2 - c' * q.1 - Y)).2]⟩⟩⟩
    (fun q _ => ⟨huS0 _, by linarith [(hVb (q.2 - c' * q.1 - Y)).1]⟩) h0 hbdry t ht x hx

end LiuLiuLam.Internal.PartI

end
