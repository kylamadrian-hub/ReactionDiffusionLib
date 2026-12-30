/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveSuperPair
import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinCompSysDomains
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.MovingDomainTopology

/-!
# Comparison with an enlarged wave pair on a moving strip

For a classical solution of the Lotka–Volterra competition system
`u_t = u_xx + u(1 − u − av)`, `v_t = dv_xx + rv(1 − v − bu)` with data in `[0, 1]`, and `C²`
profiles `(U, V)` with constants `p, q₀, θ ≥ 0` such that, at speed `c'`, the branch `U + q₀`
of `Ū = min(U + q₀, (1 + θ)U)` satisfies the super-solution inequality of the `u`-equation
(with `v = V − p`) where `q₀ ≤ θU`, the branch `(1 + θ)U` satisfies it where `θU ≤ q₀`, and
`V − p` satisfies the sub-solution inequality of the `v`-equation (with `u = Ū`): the order
`u ≤ Ū(x − c't − Y)`, `v ≥ V(x − c't − Y) − p` propagates on the moving strip
`{t ≥ T, X₁(t) ≤ x ≤ X₂(t)}` from `t = T` and the two lateral curves.

## Main statements

* `LiuLiuLam.Internal.PartI.lvClassical_le_enlargedPair_strip`
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.ODE GirardinLam.Internal

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Comparison with the enlarged pair on a moving strip** `{t ≥ T, X₁(t) ≤ x ≤ X₂(t)}`:
`Ū = min(U + q₀, (1 + θ)U)`, `V̲ = V − p` travelling at speed `c'`; the order
`u ≤ Ū(x − c't − Y)`, `V̲(x − c't − Y) ≤ v` at `t = T` and on `x = X₁(t)`, `x = X₂(t)`
propagates. -/
theorem lvClassical_le_enlargedPair_strip (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {U V : ℝ → ℝ}
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) {c' p q₀ θ : ℝ}
    (hq₀ : 0 ≤ q₀) (hθ : 0 ≤ θ)
    (hUb : ∀ ξ, 0 < U ξ ∧ U ξ + q₀ ≤ 1) (hVb : ∀ ξ, p < V ξ ∧ V ξ ≤ 1)
    (hA₁ : ∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + c' * deriv U ξ +
      (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0)
    (hA₂ : ∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
      (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0)
    (hB : ∀ ξ, 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
      r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ)))
    {T Y : ℝ} (hT : 0 ≤ T) {X₁ X₂ : ℝ → ℝ} (hX₁ : Continuous X₁) (hX₂ : Continuous X₂)
    (h0 : ∀ x, X₁ T ≤ x → x ≤ X₂ T →
      u T x ≤ min (U (x - c' * T - Y) + q₀) ((1 + θ) * U (x - c' * T - Y)) ∧
        V (x - c' * T - Y) - p ≤ v T x)
    (hleft : ∀ t, T ≤ t →
      u t (X₁ t) ≤ min (U (X₁ t - c' * t - Y) + q₀) ((1 + θ) * U (X₁ t - c' * t - Y)) ∧
        V (X₁ t - c' * t - Y) - p ≤ v t (X₁ t))
    (hright : ∀ t, T ≤ t →
      u t (X₂ t) ≤ min (U (X₂ t - c' * t - Y) + q₀) ((1 + θ) * U (X₂ t - c' * t - Y)) ∧
        V (X₂ t - c' * t - Y) - p ≤ v t (X₂ t)) :
    ∀ t, T ≤ t → ∀ x, X₁ t ≤ x → x ≤ X₂ t →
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
  set D := openStrip T X₁ X₂ with hD
  have hDo : IsOpen D := isOpen_openStrip hX₁.continuousOn hX₂.continuousOn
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
  intro t ht x hx1 hx2
  have hOs : D ⊆ Ioi 0 ×ˢ univ := fun q hq => ⟨hT.trans_lt hq.1, trivial⟩
  obtain ⟨hsub, -⟩ := lvClassical_pairs hd hr ha hb hu₀I hv₀I hsol hDo hOs
  have hI0 : closedStrip T X₁ X₂ ∩ {q | q.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun q hq => ⟨hT.trans hq.1.1, trivial⟩
  exact compComparison_strip (t₀ := T) (T₁ := t) hX₁.continuousOn hX₂.continuousOn
    zero_le_one hd.le (pairCoeffHyp_lvM ha hr.le hb _) (isCompetitive_lvM ha hr.le hb _)
    (hsol.1.mono hI0) (hsol.2.1.mono hI0) huSc.continuousOn hvSc.continuousOn hsub
    (isGenSuperPair_lvM ⟨hsupU, hsubV⟩
      (fun q _ => ⟨huS0 _, by linarith [(hVb (q.2 - c' * q.1 - Y)).1]⟩))
    (fun y hy1 hy2 => h0 y hy1 hy2) (fun s hs => hleft s hs.1) (fun s hs => hright s hs.1)
    (t, x) ⟨ht, hx1, hx2⟩ le_rfl

end LiuLiuLam.Internal.PartI

end
