/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmAA2Compare
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.AuxStar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lemma A.2 of part III: the comparison argument

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma A.2. Given standard profiles
`(U, V)` with the inequalities of the enlarged pair at speed `c'` (`U` antitone, `0 < U`,
`p < V ≤ 1`, `U → k₁`, `V → k₂` at `−∞`, `U → 0` at `+∞`, `U ≥ κ_w e^{−λξ}` far ahead), with
`(u*, v*) = ((1 − a₂₁)k₂, k₁)`, the rescaled pair of `sol_ge_aa2Pair_strip` travelling at the
physical speed `c₀` (`c₀α = c'r₃`, `d₃α² = r₃`) is placed on the strip `c_L t ≤ x ≤ ĉt`:
far to the left of the profiles it lies beyond `(u*, v*)` by a margin `ε`, and at `x = ĉt` the
tail `κ_w e^{−λξ}` dominates `e^{−μt}` when `αλ(ĉ − c₀) ≤ μ`. Hence `u₃ ≤ (1 + θ)U(ξ) → 0`
uniformly on `[ct, ĉt]`, `c > c₀` (`aa2_core`).

## Main statements

* `LiuLiuLam.Internal.ThmAA2.aa2_core`
-/

public section

namespace LiuLiuLam.Internal.ThmAA2

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.III

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **The comparison argument of Lemma A.2** (see the module docstring). -/
theorem aa2_core (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 ≤ a₂₁) (ha₂₁₁ : a₂₁ < 1)
    (ha₂₃ : 0 ≤ a₂₃) (ha₃₁ : 0 ≤ a₃₁) (ha₃₂ : 0 ≤ a₃₂)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) {d r a b : ℝ}
    (hdd : d * d₃ = 1) (hrr : r * r₃ = 1 - a₂₁) (haa : a = a₃₂ * (1 - a₂₁))
    (hbb : b * (1 - a₂₁) = a₂₃) {U V : ℝ → ℝ}
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) {c' p q₀ θ : ℝ}
    (hp : 0 < p) (hq₀ : 0 < q₀) (hθ : 0 < θ) (hUb : ∀ ξ, 0 < U ξ)
    (hVb : ∀ ξ, p < V ξ ∧ V ξ ≤ 1)
    (hA₁ : ∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + c' * deriv U ξ +
      (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0)
    (hA₂ : ∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
      (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0)
    (hB : ∀ ξ, 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
      r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ)))
    (hUa : Antitone U) {k₁ k₂ : ℝ} (hk₁0 : 0 < k₁) (hUbot : Tendsto U atBot (𝓝 k₁))
    (hVbot : Tendsto V atBot (𝓝 k₂)) (hUtop : Tendsto U atTop (𝓝 0))
    (haux : auxStar a₂₁ a₂₃ a₃₂ = ((1 - a₂₁) * k₂, k₁))
    {lam κw ξs : ℝ} (hlam : 0 < lam) (hκw : 0 < κw)
    (htail : ∀ ξ, ξs ≤ ξ → κw * exp (-(lam * ξ)) ≤ U ξ)
    {α c₀ : ℝ} (hα : 0 < α) (hαd : d₃ * α ^ 2 = r₃) (hC : c₀ * α = c' * r₃)
    {c cL ĉ μ : ℝ} (hc₀c : c₀ < c) (hcL : cL < c₀) (hcLĉ : cL ≤ ĉ) (hμ0 : 0 < μ)
    (hlamμ : α * lam * (ĉ - c₀) ≤ μ) :
    ∃ ε > 0, ∃ T₀ ≥ 0, ∀ T ≥ T₀,
      (∀ x, cL * T ≤ x → x ≤ ĉ * T →
        u 2 T x ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧ (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 T x) →
      (∀ t ≥ T, u 2 t (cL * t) ≤ (auxStar a₂₁ a₂₃ a₃₂).2 + ε ∧
        (auxStar a₂₁ a₂₃ a₃₂).1 - ε ≤ u 1 t (cL * t)) →
      (∀ t ≥ T, u 2 t (ĉ * t) ≤ exp (-(μ * t)) ∧ 1 - a₂₁ - ε ≤ u 1 t (ĉ * t)) →
      ∀ ε' > 0, ∃ T' : ℝ, ∀ t ≥ T', ∀ x, c * t ≤ x → x ≤ ĉ * t → u 2 t x ≤ ε' := by
  rw [haux]
  have hκ : 0 < 1 - a₂₁ := by linarith
  -- the margin
  obtain ⟨ε₀, hε₀, hε₀1, hε₀2, hε₀3⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ q₀ ∧ ε₀ ≤ θ * k₁ ∧
      ε₀ ≤ (1 - a₂₁) * p :=
    ⟨min (min q₀ (θ * k₁)) ((1 - a₂₁) * p),
      lt_min (lt_min hq₀ (mul_pos hθ hk₁0)) (mul_pos hκ hp),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨δ₁, hδ₁0, hδ₁e, hδ₁le⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ (1 + θ) * δ₁ = ε₀ / 4 ∧ δ₁ ≤ ε₀ / 4 :=
    ⟨ε₀ / (4 * (1 + θ)), by positivity, by field_simp,
      div_le_div_of_nonneg_left hε₀.le (by positivity) (by linarith)⟩
  -- the left cut
  obtain ⟨ξL, hξL⟩ := eventually_atBot.1
    ((hUbot.eventually (lt_mem_nhds (show k₁ - δ₁ < k₁ by linarith))).and
      (hVbot.eventually (gt_mem_nhds (show k₂ < k₂ + p / 2 by linarith))))
  have hregion : ∀ ξ, ξ ≤ ξL →
      (1 - a₂₁) * (V ξ - p) ≤ (1 - a₂₁) * k₂ - ε₀ / 4 ∧
        k₁ + ε₀ / 4 ≤ min (U ξ + q₀) ((1 + θ) * U ξ) := by
    intro ξ hξ
    obtain ⟨h1, h2⟩ := hξL ξ hξ
    refine ⟨?_, le_min (by linarith) ?_⟩
    · have : (1 - a₂₁) * (V ξ - p) ≤ (1 - a₂₁) * (k₂ - p / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hκ.le
      linarith
    · have : (1 + θ) * (k₁ - δ₁) ≤ (1 + θ) * U ξ :=
        mul_le_mul_of_nonneg_left h1.le (by linarith)
      have e : (1 + θ) * (k₁ - δ₁) = k₁ + θ * k₁ - (1 + θ) * δ₁ := by ring
      linarith
  -- the shift
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℝ, -ξL ≤ α * K ∧ 1 ≤ κw * exp (lam * α * K) := by
    refine ⟨max (-ξL / α) (-(Real.log κw) / (lam * α)), ?_, ?_⟩
    · have h := le_max_left (-ξL / α) (-(Real.log κw) / (lam * α))
      rw [div_le_iff₀ hα] at h
      linarith
    · have h := le_max_right (-ξL / α) (-(Real.log κw) / (lam * α))
      rw [div_le_iff₀ (mul_pos hlam hα)] at h
      calc (1 : ℝ) = κw * exp (-(Real.log κw)) := by
            rw [exp_neg, exp_log hκw]; field_simp
        _ ≤ κw * exp (lam * α * max (-ξL / α) (-(Real.log κw) / (lam * α))) := by
            gcongr; linarith
  have hUs := hUb ξs
  refine ⟨ε₀ / 4, by positivity, max 0 (-(Real.log (U ξs)) / μ), le_max_left _ _,
    fun T hT h0 hleft hright => ?_⟩
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hT
  have hTμ : exp (-(μ * T)) ≤ U ξs := by
    have h1 : -(Real.log (U ξs)) / μ ≤ T := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hμ0] at h1
    calc exp (-(μ * T)) ≤ exp (Real.log (U ξs)) := exp_le_exp.2 (by linarith)
      _ = U ξs := exp_log hUs
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (ĉ - c₀) * T + K := ⟨_, rfl⟩
  have hcomp := sol_ge_aa2Pair_strip (u := u) hd₃ hr₃ ha₂₁ ha₂₁₁ ha₂₃ ha₃₁ ha₃₂ hmem hsol
    hdd hrr haa hbb hU2 hV2 hq₀.le hθ.le hUb (fun ξ => (hVb ξ).1) hA₁ hA₂ hB hαd hC
    (T := T) (Y := Y) hT0 (X₁ := fun t => cL * t) (X₂ := fun t => ĉ * t)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) ?_ ?_ ?_
  rotate_left
  · -- initial time
    intro x hx1 hx2
    have hξ : α * (x - c₀ * T - Y) ≤ ξL := by
      have h1 : x - c₀ * T - Y ≤ -K := by
        rw [hY]; linarith
      have := mul_le_mul_of_nonneg_left h1 hα.le
      linarith
    obtain ⟨r1, r2⟩ := hregion _ hξ
    obtain ⟨h1, h2⟩ := h0 x hx1 hx2
    exact ⟨by simp only at h2; linarith, by simp only at h1; linarith⟩
  · -- left boundary
    intro t ht
    have hξ : α * (cL * t - c₀ * t - Y) ≤ ξL := by
      have h1 : cL * t - c₀ * t - Y ≤ -K := by
        have e1 : (cL - c₀) * t ≤ (cL - c₀) * T :=
          mul_le_mul_of_nonpos_left ht (by linarith)
        have e2 : (cL - ĉ) * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hT0
        rw [hY]; linarith
      have := mul_le_mul_of_nonneg_left h1 hα.le
      linarith
    obtain ⟨r1, r2⟩ := hregion _ hξ
    obtain ⟨h1, h2⟩ := hleft t ht
    exact ⟨by simp only at h2; linarith, by simp only at h1; linarith⟩
  · -- right boundary
    intro t ht
    have ht0 : 0 ≤ t := hT0.trans ht
    obtain ⟨h1, h2⟩ := hright t ht
    refine ⟨?_, ?_⟩
    · have := (hVb (α * (ĉ * t - c₀ * t - Y))).2
      have : (1 - a₂₁) * (V (α * (ĉ * t - c₀ * t - Y)) - p) ≤ (1 - a₂₁) * (1 - p) :=
        mul_le_mul_of_nonneg_left (by linarith) hκ.le
      linarith
    · set ξ := α * (ĉ * t - c₀ * t - Y) with hξd
      have hUξ : exp (-(μ * t)) ≤ U ξ := by
        rcases le_or_gt ξ ξs with hs | hs
        · calc exp (-(μ * t)) ≤ exp (-(μ * T)) :=
                exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ht hμ0.le))
            _ ≤ U ξs := hTμ
            _ ≤ U ξ := hUa hs
        · have h3 := htail ξ hs.le
          have e : ξ = α * (ĉ - c₀) * (t - T) - α * K := by rw [hξd, hY]; ring
          have htT : 0 ≤ t - T := by linarith
          have h4 : -(μ * t) ≤ -(μ * (t - T)) := by
            have e : μ * (t - T) = μ * t - μ * T := by ring
            have := mul_nonneg hμ0.le hT0
            linarith
          have h5 : -(μ * (t - T)) ≤ -(lam * (α * (ĉ - c₀) * (t - T))) := by
            have := mul_le_mul_of_nonneg_right hlamμ htT
            have e : lam * (α * (ĉ - c₀) * (t - T)) = α * lam * (ĉ - c₀) * (t - T) := by ring
            linarith
          calc exp (-(μ * t)) ≤ 1 * exp (-(μ * (t - T))) := by
                rw [one_mul]; exact exp_le_exp.2 h4
            _ ≤ κw * exp (lam * α * K) * exp (-(lam * (α * (ĉ - c₀) * (t - T)))) :=
                mul_le_mul hK2 (exp_le_exp.2 h5) (exp_pos _).le (by positivity)
            _ = κw * exp (-(lam * ξ)) := by
                rw [mul_assoc, ← exp_add, e]; ring_nf
            _ ≤ U ξ := h3
      have hmin : U ξ ≤ min (U ξ + q₀) ((1 + θ) * U ξ) := by
        have := hUb ξ
        exact le_min (by linarith) (le_mul_of_one_le_left this.le (by linarith))
      linarith
  -- conclusion
  intro ε' hε'
  obtain ⟨ξ₁, hξ₁⟩ := eventually_atTop.1
    (hUtop.eventually (gt_mem_nhds (show (0 : ℝ) < ε' / (1 + θ) by positivity)))
  refine ⟨max T ((ξ₁ / α + Y) / (c - c₀)), fun t ht x hx1 hx2 => ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := hT0.trans htT
  have ht2 : (ξ₁ / α + Y) / (c - c₀) ≤ t := (le_max_right _ _).trans ht
  rw [div_le_iff₀ (by linarith)] at ht2
  have hcx : cL * t ≤ x := by
    have : cL * t ≤ c * t := mul_le_mul_of_nonneg_right (by linarith) ht0
    linarith
  obtain ⟨-, hup⟩ := hcomp t htT x hcx hx2
  have hξ : ξ₁ ≤ α * (x - c₀ * t - Y) := by
    have h1 : ξ₁ / α ≤ x - c₀ * t - Y := by
      have e : t * (c - c₀) = c * t - c₀ * t := by ring
      linarith
    rwa [div_le_iff₀ hα, mul_comm] at h1
  have h1 := hξ₁ _ hξ
  have h2 : u 2 t x ≤ (1 + θ) * U (α * (x - c₀ * t - Y)) := hup.trans (min_le_right _ _)
  have h3 : (1 + θ) * U (α * (x - c₀ * t - Y)) ≤ ε' := by
    rw [lt_div_iff₀ (by linarith)] at h1; linarith
  linarith

end LiuLiuLam.Internal.ThmAA2

end
