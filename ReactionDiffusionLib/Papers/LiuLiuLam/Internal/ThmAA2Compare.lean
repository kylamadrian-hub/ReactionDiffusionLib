/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Pair
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinCompSysDomains
import ReactionDiffusionLib.Foundations.ComPrinSuperSub.MovingDomainTopology

/-!
# Lemma A.2 of part III: comparison of `(u₂, u₃)` with a rescaled enlarged wave pair

Tool for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma A.2 (used in Lemma 3.12).
The components `(u₂, u₃)` of a solution of (1.1) solve the competitive system
`z_t − z_xx = z(1 − z − a₂₃w) − a₂₁gz`, `w_t − d₃w_xx = r₃w(1 − w − a₃₂z) − r₃a₃₁gw`,
`g = u₁ ∈ [0, 1]` (`sol_superPair₂₃`). Since `0 ≤ g ≤ 1`, a sub-pair of (1.11),
`z_t − z_xx ≤ z(1 − a₂₁ − z − a₂₃w)`, `w_t − d₃w_xx ≥ r₃w(1 − a₃₂z − w)`, is a sub-pair of
the forced system. Writing `κ = 1 − a₂₁`, (1.11) becomes the standard Lotka–Volterra system
with parameters `(d, r, a, b) = (1/d₃, κ/r₃, a₃₂κ, a₂₃/κ)` for `(w, z/κ)` in the variables
`(r₃t, √(r₃/d₃)x)`. For standard profiles `(U, V)` with the inequalities of the enlarged pair
`Ū = min(U + q₀, (1 + θ)U)`, `V − p` at speed `c'`, the pair
`z̲ = κ(V(ξ) − p)`, `w̄ = Ū(ξ)`, `ξ = α(x − Ct − Y)`, `d₃α² = r₃`, `Cα = c'r₃`, is a
generalized sub-pair, and the order `z̲ ≤ u₂`, `u₃ ≤ w̄` propagates on a moving strip
(`sol_ge_aa2Pair_strip`).

## Main statements

* `LiuLiuLam.Internal.ThmAA2.sol_superPair₂₃`
* `LiuLiuLam.Internal.ThmAA2.sol_ge_aa2Pair_strip`
-/

public section

namespace LiuLiuLam.Internal.ThmAA2

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.ODE LiuLiuLam.III GirardinLam.Internal
  LiuLiuLam.Internal.ThmB

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **The pair `(u₂, u₃)` is a super-pair of the forced system** (forcing `u₁`). -/
theorem sol_superPair₂₃ (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hOs : O ⊆ Ioi 0 ×ˢ univ) :
    IsGenSuperPair 1 d₃ (fun _ => 0) (fun _ => 0) (lvF₁ a₂₃ a₂₁ (Function.uncurry (u 0)))
      (lvF₂ r₃ a₃₂ a₃₁ (Function.uncurry (u 0))) (Function.uncurry (u 1))
      (Function.uncurry (u 2)) O := by
  have hUs := isGenSubD_superD_of_eq (D := 1)
    (f := frozenV (lvF₁ a₂₃ a₂₁ (Function.uncurry (u 0))) (Function.uncurry (u 2))) hO
    ((lvn_hasC21 hsol 1).mono hOs) fun p hp => by
      have hp' := hOs hp
      have e := sol_eq₁ hsol p hp'
      have h1 := hmem 1 p.1 (le_of_lt hp'.1) p.2
      have h2 := hmem 2 p.1 (le_of_lt hp'.1) p.2
      change _ = lvF₁ a₂₃ a₂₁ (Function.uncurry (u 0)) p (u 1 p.1 p.2) (u 2 p.1 p.2)
      simp only [lvF₁]
      rw [lvM₁_eq h1.1 h2.1]
      simp only [lvR₁, Function.uncurry]
      linarith
  have hVs := isGenSubD_superD_of_eq (D := d₃)
    (f := frozenU (lvF₂ r₃ a₃₂ a₃₁ (Function.uncurry (u 0))) (Function.uncurry (u 1))) hO
    ((lvn_hasC21 hsol 2).mono hOs) fun p hp => by
      have hp' := hOs hp
      have e := sol_eq₂ hsol p hp'
      have h1 := hmem 1 p.1 (le_of_lt hp'.1) p.2
      have h2 := hmem 2 p.1 (le_of_lt hp'.1) p.2
      change _ = lvF₂ r₃ a₃₂ a₃₁ (Function.uncurry (u 0)) p (u 1 p.1 p.2) (u 2 p.1 p.2)
      simp only [lvF₂]
      rw [lvM₂_eq h1.1 h2.1]
      simp only [lvR₂, Function.uncurry]
      linarith
  exact ⟨hUs.2, hVs.1⟩

/-- Derivative of `y ↦ F(αy)`. -/
theorem hasDerivAt_comp_mul {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (α y : ℝ) :
    HasDerivAt (fun z => F (α * z)) (α * F' (α * y)) y := by
  have h := (hF (α * y)).comp y ((hasDerivAt_id y).const_mul α)
  have e : F' (α * y) * (α * 1) = α * F' (α * y) := by ring
  rw [e] at h
  exact h

theorem lvF₁_ge {a k : ℝ} {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {z w : ℝ} (hk : 0 ≤ k) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hg : g q ≤ 1) : z * (1 - k - z - a * w) ≤ lvF₁ a k g q z w := by
  simp only [lvF₁, lvM₁, max_eq_left hz, max_eq_left hw]
  have : k * g q * z ≤ k * z := by
    have := mul_le_mul_of_nonneg_left hg hk
    nlinarith
  nlinarith

theorem lvF₂_le {r b k : ℝ} {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {z w : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hg : 0 ≤ g q) : lvF₂ r b k g q z w ≤ r * w * (1 - w - b * z) := by
  simp only [lvF₂, lvM₂, max_eq_left hz, max_eq_left hw]
  have : 0 ≤ r * k * g q * w := by positivity
  nlinarith

/-- **Comparison of `(u₂, u₃)` with a rescaled enlarged pair on a moving strip**
`{t ≥ T, X₁(t) ≤ x ≤ X₂(t)}`. The standard parameters are `d = 1/d₃`, `r = (1 − a₂₁)/r₃`,
`a = a₃₂(1 − a₂₁)`, `b = a₂₃/(1 − a₂₁)`; the pair is
`z̲ = (1 − a₂₁)(V(ξ) − p)`, `w̄ = min(U(ξ) + q₀, (1 + θ)U(ξ))`, `ξ = α(x − Ct − Y)`, with
`d₃α² = r₃` and `Cα = c'r₃`. The order `z̲ ≤ u₂`, `u₃ ≤ w̄` at `t = T` and on the two lateral
curves propagates. -/
theorem sol_ge_aa2Pair_strip (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 ≤ a₂₁) (ha₂₁₁ : a₂₁ < 1)
    (ha₂₃ : 0 ≤ a₂₃) (ha₃₁ : 0 ≤ a₃₁) (ha₃₂ : 0 ≤ a₃₂)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) {d r a b : ℝ}
    (hdd : d * d₃ = 1) (hrr : r * r₃ = 1 - a₂₁) (haa : a = a₃₂ * (1 - a₂₁))
    (hbb : b * (1 - a₂₁) = a₂₃) {U V : ℝ → ℝ}
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) {c' p q₀ θ : ℝ}
    (hq₀ : 0 ≤ q₀) (hθ : 0 ≤ θ) (hUb : ∀ ξ, 0 < U ξ) (hVb : ∀ ξ, p < V ξ)
    (hA₁ : ∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + c' * deriv U ξ +
      (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0)
    (hA₂ : ∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
      (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0)
    (hB : ∀ ξ, 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
      r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ)))
    {α C : ℝ} (hαd : d₃ * α ^ 2 = r₃) (hC : C * α = c' * r₃)
    {T Y : ℝ} (hT : 0 ≤ T) {X₁ X₂ : ℝ → ℝ} (hX₁ : Continuous X₁) (hX₂ : Continuous X₂)
    (h0 : ∀ x, X₁ T ≤ x → x ≤ X₂ T →
      (1 - a₂₁) * (V (α * (x - C * T - Y)) - p) ≤ u 1 T x ∧
        u 2 T x ≤ min (U (α * (x - C * T - Y)) + q₀) ((1 + θ) * U (α * (x - C * T - Y))))
    (hleft : ∀ t, T ≤ t →
      (1 - a₂₁) * (V (α * (X₁ t - C * t - Y)) - p) ≤ u 1 t (X₁ t) ∧
        u 2 t (X₁ t) ≤ min (U (α * (X₁ t - C * t - Y)) + q₀)
          ((1 + θ) * U (α * (X₁ t - C * t - Y))))
    (hright : ∀ t, T ≤ t →
      (1 - a₂₁) * (V (α * (X₂ t - C * t - Y)) - p) ≤ u 1 t (X₂ t) ∧
        u 2 t (X₂ t) ≤ min (U (α * (X₂ t - C * t - Y)) + q₀)
          ((1 + θ) * U (α * (X₂ t - C * t - Y)))) :
    ∀ t, T ≤ t → ∀ x, X₁ t ≤ x → x ≤ X₂ t →
      (1 - a₂₁) * (V (α * (x - C * t - Y)) - p) ≤ u 1 t x ∧
        u 2 t x ≤ min (U (α * (x - C * t - Y)) + q₀) ((1 + θ) * U (α * (x - C * t - Y))) := by
  set κ := 1 - a₂₁ with hκd
  have hκ : 0 < κ := by rw [hκd]; linarith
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
  have hα2 : α ^ 2 = r₃ * d := by linear_combination (-α ^ 2) * hdd + d * hαd
  have hξc : Continuous fun q : ℝ × ℝ => α * (q.2 - C * q.1 - Y) := by fun_prop
  set D := openStrip T X₁ X₂ with hD
  have hDo : IsOpen D := isOpen_openStrip hX₁.continuousOn hX₂.continuousOn
  have hCU := hasC21_travel (O := D) (c := C) (Y := Y) (F := fun y => U (α * y))
    (G := fun y => α * deriv U (α * y)) (H := fun y => α * (α * deriv (deriv U) (α * y)))
    (fun y => hasDerivAt_comp_mul hU1 α y)
    (fun y => (hasDerivAt_comp_mul hU1' α y).const_mul α)
    (continuous_const.mul (hUd.comp (continuous_const.mul continuous_id)))
    (continuous_const.mul (continuous_const.mul (hUdd.comp (continuous_const.mul continuous_id))))
  have hCV := hasC21_travel (O := D) (c := C) (Y := Y) (F := fun y => V (α * y))
    (G := fun y => α * deriv V (α * y)) (H := fun y => α * (α * deriv (deriv V) (α * y)))
    (fun y => hasDerivAt_comp_mul hV1 α y)
    (fun y => (hasDerivAt_comp_mul hV1' α y).const_mul α)
    (continuous_const.mul (hVd.comp (continuous_const.mul continuous_id)))
    (continuous_const.mul (continuous_const.mul (hVdd.comp (continuous_const.mul continuous_id))))
  set zs : ℝ × ℝ → ℝ := fun q => κ * (V (α * (q.2 - C * q.1 - Y)) - p) with hzs
  set ws : ℝ × ℝ → ℝ := fun q =>
    min (U (α * (q.2 - C * q.1 - Y)) + q₀) ((1 + θ) * U (α * (q.2 - C * q.1 - Y))) with hws
  have hzc : Continuous zs :=
    continuous_const.mul ((hV2.continuous.comp hξc).sub continuous_const)
  have hwc : Continuous ws :=
    ((hU2.continuous.comp hξc).add continuous_const).min
      (continuous_const.mul (hU2.continuous.comp hξc))
  have hws0 : ∀ q, 0 ≤ ws q := fun q => by
    have := hUb (α * (q.2 - C * q.1 - Y))
    exact le_min (by linarith) (by positivity)
  have hzs0 : ∀ q, 0 ≤ zs q := fun q => by
    have := hVb (α * (q.2 - C * q.1 - Y))
    exact mul_nonneg hκ.le (by linarith)
  have hOs : D ⊆ Ioi 0 ×ˢ univ := fun q hq => ⟨hT.trans_lt hq.1, trivial⟩
  have hg1 : ∀ q ∈ D, Function.uncurry (u 0) q ≤ 1 := fun q hq =>
    (hmem 0 q.1 (hT.trans (le_of_lt hq.1)) q.2).2
  have hg0 : ∀ q ∈ D, 0 ≤ Function.uncurry (u 0) q := fun q hq =>
    (hmem 0 q.1 (hT.trans (le_of_lt hq.1)) q.2).1
  -- the `w`-component (`u₃`): generalized supersolution
  have hsupW : IsGenSuperD d₃ (fun _ => 0)
      (frozenU (lvF₂ r₃ a₃₂ a₃₁ (Function.uncurry (u 0))) zs) ws D := by
    refine ⟨hwc.continuousOn, fun q hq => ?_⟩
    set ξ := α * (q.2 - C * q.1 - Y) with hξ
    have hfr := lvF₂_le (r := r₃) (b := a₃₂) (k := a₃₁) (g := Function.uncurry (u 0)) (q := q)
      (z := zs q) hr₃.le ha₃₁ (hzs0 q) (hws0 q) (hg0 q hq)
    have hzq : a₃₂ * zs q = a * (V ξ - p) := by rw [haa]; simp only [hzs, hξ, hκd]; ring
    by_cases h1 : q₀ ≤ θ * U ξ
    · have hwq : ws q = U ξ + q₀ := min_eq_left (by linarith)
      refine ⟨D, hDo, hq, subset_rfl, fun q => U (α * (q.2 - C * q.1 - Y)) + q₀,
        fun q => α * deriv U (α * (q.2 - C * q.1 - Y)) * -C,
        fun q => α * deriv U (α * (q.2 - C * q.1 - Y)),
        fun q => α * (α * deriv (deriv U) (α * (q.2 - C * q.1 - Y))), ?_,
        fun q' _ => min_le_left _ _, hwq.symm, ?_⟩
      · exact ⟨fun q hq => (hCU.hasDerivAt_t q hq).add_const q₀,
          fun q hq => (hCU.hasDerivAt_x q hq).add_const q₀, hCU.hasDerivAt_xx,
          hCU.continuousOn_t, hCU.continuousOn_x, hCU.continuousOn_xx⟩
      · simp only [parabolicOpD, frozenU]
        rw [hwq] at hfr
        rw [← hξ]
        have hA := hA₁ ξ h1
        have e : α * deriv U ξ * -C - d₃ * (α * (α * deriv (deriv U) ξ)) =
            -(r₃ * (deriv (deriv U) ξ + c' * deriv U ξ)) := by
          linear_combination (-(deriv U ξ)) * hC - deriv (deriv U) ξ * hαd
        rw [hzq] at hfr
        nlinarith
    · push Not at h1
      have hwq : ws q = (1 + θ) * U ξ := min_eq_right (by linarith)
      refine ⟨D, hDo, hq, subset_rfl, fun q => (1 + θ) * U (α * (q.2 - C * q.1 - Y)),
        fun q => (1 + θ) * (α * deriv U (α * (q.2 - C * q.1 - Y)) * -C),
        fun q => (1 + θ) * (α * deriv U (α * (q.2 - C * q.1 - Y))),
        fun q => (1 + θ) * (α * (α * deriv (deriv U) (α * (q.2 - C * q.1 - Y)))), ?_,
        fun q' _ => min_le_right _ _, hwq.symm, ?_⟩
      · exact ⟨fun q hq => (hCU.hasDerivAt_t q hq).const_mul (1 + θ),
          fun q hq => (hCU.hasDerivAt_x q hq).const_mul (1 + θ),
          fun q hq => (hCU.hasDerivAt_xx q hq).const_mul (1 + θ),
          continuousOn_const.mul hCU.continuousOn_t, continuousOn_const.mul hCU.continuousOn_x,
          continuousOn_const.mul hCU.continuousOn_xx⟩
      · simp only [parabolicOpD, frozenU]
        rw [hwq] at hfr
        rw [← hξ]
        have hA := hA₂ ξ h1.le
        have e : (1 + θ) * (α * deriv U ξ * -C) - d₃ * ((1 + θ) * (α * (α * deriv (deriv U) ξ)))
            = -(r₃ * ((1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ))) := by
          linear_combination (-(1 + θ) * deriv U ξ) * hC - (1 + θ) * deriv (deriv U) ξ * hαd
        rw [hzq] at hfr
        nlinarith
  -- the `z`-component (`u₂`): subsolution
  have hsubZ : IsGenSubD 1 (fun _ => 0)
      (frozenV (lvF₁ a₂₃ a₂₁ (Function.uncurry (u 0))) ws) zs D := by
    refine ⟨hzc.continuousOn, fun q hq => ?_⟩
    set ξ := α * (q.2 - C * q.1 - Y) with hξ
    refine ⟨D, hDo, hq, subset_rfl, zs,
      fun q => κ * (α * deriv V (α * (q.2 - C * q.1 - Y)) * -C),
      fun q => κ * (α * deriv V (α * (q.2 - C * q.1 - Y))),
      fun q => κ * (α * (α * deriv (deriv V) (α * (q.2 - C * q.1 - Y)))), ?_,
      fun q' _ => le_rfl, rfl, ?_⟩
    · exact ⟨fun q hq => ((hCV.hasDerivAt_t q hq).sub_const p).const_mul κ,
        fun q hq => ((hCV.hasDerivAt_x q hq).sub_const p).const_mul κ,
        fun q hq => (hCV.hasDerivAt_xx q hq).const_mul κ,
        continuousOn_const.mul hCV.continuousOn_t, continuousOn_const.mul hCV.continuousOn_x,
        continuousOn_const.mul hCV.continuousOn_xx⟩
    · simp only [parabolicOpD, frozenV]
      have hfr := lvF₁_ge (a := a₂₃) (k := a₂₁) (g := Function.uncurry (u 0)) (q := q)
        (z := zs q) (w := ws q) ha₂₁ (hzs0 q) (hws0 q) (hg1 q hq)
      rw [← hξ]
      have hB' := hB ξ
      have hwsq : ws q = min (U ξ + q₀) ((1 + θ) * U ξ) := rfl
      have hzsq : zs q = κ * (V ξ - p) := rfl
      rw [hwsq, hzsq] at hfr
      rw [← hwsq] at hB' hfr
      have e1 : κ * (V ξ - p) * (1 - a₂₁ - κ * (V ξ - p) - a₂₃ * ws q) =
          κ * r₃ * (r * (V ξ - p) * (1 - (V ξ - p) - b * ws q)) := by
        rw [← hbb]; linear_combination (-(κ * (V ξ - p) * (1 - (V ξ - p) - b * ws q))) * hrr
      have e2 : κ * (α * deriv V ξ * -C) - 1 * (κ * (α * (α * deriv (deriv V) ξ))) =
          -(κ * r₃ * (d * deriv (deriv V) ξ + c' * deriv V ξ)) := by
        linear_combination (-(κ * deriv V ξ)) * hC - κ * deriv (deriv V) ξ * hα2
      have hk3 : 0 ≤ κ * r₃ := by positivity
      have := mul_nonneg hk3 hB'
      nlinarith
  intro t ht x hx1 hx2
  have hsup := sol_superPair₂₃ hmem hsol hDo hOs
  have hI0 : closedStrip T X₁ X₂ ∩ {q | q.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun q hq => ⟨hT.trans hq.1.1, trivial⟩
  exact compComparison_strip (t₀ := T) (T₁ := t) hX₁.continuousOn hX₂.continuousOn
    zero_le_one hd₃.le
    (pairCoeffHyp_lvF (k := a₂₁) (k' := a₃₁) (G := 1) (g := Function.uncurry (u 0)) ha₂₃
      hr₃.le ha₃₂ _ fun q hq => by
      have h := hmem 0 q.1 (hT.trans (le_of_lt hq.1)) q.2
      change |u 0 q.1 q.2| ≤ 1
      exact abs_le.2 ⟨by linarith [h.1], h.2⟩)
    (isCompetitive_lvF ha₂₃ hr₃.le ha₃₂ _)
    hzc.continuousOn hwc.continuousOn ((hsol 1).1.mono hI0) ((hsol 2).1.mono hI0)
    ⟨hsubZ, hsupW⟩ hsup
    (fun y hy1 hy2 => h0 y hy1 hy2) (fun s hs => hleft s hs.1) (fun s hs => hright s hs.1)
    (t, x) ⟨ht, hx1, hx2⟩ le_rfl

end LiuLiuLam.Internal.ThmAA2

end
