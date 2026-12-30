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
# Lemma A.2 of part III, strong competition: comparison with a truncated pair

Tools for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Lemma A.2 when
`a₂₃ ≥ 1 − a₂₁`. Standard profiles `P` (for `u₃`) and `Q` (for `u₂/(1 − a₂₁)`) at speed `c'`
give the pair `z̲ = (1 − a₂₁) max(Q(ξ), 0)`, `w̄ = P(ξ)`, `ξ = α(x − Ct − Y)`, `d₃α² = r₃`,
`Cα = c'r₃`. `P` must be a super-solution of the `u`-equation of the standard system with
`v = Q` everywhere, and `Q` a sub-solution of the `v`-equation with `u = P` only where
`Q > 0`: the truncation by `0` is a generalized sub-solution of the forced equation of `u₂`,
since `0` is a solution and `z̲ ≥ 0`. The order `z̲ ≤ u₂`, `u₃ ≤ w̄` propagates on moving
strips (`sol_ge_posPair_strip`).

When `P ≥ 1` and `Q ≤ 0` far behind, the order holds at the left edge and at the initial time
for free (`0 ≤ u₂`, `u₃ ≤ 1`). With `Q ≤ 1`, `u₂ ≥ 1 − a₂₁` at the right edge `x = ĉt`, and the
tail `P ≥ κ_w e^{−λξ}` dominating `u₃(t, ĉt) ≤ e^{−μt}` when `αλ(ĉ − c₀) ≤ μ`, one gets
`u₃ → 0` uniformly on `[ct, ĉt]`, `c > c₀` (`aa2_core_pos`).

## Main statements

* `LiuLiuLam.Internal.ThmAStrong.sol_ge_posPair_strip`
* `LiuLiuLam.Internal.ThmAStrong.aa2_core_pos`
-/

public section

namespace LiuLiuLam.Internal.ThmAStrong

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.ODE LiuLiuLam.III GirardinLam.Internal
  LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.ThmAA2

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- **Comparison of `(u₂, u₃)` with a truncated pair on a moving strip**
`{t ≥ T, X₁(t) ≤ x ≤ X₂(t)}`: `z̲ = (1 − a₂₁) max(Q(ξ), 0)`, `w̄ = P(ξ)`,
`ξ = α(x − Ct − Y)`. -/
theorem sol_ge_posPair_strip (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 ≤ a₂₁) (ha₂₁₁ : a₂₁ < 1)
    (ha₂₃ : 0 ≤ a₂₃) (ha₃₁ : 0 ≤ a₃₁) (ha₃₂ : 0 ≤ a₃₂)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) {d r a b : ℝ}
    (hdd : d * d₃ = 1) (hrr : r * r₃ = 1 - a₂₁) (haa : a = a₃₂ * (1 - a₂₁))
    (hbb : b * (1 - a₂₁) = a₂₃) {P Q : ℝ → ℝ}
    (hP2 : ContDiff ℝ 2 P) (hQ2 : ContDiff ℝ 2 Q) {c' : ℝ} (hP0 : ∀ ξ, 0 ≤ P ξ)
    (hA : ∀ ξ, deriv (deriv P) ξ + c' * deriv P ξ + P ξ * (1 - P ξ - a * Q ξ) ≤ 0)
    (hB : ∀ ξ, 0 < Q ξ →
      0 ≤ d * deriv (deriv Q) ξ + c' * deriv Q ξ + r * Q ξ * (1 - Q ξ - b * P ξ))
    {α C : ℝ} (hαd : d₃ * α ^ 2 = r₃) (hC : C * α = c' * r₃)
    {T Y : ℝ} (hT : 0 ≤ T) {X₁ X₂ : ℝ → ℝ} (hX₁ : Continuous X₁) (hX₂ : Continuous X₂)
    (h0 : ∀ x, X₁ T ≤ x → x ≤ X₂ T →
      (1 - a₂₁) * max (Q (α * (x - C * T - Y))) 0 ≤ u 1 T x ∧
        u 2 T x ≤ P (α * (x - C * T - Y)))
    (hleft : ∀ t, T ≤ t →
      (1 - a₂₁) * max (Q (α * (X₁ t - C * t - Y))) 0 ≤ u 1 t (X₁ t) ∧
        u 2 t (X₁ t) ≤ P (α * (X₁ t - C * t - Y)))
    (hright : ∀ t, T ≤ t →
      (1 - a₂₁) * max (Q (α * (X₂ t - C * t - Y))) 0 ≤ u 1 t (X₂ t) ∧
        u 2 t (X₂ t) ≤ P (α * (X₂ t - C * t - Y))) :
    ∀ t, T ≤ t → ∀ x, X₁ t ≤ x → x ≤ X₂ t →
      (1 - a₂₁) * max (Q (α * (x - C * t - Y))) 0 ≤ u 1 t x ∧
        u 2 t x ≤ P (α * (x - C * t - Y)) := by
  set κ := 1 - a₂₁ with hκd
  have hκ : 0 < κ := by rw [hκd]; linarith
  obtain ⟨hP1, hP1'⟩ := hasDerivAt_of_contDiff_two hP2
  obtain ⟨hQ1, hQ1'⟩ := hasDerivAt_of_contDiff_two hQ2
  have hPd : Continuous (deriv P) := hP2.continuous_deriv (by norm_num)
  have hQd : Continuous (deriv Q) := hQ2.continuous_deriv (by norm_num)
  have hPdd : Continuous (deriv (deriv P)) := by
    have : ContDiff ℝ 1 (deriv P) := hP2.deriv'
    exact this.continuous_deriv le_rfl
  have hQdd : Continuous (deriv (deriv Q)) := by
    have : ContDiff ℝ 1 (deriv Q) := hQ2.deriv'
    exact this.continuous_deriv le_rfl
  have hα2 : α ^ 2 = r₃ * d := by linear_combination (-α ^ 2) * hdd + d * hαd
  have hξc : Continuous fun q : ℝ × ℝ => α * (q.2 - C * q.1 - Y) := by fun_prop
  set D := openStrip T X₁ X₂ with hD
  have hDo : IsOpen D := isOpen_openStrip hX₁.continuousOn hX₂.continuousOn
  have hCP := hasC21_travel (O := D) (c := C) (Y := Y) (F := fun y => P (α * y))
    (G := fun y => α * deriv P (α * y)) (H := fun y => α * (α * deriv (deriv P) (α * y)))
    (fun y => hasDerivAt_comp_mul hP1 α y)
    (fun y => (hasDerivAt_comp_mul hP1' α y).const_mul α)
    (continuous_const.mul (hPd.comp (continuous_const.mul continuous_id)))
    (continuous_const.mul (continuous_const.mul (hPdd.comp (continuous_const.mul continuous_id))))
  have hCQ := hasC21_travel (O := D) (c := C) (Y := Y) (F := fun y => Q (α * y))
    (G := fun y => α * deriv Q (α * y)) (H := fun y => α * (α * deriv (deriv Q) (α * y)))
    (fun y => hasDerivAt_comp_mul hQ1 α y)
    (fun y => (hasDerivAt_comp_mul hQ1' α y).const_mul α)
    (continuous_const.mul (hQd.comp (continuous_const.mul continuous_id)))
    (continuous_const.mul (continuous_const.mul (hQdd.comp (continuous_const.mul continuous_id))))
  set zs : ℝ × ℝ → ℝ := fun q => κ * max (Q (α * (q.2 - C * q.1 - Y))) 0 with hzs
  set ws : ℝ × ℝ → ℝ := fun q => P (α * (q.2 - C * q.1 - Y)) with hws
  have hzc : Continuous zs :=
    continuous_const.mul ((hQ2.continuous.comp hξc).max continuous_const)
  have hwc : Continuous ws := hP2.continuous.comp hξc
  have hws0 : ∀ q, 0 ≤ ws q := fun q => hP0 _
  have hzs0 : ∀ q, 0 ≤ zs q := fun q => mul_nonneg hκ.le (le_max_right _ _)
  have hOs : D ⊆ Ioi 0 ×ˢ univ := fun q hq => ⟨hT.trans_lt hq.1, trivial⟩
  have hg1 : ∀ q ∈ D, Function.uncurry (u 0) q ≤ 1 := fun q hq =>
    (hmem 0 q.1 (hT.trans (le_of_lt hq.1)) q.2).2
  have hg0 : ∀ q ∈ D, 0 ≤ Function.uncurry (u 0) q := fun q hq =>
    (hmem 0 q.1 (hT.trans (le_of_lt hq.1)) q.2).1
  -- the `w`-component (`u₃`): classical supersolution
  have hsupW : IsGenSuperD d₃ (fun _ => 0)
      (frozenU (lvF₂ r₃ a₃₂ a₃₁ (Function.uncurry (u 0))) zs) ws D := by
    refine ⟨hwc.continuousOn, fun q hq => ?_⟩
    set ξ := α * (q.2 - C * q.1 - Y) with hξ
    have hfr := lvF₂_le (r := r₃) (b := a₃₂) (k := a₃₁) (g := Function.uncurry (u 0)) (q := q)
      (z := zs q) hr₃.le ha₃₁ (hzs0 q) (hws0 q) (hg0 q hq)
    have hzq : a * Q ξ ≤ a₃₂ * zs q := by
      rw [haa]; simp only [hzs, hξ, hκd]
      have := mul_le_mul_of_nonneg_left (le_max_left (Q (α * (q.2 - C * q.1 - Y))) 0)
        (mul_nonneg ha₃₂ hκ.le)
      linarith
    refine ⟨D, hDo, hq, subset_rfl, ws, fun q => α * deriv P (α * (q.2 - C * q.1 - Y)) * -C,
      fun q => α * deriv P (α * (q.2 - C * q.1 - Y)),
      fun q => α * (α * deriv (deriv P) (α * (q.2 - C * q.1 - Y))), hCP,
      fun q' _ => le_rfl, rfl, ?_⟩
    simp only [parabolicOpD, frozenU]
    have hA' := hA ξ
    have e : α * deriv P ξ * -C - d₃ * (α * (α * deriv (deriv P) ξ)) =
        -(r₃ * (deriv (deriv P) ξ + c' * deriv P ξ)) := by
      linear_combination (-(deriv P ξ)) * hC - deriv (deriv P) ξ * hαd
    have hwsq : ws q = P ξ := rfl
    rw [hwsq] at hfr
    have h1 : r₃ * P ξ * (1 - P ξ - a₃₂ * zs q) ≤ r₃ * P ξ * (1 - P ξ - a * Q ξ) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr₃.le (hP0 ξ))
    rw [← hξ]
    nlinarith
  -- the `z`-component (`u₂`): generalized subsolution
  have hsubZ : IsGenSubD 1 (fun _ => 0)
      (frozenV (lvF₁ a₂₃ a₂₁ (Function.uncurry (u 0))) ws) zs D := by
    refine ⟨hzc.continuousOn, fun q hq => ?_⟩
    set ξ := α * (q.2 - C * q.1 - Y) with hξ
    by_cases hQp : 0 < Q ξ
    · refine ⟨D, hDo, hq, subset_rfl, fun q => κ * Q (α * (q.2 - C * q.1 - Y)),
        fun q => κ * (α * deriv Q (α * (q.2 - C * q.1 - Y)) * -C),
        fun q => κ * (α * deriv Q (α * (q.2 - C * q.1 - Y))),
        fun q => κ * (α * (α * deriv (deriv Q) (α * (q.2 - C * q.1 - Y)))), ?_,
        fun q' _ => mul_le_mul_of_nonneg_left (le_max_left _ _) hκ.le, ?_, ?_⟩
      · exact ⟨fun q hq => (hCQ.hasDerivAt_t q hq).const_mul κ,
          fun q hq => (hCQ.hasDerivAt_x q hq).const_mul κ,
          fun q hq => (hCQ.hasDerivAt_xx q hq).const_mul κ,
          continuousOn_const.mul hCQ.continuousOn_t, continuousOn_const.mul hCQ.continuousOn_x,
          continuousOn_const.mul hCQ.continuousOn_xx⟩
      · change κ * Q ξ = κ * max (Q ξ) 0
        rw [max_eq_left hQp.le]
      · simp only [parabolicOpD, frozenV]
        rw [← hξ]
        have hfr := lvF₁_ge (a := a₂₃) (k := a₂₁) (g := Function.uncurry (u 0)) (q := q)
          (z := κ * Q ξ) (w := ws q) ha₂₁ (mul_nonneg hκ.le hQp.le) (hws0 q) (hg1 q hq)
        have hB' := hB ξ hQp
        have hwsq : ws q = P ξ := rfl
        rw [hwsq] at hfr
        have e1 : κ * Q ξ * (1 - a₂₁ - κ * Q ξ - a₂₃ * P ξ) =
            κ * r₃ * (r * Q ξ * (1 - Q ξ - b * P ξ)) := by
          rw [← hbb]; linear_combination (-(κ * Q ξ * (1 - Q ξ - b * P ξ))) * hrr
        have e2 : κ * (α * deriv Q ξ * -C) - 1 * (κ * (α * (α * deriv (deriv Q) ξ))) =
            -(κ * r₃ * (d * deriv (deriv Q) ξ + c' * deriv Q ξ)) := by
          linear_combination (-(κ * deriv Q ξ)) * hC - κ * deriv (deriv Q) ξ * hα2
        have hk3 : 0 ≤ κ * r₃ := by positivity
        have := mul_nonneg hk3 hB'
        nlinarith
    · push Not at hQp
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        hasC21_const 0 D, fun q' _ => hzs0 q', ?_, ?_⟩
      · change (0 : ℝ) = κ * max (Q ξ) 0
        rw [max_eq_right hQp, mul_zero]
      · simp [parabolicOpD, frozenV, lvF₁, lvM₁]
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

/-- **The comparison argument of Lemma A.2, strong competition** (see the module docstring).
No order at the left edge is needed: `P ≥ 1` and `Q ≤ 0` on `(−∞, ξ_L]`. -/
theorem aa2_core_pos (hd₃ : 0 < d₃) (hr₃ : 0 < r₃) (ha₂₁ : 0 ≤ a₂₁) (ha₂₁₁ : a₂₁ < 1)
    (ha₂₃ : 0 ≤ a₂₃) (ha₃₁ : 0 ≤ a₃₁) (ha₃₂ : 0 ≤ a₃₂)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) {d r a b : ℝ}
    (hdd : d * d₃ = 1) (hrr : r * r₃ = 1 - a₂₁) (haa : a = a₃₂ * (1 - a₂₁))
    (hbb : b * (1 - a₂₁) = a₂₃) {P Q : ℝ → ℝ}
    (hP2 : ContDiff ℝ 2 P) (hQ2 : ContDiff ℝ 2 Q) {c' : ℝ} (hP0 : ∀ ξ, 0 < P ξ)
    (hQ1 : ∀ ξ, Q ξ ≤ 1)
    (hA : ∀ ξ, deriv (deriv P) ξ + c' * deriv P ξ + P ξ * (1 - P ξ - a * Q ξ) ≤ 0)
    (hB : ∀ ξ, 0 < Q ξ →
      0 ≤ d * deriv (deriv Q) ξ + c' * deriv Q ξ + r * Q ξ * (1 - Q ξ - b * P ξ))
    (hPa : Antitone P) (hPtop : Tendsto P atTop (𝓝 0)) {ξL : ℝ}
    (hbeh : ∀ ξ, ξ ≤ ξL → 1 ≤ P ξ ∧ Q ξ ≤ 0)
    {lam κw ξs : ℝ} (hlam : 0 < lam) (hκw : 0 < κw)
    (htail : ∀ ξ, ξs ≤ ξ → κw * exp (-(lam * ξ)) ≤ P ξ)
    {α c₀ : ℝ} (hα : 0 < α) (hαd : d₃ * α ^ 2 = r₃) (hC : c₀ * α = c' * r₃)
    {c cL ĉ μ : ℝ} (hc₀c : c₀ < c) (hcL : cL < c₀) (hcLĉ : cL ≤ ĉ) (hμ0 : 0 < μ)
    (hlamμ : α * lam * (ĉ - c₀) ≤ μ) :
    ∃ T₀ ≥ 0, ∀ T ≥ T₀,
      (∀ t ≥ T, u 2 t (ĉ * t) ≤ exp (-(μ * t)) ∧ 1 - a₂₁ ≤ u 1 t (ĉ * t)) →
      ∀ ε' > 0, ∃ T' : ℝ, ∀ t ≥ T', ∀ x, c * t ≤ x → x ≤ ĉ * t → u 2 t x ≤ ε' := by
  have hκ : 0 < 1 - a₂₁ := by linarith
  have hregion : ∀ t, 0 ≤ t → ∀ x ξ, ξ ≤ ξL →
      (1 - a₂₁) * max (Q ξ) 0 ≤ u 1 t x ∧ u 2 t x ≤ P ξ := by
    intro t ht x ξ hξ
    obtain ⟨h1, h2⟩ := hbeh ξ hξ
    refine ⟨?_, (hmem 2 t ht x).2.trans h1⟩
    rw [max_eq_right h2, mul_zero]
    exact (hmem 1 t ht x).1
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
  have hPs := hP0 ξs
  refine ⟨max 0 (-(Real.log (P ξs)) / μ), le_max_left _ _, fun T hT hright => ?_⟩
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hT
  have hTμ : exp (-(μ * T)) ≤ P ξs := by
    have h1 : -(Real.log (P ξs)) / μ ≤ T := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hμ0] at h1
    calc exp (-(μ * T)) ≤ exp (Real.log (P ξs)) := exp_le_exp.2 (by linarith)
      _ = P ξs := exp_log hPs
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (ĉ - c₀) * T + K := ⟨_, rfl⟩
  have hcomp := sol_ge_posPair_strip (u := u) hd₃ hr₃ ha₂₁ ha₂₁₁ ha₂₃ ha₃₁ ha₃₂ hmem hsol
    hdd hrr haa hbb hP2 hQ2 (fun ξ => (hP0 ξ).le) hA hB hαd hC
    (T := T) (Y := Y) hT0 (X₁ := fun t => cL * t) (X₂ := fun t => ĉ * t)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) ?_ ?_ ?_
  rotate_left
  · -- initial time
    intro x hx1 hx2
    refine hregion T hT0 x _ ?_
    have h1 : x - c₀ * T - Y ≤ -K := by
      rw [hY]; linarith
    have := mul_le_mul_of_nonneg_left h1 hα.le
    linarith
  · -- left boundary
    intro t ht
    refine hregion t (hT0.trans ht) _ _ ?_
    have h1 : cL * t - c₀ * t - Y ≤ -K := by
      have e1 : (cL - c₀) * t ≤ (cL - c₀) * T :=
        mul_le_mul_of_nonpos_left ht (by linarith)
      have e2 : (cL - ĉ) * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hT0
      rw [hY]; linarith
    have := mul_le_mul_of_nonneg_left h1 hα.le
    linarith
  · -- right boundary
    intro t ht
    obtain ⟨h1, h2⟩ := hright t ht
    refine ⟨?_, ?_⟩
    · have : max (Q (α * (ĉ * t - c₀ * t - Y))) 0 ≤ 1 :=
        max_le (hQ1 _) zero_le_one
      have := mul_le_mul_of_nonneg_left this hκ.le
      linarith
    · set ξ := α * (ĉ * t - c₀ * t - Y) with hξd
      have hPξ : exp (-(μ * t)) ≤ P ξ := by
        rcases le_or_gt ξ ξs with hs | hs
        · calc exp (-(μ * t)) ≤ exp (-(μ * T)) :=
                exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ht hμ0.le))
            _ ≤ P ξs := hTμ
            _ ≤ P ξ := hPa hs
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
            _ ≤ P ξ := h3
      linarith
  -- conclusion
  intro ε' hε'
  obtain ⟨ξ₁, hξ₁⟩ := eventually_atTop.1 (hPtop.eventually (gt_mem_nhds hε'))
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
  exact hup.trans (hξ₁ _ hξ).le

end LiuLiuLam.Internal.ThmAStrong

end
