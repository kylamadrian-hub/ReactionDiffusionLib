/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma3
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateDefs
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIKink
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIBarrier
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAheadGrowth
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IRateZone
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVReflect

/-!
# Part II: the left front of `v` spreads at speed `σ₃`

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
fronts II: exponentially decaying initial data* (arXiv:1908.05026v3). Let `0 < w ≤ 1` with
`w_t − D w_xx ≥ g w (k − w)` and `w(0, x) ≥ m e^{−lx}` for `x ≥ X`. With `R₀ = gk` and
`μ = l ∧ √(R₀/D)`, the upper rate of `w` vanishes on `(0, Dμ + R₀/μ)` (`upperRate_nonpos_kpp`):
it is a viscosity sub-solution of `min{ρ − sρ′ + D|ρ′|² + R₀, ρ} = 0` on `(0, ∞)`; for
`l ≥ √(R₀/D)` the envelope bound gives `ρ(2√(DR₀)) ≤ 0`; for `l < √(R₀/D)` the Clairaut line
`ls − Dl² − R₀` is an outflow barrier on `(Dl + R₀/l, ∞)` and `ρ ≤ ls + K` for large `s`
(`upperRate_le_of_init`), so `ρ(Dl + R₀/l) ≤ 0` (cone bound); the zero then propagates to the
left (`le_zero_of_isSpeedSub_left`).

For the Lotka–Volterra system under `(H_λ)`, `0 ≤ b < 1`, the reflected `v(t, −x)` satisfies
`w_t − dw_xx ≥ rw((1 − b) − w)` with data `≳ e^{−λ_v⁻x}` at `+∞`, so `v ≥ (1 − b)/2` eventually
on every cone strictly inside `−σ₃t ≤ x ≤ 0` (`ii_left_goodLower`, `ii_left_lower`).
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.II LiuLiuLam.Internal LiuLiuLam.Internal.Rate
  LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.PartI

/-- The Clairaut line `ls − Dl² − R₀` is an outflow barrier on `(σ, ∞)` if it is nonnegative
there, `2Dl ≤ σ` and the punctured lower envelope of `R` is at least `R₀`. -/
theorem isOutflowBarrier_clairautLine {D R₀ l σ : ℝ} {R : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : 2 * D * l ≤ σ) (hpos : ∀ s ∈ Ioi σ, 0 ≤ clairautLine D R₀ l s)
    (hR : ∀ s ∈ Ioi σ, R₀ ≤ liminf R (𝓝[≠] s)) :
    IsOutflowBarrier D R (Ioi σ) (clairautLine D R₀ l) := by
  refine ⟨(contDiff_clairautLine D R₀ l).continuous.continuousOn, hpos, fun s₀ hs₀ => ?_⟩
  refine ⟨clairautLine D R₀ l, contDiff_clairautLine D R₀ l, rfl,
    Eventually.of_forall fun _ => le_rfl, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_clairautLine D R₀ l s₀).deriv]; exact hl
  · rw [(hasDerivAt_clairautLine D R₀ l s₀).deriv]; linarith [mem_Ioi.1 hs₀]
  · rw [(hasDerivAt_clairautLine D R₀ l s₀).deriv]
    have h2 := clairautLine_residual D R₀ l l s₀
    simp only [sub_self, zero_mul] at h2
    linarith [hR s₀ hs₀]

variable {w : ℝ → ℝ → ℝ}

/-- **Zero rate behind the KPP speed with exponential data.** -/
theorem upperRate_nonpos_kpp {D g k l m X : ℝ} (hD : 0 < D) (hg : 0 < g) (hk : 0 < k)
    (hl : 0 < l) (hm : 0 < m)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hnear : ∀ t, 0 < t → ∀ x, g * w t x * (k - w t x) ≤
      deriv (fun s => w s x) t - D * deriv (deriv (w t)) x)
    (hinit : ∀ x, X ≤ x → m * exp (-(l * x)) ≤ w 0 x) :
    ∀ s, 0 < s → s < D * min l (Real.sqrt (g * k / D)) + g * k / min l (Real.sqrt (g * k / D)) →
      upperRate w s ≤ 0 := by
  set R₀ := g * k with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  have h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1 := fun t ht x => (h01 t ht.le x).2
  have hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(g * w p.1 p.2) ≤
      deriv (fun s => w s p.2) p.1 - D * deriv (deriv (w p.1)) p.2 := by
    intro p hp
    have h := hnear p.1 hp.1 p.2
    have h0 := (hpos p.1 hp.1 p.2).le
    have h1' := h1 p.1 hp.1 p.2
    have : -(g * w p.1 p.2) ≤ g * w p.1 p.2 * (k - w p.1 p.2) := by
      have : 0 ≤ g * w p.1 p.2 := by positivity
      nlinarith
    linarith
  have hsub : IsSpeedSub D (stepR R₀ R₀ 0) (Ioi 0) (upperRate w) :=
    isSpeedSub_upperRate_step (m := R₀) (R₀ := R₀) (c₂ := 0) hD hg hk.le le_rfl isOpen_Ioi hw
      hwc hpos h1 hnear fun ε _ η hη => by
        filter_upwards [eventually_gt_atTop 0] with t ht x _
        have h := hnear t ht x
        have h0 := (hpos t ht x).le
        have : w t x * (R₀ - η - g * w t x) ≤ g * w t x * (k - w t x) := by
          rw [hR₀]; nlinarith
        linarith
  have hRb := locBdd_stepR R₀ R₀ 0 (Ioi 0)
  have hRge : ∀ s, R₀ ≤ stepR R₀ R₀ 0 s := stepR_ge le_rfl
  set ρ := upperRate w with hρ
  set q := Real.sqrt (R₀ / D) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = R₀ / D := Real.sq_sqrt (by positivity)
  set μ := min l q with hμ
  have hμ0 : 0 < μ := lt_min hl hq0
  set σ := D * μ + R₀ / μ with hσ
  have hσ0 : 0 < σ := by positivity
  -- `ρ(σ) ≤ 0`
  have hρσ : ρ σ ≤ 0 := by
    rcases le_or_gt q l with hql | hlq
    · -- `μ = √(R₀/D)`, `σ = 2√(DR₀)`: the envelope bound
      have hμq : μ = q := min_eq_right hql
      have hσ2 : σ ^ 2 ≤ 4 * D * R₀ := by
        have e : σ = 2 * D * q := by
          rw [hσ, hμq]; field_simp; rw [hq2]; field_simp; ring
        rw [e]
        have : (2 * D * q) ^ 2 = 4 * D * (D * q ^ 2) := by ring
        rw [this, hq2]; field_simp; exact le_rfl
      exact le_zero_of_isSpeedSub_at (c₀ := 0) hD hRb hsub hσ0
        (fun s _ => Eventually.of_forall hRge) hσ2
    · -- `μ = l < √(R₀/D)`: the Clairaut line beyond `σ`, then the cone bound
      have hμl : μ = l := min_eq_left hlq.le
      have hl2 : D * l ^ 2 ≤ R₀ := by
        have : l ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hl.le hlq.le 2
        rw [hq2, le_div_iff₀ hD] at this; linarith
      have hσl : σ = D * l + R₀ / l := by rw [hσ, hμl]
      have hP : ∀ s, clairautLine D R₀ l s = l * (s - σ) := by
        intro s; rw [hσl]; unfold clairautLine; field_simp; ring
      have h2Dl : 2 * D * l ≤ σ := by
        rw [hσl]
        have : D * l ≤ R₀ / l := by rw [le_div_iff₀ hl]; nlinarith
        linarith
      have hgrowth := upperRate_le_of_init (K := g) hD hl hm hw hwc hpos h01 hlin hinit
      have hle : ∀ s ∈ Ioi σ, ρ s ≤ clairautLine D R₀ l s := by
        refine le_of_isSpeedSub_of_isOutflowBarrier_Ioi (S := ρ σ + 1) hD
          (hRb.mono fun s hs => hσ0.trans hs) (hsub.mono isOpen_Ioi fun s hs => hσ0.trans hs)
          (isOutflowBarrier_clairautLine hl.le h2Dl
            (fun s hs => by rw [hP]; exact mul_nonneg hl.le (by linarith [mem_Ioi.1 hs]))
            fun s _ => by
              have hb : ∀ᶠ t in 𝓝[≠] s, |stepR R₀ R₀ 0 t| ≤ |R₀| + |R₀| :=
                Eventually.of_forall fun t => abs_stepR_le R₀ R₀ 0 t
              exact le_liminf_of_abs_le hb (Eventually.of_forall hRge))
          hσ0.le ?_ ?_
        · have := hsub.1 σ hσ0 (ρ σ + 1) (by linarith)
          have h2 : ∀ᶠ s in 𝓝[>] σ, ρ s < ρ σ + 1 :=
            nhdsWithin_mono σ (fun s hs => hσ0.trans hs) this
          exact h2.mono fun s hs => hs.le
        · intro ε hε
          filter_upwards [eventually_gt_atTop (3 * D * l + 1),
            eventually_ge_atTop ((g + D * l ^ 2 + R₀) / ε)] with s hs hsε
          have h3 := hgrowth s hs
          rw [div_le_iff₀ hε] at hsε
          unfold clairautLine
          rw [← hρ] at h3
          nlinarith
      by_contra hcon
      push Not at hcon
      obtain ⟨K, hK⟩ := hsub.eventually_ge hD isOpen_Ioi hRb (mem_Ioi.2 hσ0) hcon
      have ht : Tendsto (fun s => clairautLine D R₀ l s + K * |s - σ|) (𝓝[>] σ)
          (𝓝 (clairautLine D R₀ l σ + K * |σ - σ|)) :=
        (((contDiff_clairautLine D R₀ l).continuous.add
          (by fun_prop : Continuous fun s => K * |s - σ|)).tendsto σ).mono_left
          nhdsWithin_le_nhds
      rw [hP σ] at ht
      simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
      have : ρ σ ≤ 0 := by
        refine ge_of_tendsto ht ?_
        filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s h1 h2
        have := hle s h2
        linarith
      linarith
  intro s hs hsσ
  have hsσ' : s < σ := by rw [hσ, hμ, hq, hR₀]; exact hsσ
  exact le_zero_of_isSpeedSub_left (c₀ := 0) hD le_rfl hR₀0 hRb hsub
    (fun _ _ => Eventually.of_forall hRge) hρσ s hs hsσ'

/-! ### The Lotka–Volterra system -/

variable {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Left spreading of `v` at speed `σ₃`**, in the reflected variable: `v(t, −x) ≥ (1 − b)/2`
eventually on every cone strictly inside `0 ≤ x ≤ σ₃t`. -/
theorem ii_left_goodLower (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hH : SatisfiesHLambda lu lvp lvm u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    GoodLower (fun t x => v t (-x)) ((1 - b) / 2) 0 (sigma3 d r b lvm) := by
  obtain ⟨-, hu₀I, -, hv₀I, hpos₀, -, -, hlvm, -, -, hbot, -⟩ := hH
  have hsol' := lvClassical_reflect hsol
  have hmem := lvClassical_mem_Icc hd hr ha hb0 (fun x => hu₀I (-x)) (fun x => hv₀I (-x)) hsol'
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol'
  have hvpos := lvClassical_v_pos hd hr ha hb0 hu₀I hv₀I hsol
    (fun h => by have := (hpos₀ 0).2; rw [h] at this; exact lt_irrefl _ this)
  obtain ⟨m, M, hm, hev⟩ := hbot
  obtain ⟨X₀, hX₀⟩ := eventually_atBot.1 hev
  have hnear : ∀ t, 0 < t → ∀ x, r * v t (-x) * ((1 - b) - v t (-x)) ≤
      deriv (fun s => v s (-x)) t - d * deriv (deriv (fun y => v t (-y))) x := by
    intro t ht x
    have e := hVeq (t, x) ⟨ht, trivial⟩
    have g0 := hmem t ht.le x
    simp only at e g0
    rw [e]
    have : 0 ≤ r * v t (-x) := mul_nonneg hr.le g0.2.1
    have := mul_le_mul_of_nonneg_left g0.1.2 hb0
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine goodLower_of_rate_zero (D := d) (g := r) (k := 1 - b) hd hr (by linarith) hV hsol'.2.1
    (fun t ht x => hvpos t ht (-x)) (fun t ht x => (hmem t ht.le x).2.2) hnear ?_
  intro s hs hsσ
  refine upperRate_nonpos_kpp (D := d) (g := r) (k := 1 - b) (l := lvm) (m := m) (X := -X₀) hd hr
    (by linarith) hlvm hm hV hsol'.2.1 (fun t ht x => hvpos t ht (-x))
    (fun t ht x => ⟨(hmem t ht x).2.1, (hmem t ht x).2.2⟩) hnear (fun y hy => ?_) s hs ?_
  · have h := (hX₀ (-y) (by linarith)).1
    rw [(hsol.2.2.2.2.2.1 (-y)).2]
    have e : exp (-(lvm * -y)) = exp (lvm * y) := by congr 1; ring
    rw [e] at h
    have he : exp (lvm * y) * exp (-(lvm * y)) = 1 := by rw [← exp_add]; simp
    have : m * exp (-(lvm * y)) ≤ exp (lvm * y) * v₀ (-y) * exp (-(lvm * y)) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    calc m * exp (-(lvm * y)) ≤ exp (lvm * y) * v₀ (-y) * exp (-(lvm * y)) := this
      _ = v₀ (-y) := by rw [mul_comm (exp (lvm * y)), mul_assoc, he, mul_one]
  · simpa [sigma3] using hsσ

/-- **Left spreading of `v` at speed `σ₃`**: for `0 < c' < c < σ₃`, `v ≥ (1 − b)/2` on
`−ct ≤ x ≤ −c't` for large `t`. -/
theorem ii_left_lower (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hH : SatisfiesHLambda lu lvp lvm u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    {c c' : ℝ} (hc' : 0 < c') (hc : c < sigma3 d r b lvm) :
    ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, -(c * t) ≤ x → x ≤ -(c' * t) → (1 - b) / 2 ≤ v t x := by
  obtain ⟨T, hT⟩ := ii_left_goodLower hd hr ha hb0 hb1 hH hsol c' c hc' hc
  refine ⟨T, fun t ht x hx1 hx2 => ?_⟩
  have := hT t ht (-x) (by linarith) (by linarith)
  simpa using this

end LiuLiuLam.Internal.PartII

end
