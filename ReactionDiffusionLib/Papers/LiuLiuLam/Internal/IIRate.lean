/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma1
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma2
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateDefs
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.SpeedVIBarrier
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IRateZone
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAhead
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAheadGrowth
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IIAheadLeft
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.KPPAhead
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVPositivity

/-!
# Part II: lower bounds up to `σ₁`

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
fronts II: exponentially decaying initial data* (arXiv:1908.05026v3).

* `upperRate_nonpos_at_kpp`: let `0 < w ≤ 1` with `w_t − D w_xx ≥ −K w` and
  `w(0, x) ≥ m e^{−lx}` for large `x`, and let its upper rate be a viscosity sub-solution of
  `min{ρ − sρ′ + D|ρ′|² + R, ρ} = 0` on `(0, ∞)` with `R ≥ R₀` near every point beyond
  `σ = Dμ + R₀/μ`, `μ = l ∧ √(R₀/D)`. Then `ρ(σ) ≤ 0` (the envelope bound if `μ = √(R₀/D)`;
  otherwise the Clairaut line `ls − Dl² − R₀` is an outflow barrier beyond `σ`, and the cone
  bound applies).
* `ii_v_goodLower` (`σ₂ ≤ σ₁`): `v ≥ κ > 0` on every cone strictly inside `c₀t ≤ x ≤ σ₁t`.
  Here `R = r(1 − b)` on `s ≤ σ₂` and `R = r` beyond, since `u → 0` beyond `(σ₂ + ε)t`.
* `ii_u_goodLower` (`σ₁ = σ₂`): `u ≥ κ > 0` on every cone strictly inside `c₀t ≤ x ≤ σ₁t`.
  Here `R = 1 − a` on `s ≤ σ₁` and `R = 1` beyond, since `v → 0` beyond `(σ₁ + ε)t`.
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.II LiuLiuLam.Internal LiuLiuLam.Internal.Rate
  LiuLiuLam.Internal.ThmB LiuLiuLam.Internal.PartI

variable {w : ℝ → ℝ → ℝ}

/-- **The upper rate vanishes at the KPP speed of exponential data.** -/
theorem upperRate_nonpos_at_kpp {D R₀ K l m X : ℝ} {R : ℝ → ℝ} (hD : 0 < D) (hR₀0 : 0 < R₀)
    (hl : 0 < l) (hm : 0 < m)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h01 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(K * w p.1 p.2) ≤
      deriv (fun s => w s p.2) p.1 - D * deriv (deriv (w p.1)) p.2)
    (hinit : ∀ x, X ≤ x → m * exp (-(l * x)) ≤ w 0 x)
    (hRb : LocBdd R (Ioi 0)) (hsub : IsSpeedSub D R (Ioi 0) (upperRate w))
    (hRge : ∀ s, D * min l (Real.sqrt (R₀ / D)) + R₀ / min l (Real.sqrt (R₀ / D)) < s →
      ∀ᶠ t in 𝓝[≠] s, R₀ ≤ R t) :
    upperRate w (D * min l (Real.sqrt (R₀ / D)) + R₀ / min l (Real.sqrt (R₀ / D))) ≤ 0 := by
  set ρ := upperRate w with hρ
  set q := Real.sqrt (R₀ / D) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = R₀ / D := Real.sq_sqrt (by positivity)
  set μ := min l q with hμ
  have hμ0 : 0 < μ := lt_min hl hq0
  set σ := D * μ + R₀ / μ with hσ
  have hσ0 : 0 < σ := by positivity
  rcases le_or_gt q l with hql | hlq
  · -- `μ = √(R₀/D)`, `σ = 2√(DR₀)`: the envelope bound
    have hμq : μ = q := min_eq_right hql
    have hσ2 : σ ^ 2 ≤ 4 * D * R₀ := by
      have e : σ = 2 * D * q := by
        rw [hσ, hμq]; field_simp; rw [hq2]; field_simp; ring
      rw [e]
      have : (2 * D * q) ^ 2 = 4 * D * (D * q ^ 2) := by ring
      rw [this, hq2]; field_simp; exact le_rfl
    exact le_zero_of_isSpeedSub_at (c₀ := 0) hD hRb hsub hσ0 hRge hσ2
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
    have hgrowth := upperRate_le_of_init hD hl hm hw hwc hpos h01 hlin hinit
    have hle : ∀ s ∈ Ioi σ, ρ s ≤ clairautLine D R₀ l s := by
      refine le_of_isSpeedSub_of_isOutflowBarrier_Ioi (S := ρ σ + 1) hD
        (hRb.mono fun s hs => hσ0.trans hs) (hsub.mono isOpen_Ioi fun s hs => hσ0.trans hs)
        (isOutflowBarrier_clairautLine hl.le h2Dl
          (fun s hs => by rw [hP]; exact mul_nonneg hl.le (by linarith [mem_Ioi.1 hs]))
          fun s hs => by
            obtain ⟨M, hM⟩ := hRb s (hσ0.trans hs)
            exact le_liminf_of_abs_le (nhdsWithin_le_nhds hM) (hRge s hs))
        hσ0.le ?_ ?_
      · have := hsub.1 σ hσ0 (ρ σ + 1) (by linarith)
        have h2 : ∀ᶠ s in 𝓝[>] σ, ρ s < ρ σ + 1 :=
          nhdsWithin_mono σ (fun s hs => hσ0.trans hs) this
        exact h2.mono fun s hs => hs.le
      · intro ε hε
        filter_upwards [eventually_gt_atTop (3 * D * l + 1),
          eventually_ge_atTop ((|K| + D * l ^ 2 + R₀) / ε)] with s hs hsε
        have h3 := hgrowth s hs
        rw [div_le_iff₀ hε] at hsε
        unfold clairautLine
        rw [← hρ] at h3
        nlinarith [le_abs_self K]
    by_contra hcon
    push Not at hcon
    obtain ⟨K', hK'⟩ := hsub.eventually_ge hD isOpen_Ioi hRb (mem_Ioi.2 hσ0) hcon
    have ht : Tendsto (fun s => clairautLine D R₀ l s + K' * |s - σ|) (𝓝[>] σ)
        (𝓝 (clairautLine D R₀ l σ + K' * |σ - σ|)) :=
      (((contDiff_clairautLine D R₀ l).continuous.add
        (by fun_prop : Continuous fun s => K' * |s - σ|)).tendsto σ).mono_left
        nhdsWithin_le_nhds
    rw [hP σ] at ht
    simp only [sub_self, abs_zero, mul_zero, add_zero] at ht
    have : ρ σ ≤ 0 := by
      refine ge_of_tendsto ht ?_
      filter_upwards [nhdsWithin_le_nhds hK', self_mem_nhdsWithin] with s h1 h2
      have := hle s h2
      linarith
    linarith

theorem eventually_stepR_eq {m R₀ c₂ s : ℝ} (hs : c₂ < s) :
    ∀ᶠ t in 𝓝[≠] s, R₀ ≤ stepR m R₀ c₂ t :=
  nhdsWithin_le_nhds ((eventually_gt_nhds hs).mono fun t ht => by
    simp [stepR, not_le.2 ht])

/-- Exponential lower bound of data `g ∼ e^{−ℓx}` at `+∞`. -/
theorem init_ge_of_simExp {g : ℝ → ℝ} {ℓ : ℝ} (hg : simExpAtTop g ℓ) :
    ∃ m X : ℝ, 0 < m ∧ ∀ x, X ≤ x → m * exp (-(ℓ * x)) ≤ g x := by
  obtain ⟨m, M, hm, hev⟩ := hg
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨m, X, hm, fun x hx => ?_⟩
  have h := (hX x hx).1
  have he : exp (ℓ * x) * exp (-(ℓ * x)) = 1 := by rw [← exp_add]; simp
  calc m * exp (-(ℓ * x)) ≤ exp (ℓ * x) * g x * exp (-(ℓ * x)) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = g x := by rw [mul_comm (exp (ℓ * x)), mul_assoc, he, mul_one]

/-! ### The Lotka–Volterra system -/

variable {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `u → 0` uniformly beyond `(σ₂ + ε)t`. -/
theorem ii_u_small_ahead (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : SatisfiesHLambda lu lvp lvm u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (sigma2 lu + ε) * t < x →
      u t x ≤ η := by
  obtain ⟨-, hu₀I, -, hv₀I, -, hlu, -, -, -, hsu, -, -⟩ := hH
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hinit := hsol.2.2.2.2.2.1
  intro ε hε η hη
  set μ' := min lu 1 with hμ'
  have hμ'0 : 0 < μ' := lt_min hlu one_pos
  obtain ⟨C', hC', hgC'⟩ := init_le_of_simExp hμ'0 (min_le_left _ _)
    (fun x => (hu₀I x).2) hsu
  have hbu := exp_ahead (w := u) (D := 1) (ρ := 1) one_pos one_pos hμ'0
    hC' hU hsol.1 (fun t ht x => ⟨(hmem t ht x).1.1, (hmem t ht x).1.2⟩)
    (fun p hp => by
      have e := hUeq p hp
      have h0 := hmem p.1 (le_of_lt hp.1) p.2
      have h1 : 0 ≤ u p.1 p.2 * (a * v p.1 p.2) := by
        have := h0.1.1; have := h0.2.1; positivity
      nlinarith)
    (fun y => by rw [(hinit y).1]; exact hgC' y)
  have e2 : 1 * μ' + 1 / μ' = sigma2 lu := by rw [sigma2, ← hμ', one_mul]
  rw [e2] at hbu
  exact eventually_le_of_exp hμ'0 hC' (by linarith : sigma2 lu < sigma2 lu + ε) hη hbu

/-- **`v` is bounded below up to `σ₁`** when `σ₂ ≤ σ₁`: for every `c₀ > 0`, `v ≥ κ > 0`
eventually on every cone strictly inside `c₀t ≤ x ≤ σ₁t`. -/
theorem ii_v_goodLower (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hH : SatisfiesHLambda lu lvp lvm u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hσ : sigma2 lu ≤ sigma1 d r lvp) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ κ > (0 : ℝ), GoodLower v κ c₀ (sigma1 d r lvp) := by
  have hsmall := ii_u_small_ahead hd hr ha hb0 hH hsol
  obtain ⟨-, hu₀I, -, hv₀I, hpos₀, -, hlvp, -, -, -, -, hsv⟩ := hH
  have hmem := lvClassical_mem_Icc hd hr ha hb0 hu₀I hv₀I hsol
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol
  have hvpos := lvClassical_v_pos hd hr ha hb0 hu₀I hv₀I hsol
    (fun h => by have := (hpos₀ 0).2; rw [h] at this; exact lt_irrefl _ this)
  have h1 : ∀ t, 0 < t → ∀ x, v t x ≤ 1 := fun t ht x => (hmem t ht.le x).2.2
  have hnear : ∀ t, 0 < t → ∀ x, r * v t x * ((1 - b) - v t x) ≤
      deriv (fun s => v s x) t - d * deriv (deriv (v t)) x := by
    intro t ht x
    rw [hVeq (t, x) ⟨ht, trivial⟩]
    have g0 := hmem t ht.le x
    have : 0 ≤ r * v t x := mul_nonneg hr.le g0.2.1
    have := mul_le_mul_of_nonneg_left g0.1.2 hb0
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfar : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (sigma2 lu + ε) * t < x →
      v t x * (r - η - r * v t x) ≤ deriv (fun s => v s x) t - d * deriv (deriv (v t)) x := by
    intro ε hε η hη
    filter_upwards [hsmall ε hε (η / r) (by positivity), eventually_gt_atTop 0]
      with t ht ht0 x hx
    rw [hVeq (t, x) ⟨ht0, trivial⟩]
    have g0 := hmem t ht0.le x
    have hu := ht x hx
    have h2 : b * u t x ≤ η / r := by
      have := mul_le_mul_of_nonneg_right hb1.le g0.1.1
      linarith
    have h3 : r * (b * u t x) ≤ η := by
      have := mul_le_mul_of_nonneg_left h2 hr.le
      rwa [mul_div_cancel₀ _ hr.ne'] at this
    have h4 : r - η - r * v t x ≤ r * (1 - v t x - b * u t x) := by nlinarith
    have := mul_le_mul_of_nonneg_left h4 g0.2.1
    linarith
  have hsub := isSpeedSub_upperRate_step (m := r * (1 - b)) (R₀ := r) (c₂ := sigma2 lu)
    (Ω := Ioi 0) hd hr (by linarith) le_rfl isOpen_Ioi hV hsol.2.1 hvpos h1 hnear hfar
  have hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(r * v p.1 p.2) ≤
      deriv (fun s => v s p.2) p.1 - d * deriv (deriv (v p.1)) p.2 := by
    intro p hp
    have h := hnear p.1 hp.1 p.2
    have h0 := (hvpos p.1 hp.1 p.2).le
    have h1' := h1 p.1 hp.1 p.2
    have : -(r * v p.1 p.2) ≤ r * v p.1 p.2 * ((1 - b) - v p.1 p.2) := by
      have : 0 ≤ r * v p.1 p.2 := by positivity
      nlinarith
    linarith
  obtain ⟨m, X, hm, hinit⟩ := init_ge_of_simExp hsv
  have hat : upperRate v (sigma1 d r lvp) ≤ 0 :=
    upperRate_nonpos_at_kpp (R₀ := r) (K := r) hd hr hlvp hm hV hsol.2.1 hvpos
      (fun t ht x => ⟨(hmem t ht x).2.1, (hmem t ht x).2.2⟩) hlin
      (fun x hx => by rw [(hsol.2.2.2.2.2.1 x).2]; exact hinit x hx)
      (locBdd_stepR _ _ _ _) hsub
      (fun s hs => eventually_stepR_eq (lt_of_le_of_lt hσ hs))
  have hb' : 0 < r * (1 - b) := by nlinarith
  refine ⟨(1 - b) / 2, by linarith, goodLower_of_rate_zero (D := d) (g := r) (k := 1 - b) hd hr
    (by linarith) hV hsol.2.1 hvpos h1 hnear fun s hs hsσ => ?_⟩
  exact le_zero_of_isSpeedSub_left (c₀ := c₀) hd hc₀.le hb' (locBdd_stepR _ _ _ _)
    (hsub.mono isOpen_Ioi fun s hs => hc₀.trans hs)
    (fun _ _ => Eventually.of_forall (stepR_ge (by nlinarith))) hat s hs hsσ

/-- **`u` is bounded below up to `σ₁`** when `σ₁ = σ₂`: for every `c₀ > 0`, `u ≥ κ > 0`
eventually on every cone strictly inside `c₀t ≤ x ≤ σ₁t`. -/
theorem ii_u_goodLower (hd : 0 < d) (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hH : SatisfiesHLambda lu lvp lvm u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hσ : sigma1 d r lvp = sigma2 lu) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ κ > (0 : ℝ), GoodLower u κ c₀ (sigma1 d r lvp) := by
  have hext := ii_ahead hd hr ha0 hb hH hsol hσ.ge
  obtain ⟨-, hu₀I, -, hv₀I, hpos₀, hlu, -, -, -, hsu, -, -⟩ := hH
  have hmem := lvClassical_mem_Icc hd hr ha0 hb hu₀I hv₀I hsol
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hupos := lvClassical_u_pos hd hr ha0 hb hu₀I hv₀I hsol
    (fun h => by have := (hpos₀ 0).1; rw [h] at this; exact lt_irrefl _ this)
  have h1 : ∀ t, 0 < t → ∀ x, u t x ≤ 1 := fun t ht x => (hmem t ht.le x).1.2
  have hnear : ∀ t, 0 < t → ∀ x, 1 * u t x * ((1 - a) - u t x) ≤
      deriv (fun s => u s x) t - 1 * deriv (deriv (u t)) x := by
    intro t ht x
    rw [hUeq (t, x) ⟨ht, trivial⟩]
    have g0 := hmem t ht.le x
    have := mul_le_mul_of_nonneg_left g0.2.2 ha0
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) g0.1.1
  have hfar : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (sigma1 d r lvp + ε) * t < x →
      u t x * (1 - η - 1 * u t x) ≤ deriv (fun s => u s x) t - 1 * deriv (deriv (u t)) x := by
    intro ε hε η hη
    filter_upwards [hext ε hε η hη, eventually_gt_atTop 0] with t ht ht0 x hx
    rw [hUeq (t, x) ⟨ht0, trivial⟩]
    have g0 := hmem t ht0.le x
    have hv := ht x hx
    rw [abs_of_nonneg g0.1.1, abs_of_nonneg g0.2.1] at hv
    have h2 : a * v t x ≤ η := by
      have := mul_le_mul_of_nonneg_right ha1.le g0.2.1
      linarith [g0.1.1]
    have h4 : 1 - η - 1 * u t x ≤ 1 - u t x - a * v t x := by linarith
    exact mul_le_mul_of_nonneg_left h4 g0.1.1
  have hsub := isSpeedSub_upperRate_step (m := 1 - a) (R₀ := 1) (c₂ := sigma1 d r lvp)
    (Ω := Ioi 0) one_pos one_pos (by linarith) (by linarith) isOpen_Ioi hU hsol.1 hupos h1
    hnear hfar
  have hlin : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), -(1 * u p.1 p.2) ≤
      deriv (fun s => u s p.2) p.1 - 1 * deriv (deriv (u p.1)) p.2 := by
    intro p hp
    have h := hnear p.1 hp.1 p.2
    have h0 := (hupos p.1 hp.1 p.2).le
    have h1' := h1 p.1 hp.1 p.2
    nlinarith
  obtain ⟨m, X, hm, hinit⟩ := init_ge_of_simExp hsu
  have e : (1 : ℝ) * min lu (Real.sqrt (1 / 1)) + 1 / min lu (Real.sqrt (1 / 1)) =
      sigma1 d r lvp := by
    rw [hσ, sigma2, div_one, Real.sqrt_one, one_mul]
  have hat := upperRate_nonpos_at_kpp (D := 1) (R₀ := 1) (K := 1) one_pos one_pos hlu hm hU
    hsol.1 hupos (fun t ht x => ⟨(hmem t ht x).1.1, (hmem t ht x).1.2⟩) hlin
    (fun x hx => by rw [(hsol.2.2.2.2.2.1 x).1]; exact hinit x hx)
    (locBdd_stepR _ _ _ _) hsub
    (fun s hs => eventually_stepR_eq (by rw [e] at hs; exact hs))
  rw [e] at hat
  refine ⟨(1 - a) / 2, by linarith, goodLower_of_rate_zero (D := 1) (g := 1) (k := 1 - a)
    one_pos one_pos (by linarith) hU hsol.1 hupos h1 hnear fun s hs hsσ => ?_⟩
  exact le_zero_of_isSpeedSub_left (c₀ := c₀) one_pos hc₀.le (by linarith : (0 : ℝ) < 1 - a)
    (locBdd_stepR _ _ _ _) (hsub.mono isOpen_Ioi fun s hs => hc₀.trans hs)
    (fun _ _ => Eventually.of_forall (stepR_ge (by linarith))) hat s hs hsσ

end LiuLiuLam.Internal.PartII

end
