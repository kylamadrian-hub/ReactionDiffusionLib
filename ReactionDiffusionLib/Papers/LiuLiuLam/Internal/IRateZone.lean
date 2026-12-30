/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IRateZero
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Back
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.CNlp
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.SatisfiesHInfty
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.Prop31
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.ExpBarriers
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.VTools
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVPositivity

/-!
# Positive lower bounds on zones by the rate-function argument

Q. Liu, S. Liu, K.-Y. Lam I, the zones behind the fronts in Theorems 1.3 and 1.4. For a function
`0 < w ≤ 1` with `w_t − Dw_xx ≥ g w (k − w)` everywhere and `w_t − Dw_xx ≥ w (R₀ − η − g w)`
eventually beyond `(c₂ + ε)t`, the upper rate of `w` is a viscosity sub-solution with
`R = m χ_{s ≤ c₂} + R₀ χ_{s > c₂}` (`isSpeedSub_upperRate_step`); if it vanishes on `(c₀, c₃)`,
then `w ≥ k/2` eventually on every cone inside (`goodLower_of_rate_zero`).

For the Lotka–Volterra system `u_t − u_xx = u(1 − u − av)`, `v_t − dv_xx = rv(1 − v − bu)` under
`(H_∞)`, `0 < a, b < 1`:
* `dr ≥ 1`: `v ≥ κ > 0` on `(c₀t, 2t)` (`goodLower_v`), `D = d`, `R₀ = r`, `c₂ = 2` (`u → 0`
  beyond `(2 + ε)t`);
* `dr = 1`: `u ≥ κ > 0` on `(c₀t, 2t)` (`goodLower_u_eq`), `D = 1`, `R₀ = 1`, `c₂ = 2`;
* `dr > 1`: `u ≥ κ > 0` on `(c₀t, c_nlp t)` (`goodLower_u_gt`), `R = 1 − aχ_{s ≤ 2√(dr)}`.
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.Internal LiuLiuLam.Internal.Rate LiuLiuLam.Internal.ThmB GirardinLam.Internal

/-- The two-valued coefficient `m χ_{s ≤ c₂} + R₀ χ_{s > c₂}`. -/
@[expose] noncomputable def stepR (m R₀ c₂ : ℝ) (s : ℝ) : ℝ := if s ≤ c₂ then m else R₀

theorem stepR_ge {m R₀ c₂ : ℝ} (h : m ≤ R₀) (s : ℝ) : m ≤ stepR m R₀ c₂ s := by
  unfold stepR; split_ifs <;> linarith

theorem abs_stepR_le (m R₀ c₂ s : ℝ) : |stepR m R₀ c₂ s| ≤ |m| + |R₀| := by
  unfold stepR; split_ifs <;> linarith [abs_nonneg m, abs_nonneg R₀]

theorem locBdd_stepR (m R₀ c₂ : ℝ) (Ω : Set ℝ) : LocBdd (stepR m R₀ c₂) Ω :=
  fun _ _ => ⟨|m| + |R₀|, Eventually.of_forall (abs_stepR_le m R₀ c₂)⟩

theorem liminf_stepR_le (m R₀ c₂ s₀ : ℝ) :
    liminf (stepR m R₀ c₂) (𝓝 s₀) ≤ stepR m R₀ c₂ s₀ :=
  liminf_le_of_frequently_le (frequently_iff.2 fun hU => ⟨s₀, mem_of_mem_nhds hU, le_rfl⟩)
    (isBoundedUnder_of_eventually_ge (a := -(|m| + |R₀|)) (Eventually.of_forall fun s =>
      (abs_le.1 (abs_stepR_le m R₀ c₂ s)).1))

theorem stepR_eq_hatR (a c₁ : ℝ) : stepR (1 - a) 1 c₁ = hatR a c₁ := rfl

variable {w : ℝ → ℝ → ℝ}

/-- **The upper rate is a sub-solution with a two-valued coefficient.** -/
theorem isSpeedSub_upperRate_step {D g k m R₀ c₂ : ℝ} {Ω : Set ℝ} (hD : 0 < D) (hg : 0 < g)
    (hk : 0 ≤ k) (hm : m ≤ g * k) (hΩ : IsOpen Ω)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    (hnear : ∀ t, 0 < t → ∀ x, g * w t x * (k - w t x) ≤
      deriv (fun s => w s x) t - D * deriv (deriv (w t)) x)
    (hfar : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
      w t x * (R₀ - η - g * w t x) ≤ deriv (fun s => w s x) t - D * deriv (deriv (w t)) x) :
    IsSpeedSub D (stepR m R₀ c₂) Ω (upperRate w) := by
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
  have hfin := rateFin_of_linear (D := D) (K := g) hD hg.le hw hwc hpos h1 hlin Ω
  refine isSpeedSub_upperRate hD hΩ hw hwc hpos h1 hfin ?_
  intro s₀ _ η hη
  have hL := liminf_stepR_le m R₀ c₂ s₀
  by_cases hsc : s₀ ≤ c₂
  · refine ⟨g, 1, 1, one_pos, fun t ht x _ => ?_⟩
    have ht0 : 0 < t := by linarith
    have hR : stepR m R₀ c₂ s₀ = m := by simp [stepR, hsc]
    have h0 := (hpos t ht0 x).le
    have h4 : liminf (stepR m R₀ c₂) (𝓝 s₀) - η - g * w t x ≤ g * (k - w t x) := by
      linarith
    have := mul_le_mul_of_nonneg_left h4 h0
    have := hnear t ht0 x
    nlinarith
  · push Not at hsc
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hfar ((s₀ - c₂) / 2) (by linarith) η hη)
    refine ⟨g, max T 1, (s₀ - c₂) / 2, by linarith, fun t ht x hx => ?_⟩
    have ht0 : 0 < t := by linarith [le_max_right T 1]
    have hR : stepR m R₀ c₂ s₀ = R₀ := by simp [stepR, not_le.2 hsc]
    have hx' : (c₂ + (s₀ - c₂) / 2) * t < x := by
      have := (abs_lt.1 hx).1
      nlinarith
    have h5 := hT t ((le_max_left _ _).trans ht) x hx'
    have h0 := (hpos t ht0 x).le
    have h4 : liminf (stepR m R₀ c₂) (𝓝 s₀) - η - g * w t x ≤ R₀ - η - g * w t x := by
      linarith
    have := mul_le_mul_of_nonneg_left h4 h0
    linarith

/-- **Zero rate gives a positive lower bound**: if `upperRate w ≤ 0` on `(c₀, c₃)`, then
`w ≥ k/2` eventually on every cone strictly inside `c₀t ≤ x ≤ c₃t`. -/
theorem goodLower_of_rate_zero {D g k c₀ c₃ : ℝ} (hD : 0 < D) (hg : 0 < g) (hk : 0 < k)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    (hnear : ∀ t, 0 < t → ∀ x, g * w t x * (k - w t x) ≤
      deriv (fun s => w s x) t - D * deriv (deriv (w t)) x)
    (hzero : ∀ s, c₀ < s → s < c₃ → upperRate w s ≤ 0) :
    GoodLower w (k / 2) c₀ c₃ := by
  intro α β hα hβ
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
  set α₁ := (c₀ + α) / 2 with hα₁
  set β₁ := (β + c₃) / 2 with hβ₁
  have hsmall := rate_small_of_upperRate_nonpos
    (rateFin_of_linear (D := D) (K := g) hD hg.le hw hwc hpos h1 hlin (Icc α₁ β₁))
    (fun s hs => hzero s (by linarith [hs.1]) (by linarith [hs.2]))
  obtain ⟨T, hT⟩ := ge_of_rate_small (D := D) (ρ := g) (k := k) (T₀ := 1) hD hg hw hwc hpos h1
    hsmall (fun t ht x _ _ => hnear t (by linarith) x) α β (by linarith) (by linarith)
    (k / 2) (by positivity)
  exact ⟨T, fun t ht x hx1 hx2 => by linarith [hT t ht x hx1 hx2]⟩

/-- **Zone lemma**: with the envelope `s²/(4D) − R₀` nonpositive at `c₂`, `w ≥ k/2` eventually
on every cone strictly inside `c₀t ≤ x ≤ c₂t`. -/
theorem goodLower_of_step {D g k m R₀ c₀ c₂ : ℝ} (hD : 0 < D) (hg : 0 < g) (hk : 0 < k)
    (hm0 : 0 < m) (hm : m ≤ g * k) (hmR : m ≤ R₀) (hc₀ : 0 ≤ c₀)
    (hc₂ : c₂ ^ 2 ≤ 4 * D * R₀)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < w t x) (h1 : ∀ t, 0 < t → ∀ x, w t x ≤ 1)
    (hnear : ∀ t, 0 < t → ∀ x, g * w t x * (k - w t x) ≤
      deriv (fun s => w s x) t - D * deriv (deriv (w t)) x)
    (hfar : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₂ + ε) * t < x →
      w t x * (R₀ - η - g * w t x) ≤ deriv (fun s => w s x) t - D * deriv (deriv (w t)) x) :
    GoodLower w (k / 2) c₀ c₂ := by
  refine goodLower_of_rate_zero hD hg hk hw hwc hpos h1 hnear fun s hs hsc => ?_
  have hsub := isSpeedSub_upperRate_step (m := m) (R₀ := R₀) (c₂ := c₂) (Ω := Ioi c₀) hD hg
    hk.le hm isOpen_Ioi hw hwc hpos h1 hnear hfar
  refine le_zero_of_isSpeedSub_zone hD hc₀ hm0 (locBdd_stepR m R₀ c₂ _) hsub
    (fun _ _ => Eventually.of_forall (stepR_ge hmR)) (fun s hs => ?_) (hs.trans hsc) hc₂ s hs
    (Or.inl hsc.le)
  exact nhdsWithin_le_nhds ((eventually_gt_nhds hs).mono fun t ht => by
    simp [stepR, not_le.2 ht])

/-! ### The Lotka–Volterra system -/

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

theorem tsupport_subset_of_hInfty (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀) :
    ∃ x₀, tsupport u₀ ⊆ Iic x₀ := by
  obtain ⟨-, -, -, -, ⟨θ₀, -, x₀, -, -, hz⟩, -, -⟩ := hH
  refine ⟨x₀, closure_minimal (fun x hx => ?_) isClosed_Iic⟩
  by_contra h
  exact hx (hz x (le_of_lt (not_le.1 h)))

theorem u₀_ne_zero_of_hInfty (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀) : u₀ ≠ 0 := by
  obtain ⟨-, -, -, -, ⟨θ₀, hθ₀, x₀, -, hl, -⟩, -, -⟩ := hH
  intro h
  have := (hl 0 le_rfl).1
  rw [h] at this
  simp at this
  linarith

/-- `u → 0` uniformly beyond `(2 + ε)t`. -/
theorem u_small_ahead (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x → u t x ≤ η := by
  intro ε hε η hη
  obtain ⟨x₁, hx₁⟩ := u_le_exp hd hr ha hb hH.2.1 hH.2.2.2.1 hsol (tsupport_subset_of_hInfty hH)
  filter_upwards [eventually_ge_atTop ((x₁ - Real.log η) / ε), eventually_ge_atTop 0]
    with t ht ht0 x hx
  refine (hx₁ t ht0 x).trans ?_
  rw [← Real.exp_log hη]
  refine Real.exp_le_exp.2 ?_
  rw [div_le_iff₀ hε] at ht
  nlinarith

/-- **`v` is bounded below on `(c₀t, 2t)`** when `dr ≥ 1`. -/
theorem goodLower_v (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hdr : 1 ≤ d * r) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ κ > (0 : ℝ), GoodLower v κ c₀ 2 := by
  have _ := ha1
  have hmem := lvClassical_mem_Icc hd hr ha0.le hb0.le hH.2.1 hH.2.2.2.1 hsol
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol
  have hpos := lvClassical_v_pos hd hr ha0.le hb0.le hH.2.1 hH.2.2.2.1 hsol hH.2.2.2.2.2.1
  have hsmall := u_small_ahead hd hr ha0.le hb0.le hH hsol
  refine ⟨(1 - b) / 2, by linarith, goodLower_of_step (D := d) (g := r) (k := 1 - b)
    (m := r * (1 - b)) (R₀ := r) hd hr (by linarith) (by nlinarith) le_rfl (by nlinarith)
    hc₀.le (by nlinarith) hV hsol.2.1 hpos (fun t ht x => (hmem t ht.le x).2.2) ?_ ?_⟩
  · intro t ht x
    rw [hVeq (t, x) ⟨ht, trivial⟩]
    have g0 := hmem t ht.le x
    have : 0 ≤ r * v t x := mul_nonneg hr.le g0.2.1
    have := mul_le_mul_of_nonneg_left g0.1.2 hb0.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro ε hε η hη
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
    simp only
    linarith

/-- The `u`-equation gives `u_t − u_xx ≥ u((1 − a) − u)`. -/
theorem u_near (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (hb0 : 0 ≤ b)
    (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ t, 0 < t → ∀ x, 1 * u t x * ((1 - a) - u t x) ≤
      deriv (fun s => u s x) t - 1 * deriv (deriv (u t)) x := by
  have hmem := lvClassical_mem_Icc hd hr ha0.le hb0 hH.2.1 hH.2.2.2.1 hsol
  obtain ⟨-, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  intro t ht x
  rw [hUeq (t, x) ⟨ht, trivial⟩]
  have g0 := hmem t ht.le x
  have := mul_le_mul_of_nonneg_left g0.2.2 ha0.le
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) g0.1.1

/-- The `u`-equation beyond `(2√(rd) + ε)t` when `rd ≥ 1`. -/
theorem u_far (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hdr : 1 ≤ d * r) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (d * r) + ε) * t < x →
      u t x * (1 - η - 1 * u t x) ≤ deriv (fun s => u s x) t - 1 * deriv (deriv (u t)) x := by
  have hmem := lvClassical_mem_Icc hd hr ha0.le hb0 hH.2.1 hH.2.2.2.1 hsol
  obtain ⟨-, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hrd : 2 ≤ 2 * Real.sqrt (r * d) := by
    have : 1 ≤ Real.sqrt (r * d) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [mul_comm r d])
    linarith
  have hext := extinction_ahead hd hr ha0.le hb0 hH.2.1 hH.2.2.2.1 hsol
    (tsupport_subset_of_hInfty hH) hH.2.2.2.2.2.2 hrd
  intro ε hε η hη
  filter_upwards [hext ε hε η hη, eventually_gt_atTop 0] with t ht ht0 x hx
  rw [mul_comm d r] at hx
  rw [hUeq (t, x) ⟨ht0, trivial⟩]
  have g0 := hmem t ht0.le x
  have hv := ht x hx
  rw [abs_of_nonneg g0.1.1, abs_of_nonneg g0.2.1] at hv
  have h2 : a * v t x ≤ η := by
    have := mul_le_mul_of_nonneg_right ha1.le g0.2.1
    linarith [g0.1.1]
  have h4 : 1 - η - 1 * u t x ≤ 1 - u t x - a * v t x := by linarith
  exact mul_le_mul_of_nonneg_left h4 g0.1.1

/-- **`u` is bounded below on `(c₀t, 2t)`** when `dr = 1`. -/
theorem goodLower_u_eq (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hdr : d * r = 1) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ κ > (0 : ℝ), GoodLower u κ c₀ 2 := by
  have hmem := lvClassical_mem_Icc hd hr ha0.le hb0.le hH.2.1 hH.2.2.2.1 hsol
  obtain ⟨hU, -, -, -⟩ := lvClassical_hasC21 hsol
  have hpos := lvClassical_u_pos hd hr ha0.le hb0.le hH.2.1 hH.2.2.2.1 hsol
    (u₀_ne_zero_of_hInfty hH)
  have hfar := u_far hd hr ha0 ha1 hb0.le hdr.ge hH hsol
  rw [hdr, Real.sqrt_one, mul_one] at hfar
  have _ := hb1
  exact ⟨(1 - a) / 2, by linarith, goodLower_of_step (D := 1) (g := 1) (k := 1 - a)
    (m := 1 - a) (R₀ := 1) one_pos one_pos (by linarith) (by linarith) (by linarith)
    (by linarith) hc₀.le (by norm_num) hU hsol.1 hpos (fun t ht x => (hmem t ht.le x).1.2)
    (u_near hd hr ha0 hb0.le hH hsol) hfar⟩

theorem cNlp_eq_sHatNlp {d r a : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) :
    LiuLiuLam.I.cNlp d r a = LiuLiuLam.III.sHatNlp a (2 * Real.sqrt (d * r)) := by
  have _ := mul_nonneg hd hr
  unfold LiuLiuLam.I.cNlp LiuLiuLam.III.sHatNlp
  have e : 2 * Real.sqrt (d * r) / 2 = Real.sqrt (d * r) := by ring
  have i : (2 * Real.sqrt (d * r) ≤ 2 * (Real.sqrt a + Real.sqrt (1 - a))) ↔
      (Real.sqrt (d * r) ≤ Real.sqrt a + Real.sqrt (1 - a)) := by
    constructor <;> intro h <;> linarith
  simp only [e, i]

/-- **`u` is bounded below on `(c₀t, c_nlp t)`** when `dr > 1`. -/
theorem goodLower_u_gt (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hdr : 1 < d * r) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ κ > (0 : ℝ), GoodLower u κ c₀ (LiuLiuLam.I.cNlp d r a) := by
  have hmem := lvClassical_mem_Icc hd hr ha0.le hb0.le hH.2.1 hH.2.2.2.1 hsol
  obtain ⟨hU, -, -, -⟩ := lvClassical_hasC21 hsol
  have hpos := lvClassical_u_pos hd hr ha0.le hb0.le hH.2.1 hH.2.2.2.1 hsol
    (u₀_ne_zero_of_hInfty hH)
  have h1 : ∀ t, 0 < t → ∀ x, u t x ≤ 1 := fun t ht x => (hmem t ht.le x).1.2
  have hnear := u_near hd hr ha0 hb0.le hH hsol
  have hfar := u_far hd hr ha0 ha1 hb0.le hdr.le hH hsol
  have hc₁ : 2 < 2 * Real.sqrt (d * r) := by
    have : 1 < Real.sqrt (d * r) := by rw [Real.lt_sqrt zero_le_one]; simpa using hdr
    linarith
  have _ := hb1
  have hsub := isSpeedSub_upperRate_step (m := 1 - a) (R₀ := 1) (Ω := Ioi c₀) one_pos one_pos
    (by linarith) (by linarith) isOpen_Ioi hU hsol.1 hpos h1 hnear hfar
  rw [stepR_eq_hatR] at hsub
  rw [cNlp_eq_sHatNlp hd.le hr.le]
  exact ⟨(1 - a) / 2, by linarith, goodLower_of_rate_zero one_pos one_pos (by linarith) hU hsol.1
    hpos h1 hnear (le_zero_of_isSpeedSub_hatR ha0 ha1 hc₁ hc₀ hsub)⟩

end LiuLiuLam.Internal.PartI

end
