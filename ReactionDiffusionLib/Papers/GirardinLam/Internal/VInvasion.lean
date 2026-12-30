/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.VTools
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVTranslates
import ReactionDiffusionLib.Papers.GirardinLam.Internal.T1LowerBound

/-!
# Invasion of the open space by `v` ahead of `u` (Prop 3.1(1), third limit)

Girardin–Lam (arXiv:1803.00454v5), Proposition 3.1(1): if `2√(rd) > 2`, then
`(u, v) → (0, 1)` uniformly on `(2 + ε)t < x < (2√(rd) − ε)t`. Route: `u ≤ e^{−(x − 2t − x₁)}`
(`u_le_exp`), so `u ≤ η` on `x ≥ 2t + X`; there `v` is a supersolution of
`w_t − d w_xx = r w(μ − w)`, `μ = 1 − bη`, and moving cosine bumps with speeds in
`[2 + ε/2, 2√(rd) − ε/2]` give `v ≥ κ` on the corresponding cone (`bumpV_le_rightHalf`,
`lvClassical_v_pos`). Convergence: limits of translates are entire solutions with `U ≡ 0`,
`V ≥ κ`, hence `V ≡ 1` by the library's logistic bounds (`Liouville.ge_of_logistic_super`,
`Liouville.le_of_logistic_sub`).

## Main statements

* `tendsto_zero_one_of_cone`, `v_invasion`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real Function ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Convergence to `(0, 1)`** on a cone where `u → 0` uniformly and `v ≥ κ > 0`. -/
theorem tendsto_zero_one_of_cone (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {κ α β T x₁ : ℝ} (hκ : 0 < κ)
    (hv : ∀ t, T ≤ t → ∀ x, α * t - x₁ ≤ x → x ≤ β * t - x₁ → κ ≤ v t x)
    (hu : ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, α * t - x₁ ≤ x → x ≤ β * t - x₁ → u t x ≤ η) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (α + ε) * t ≤ x → x ≤ (β - ε) * t →
      |u t x| + |v t x - 1| ≤ η := by
  intro ε hε η hη
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  by_contra hcon
  rw [not_eventually, frequently_atTop] at hcon
  have hex : ∀ n : ℕ, ∃ t x : ℝ, (n : ℝ) ≤ t ∧ (α + ε) * t ≤ x ∧ x ≤ (β - ε) * t ∧
      η < |u t x| + |v t x - 1| := by
    intro n
    obtain ⟨t, ht, hx⟩ := hcon n
    push Not at hx
    obtain ⟨x, h1, h2, h3⟩ := hx
    exact ⟨t, x, ht, h1, h2, h3⟩
  choose t x ht hx1 hx2 hbad using hex
  set s : ℕ → ℝ × ℝ := fun n => (t n, x n)
  have hs : Tendsto (fun n => (s n).1) atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, U, V, hUV, hU, hV⟩ := exists_entire_limit hd hr ha hb hu₀I hv₀I hsol hs
  have htφ : Tendsto (fun n => t (φ n)) atTop atTop := hs.comp hφ.tendsto_atTop
  have hev0 : ∀ p : ℝ × ℝ, ∀ᶠ n in atTop, 0 ≤ p.1 + t (φ n) :=
    fun p => htφ.eventually_ge_atTop (-p.1) |>.mono fun n hn => by linarith
  have hU0 : ∀ p, 0 ≤ U p := fun p =>
    ge_of_tendsto (hU p) ((hev0 p).mono fun n hn => (hmem _ hn _).1.1)
  have hV01 : ∀ p, 0 ≤ V p ∧ V p ≤ 1 := fun p =>
    ⟨ge_of_tendsto (hV p) ((hev0 p).mono fun n hn => (hmem _ hn _).2.1),
      le_of_tendsto (hV p) ((hev0 p).mono fun n hn => (hmem _ hn _).2.2)⟩
  -- points of the cone, eventually
  have hcone : ∀ p : ℝ × ℝ, ∀ᶠ n in atTop, T ≤ p.1 + t (φ n) ∧
      α * (p.1 + t (φ n)) - x₁ ≤ p.2 + x (φ n) ∧ p.2 + x (φ n) ≤ β * (p.1 + t (φ n)) - x₁ := by
    intro p
    have h1 := htφ.eventually_ge_atTop (T - p.1)
    have h2 := htφ.eventually_ge_atTop ((α * p.1 - x₁ - p.2) / ε)
    have h3 := htφ.eventually_ge_atTop ((p.2 + x₁ - β * p.1) / ε)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    have hx1' := hx1 (φ n)
    have hx2' := hx2 (φ n)
    have e2 : α * p.1 - x₁ - p.2 ≤ ε * t (φ n) := by
      rw [div_le_iff₀ hε] at hn2; linarith
    have e3 : p.2 + x₁ - β * p.1 ≤ ε * t (φ n) := by
      rw [div_le_iff₀ hε] at hn3; linarith
    refine ⟨by linarith, by nlinarith, by nlinarith⟩
  have hVκ : ∀ p, κ ≤ V p := fun p =>
    ge_of_tendsto (hV p) ((hcone p).mono fun n hn => hv _ hn.1 _ hn.2.1 hn.2.2)
  have hUz : ∀ p, U p = 0 := by
    intro p
    refine le_antisymm (le_of_forall_pos_le_add fun η' hη' => ?_) (hU0 p)
    rw [zero_add]
    have hu' := htφ.eventually (eventually_atTop.2 (eventually_atTop.1 (hu η' hη')))
    refine le_of_tendsto (hU p) ?_
    have hu'' : ∀ᶠ n in atTop, ∀ y, α * (p.1 + t (φ n)) - x₁ ≤ y →
        y ≤ β * (p.1 + t (φ n)) - x₁ → u (p.1 + t (φ n)) y ≤ η' := by
      have h := (hu η' hη')
      have h2 : Tendsto (fun n => p.1 + t (φ n)) atTop atTop :=
        tendsto_atTop_add_const_left _ p.1 htφ
      exact h2.eventually h
    filter_upwards [hu'', hcone p] with n h1 h2
    exact h1 _ h2.2.1 h2.2.2
  -- `V ≡ 1`
  obtain ⟨ut, uy, uyy, vt, vy, vyy, hUC, hVC, heU, heV⟩ := hUV
  have hV1 : ∀ p, V p = 1 := by
    intro p
    have hge := Liouville.ge_of_logistic_super (c := 0) (θ := 1) hd hr hκ hVC hVκ
      (fun q => by rw [heV q, hUz q]; ring_nf; linarith) p
    have hle := Liouville.le_of_logistic_sub (c := 0) (θ := 1) (M := 1) hd hr hVC
      (fun q => (hV01 q).2) (fun q => (hV01 q).1)
      (fun q => by rw [heV q, hUz q]; ring_nf; linarith) p
    rw [max_eq_left zero_le_one] at hle
    linarith
  have hlim : Tendsto (fun n => |u (t (φ n)) (x (φ n))| + |v (t (φ n)) (x (φ n)) - 1|) atTop
      (𝓝 (|U 0| + |V 0 - 1|)) := by
    have h1 := hU 0
    have h2 := hV 0
    simp only [Prod.fst_zero, Prod.snd_zero, zero_add] at h1 h2
    exact h1.abs.add (h2.sub_const 1).abs
  rw [hUz 0, hV1 0, abs_zero, sub_self, abs_zero, add_zero] at hlim
  have := ge_of_tendsto hlim (Eventually.of_forall fun n => (hbad (φ n)).le)
  linarith

/-- **Prop 3.1(1), third limit**: `(u, v) → (0, 1)` uniformly on `(2 + ε)t < x < (2√(rd) − ε)t`
(no hypothesis on `rd` is needed: the range is empty unless `2√(rd) > 2 + 2ε`). -/
theorem v_invasion (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hu₀supp : ∃ x₀, tsupport u₀ ⊆ Iic x₀)
    (hv₀ne : v₀ ≠ 0) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x →
      x < (2 * Real.sqrt (r * d) - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  intro ε hε η hη
  set S := 2 * Real.sqrt (r * d) with hS
  by_cases hεS : S - 2 ≤ 2 * ε
  · -- empty range
    filter_upwards [eventually_ge_atTop 0] with t ht x h1 h2
    exfalso
    have : (S - ε) * t ≤ (2 + ε) * t := mul_le_mul_of_nonneg_right (by linarith) ht
    linarith
  push Not at hεS
  have hmem := lvClassical_mem_Icc hd hr ha hb.le hu₀I hv₀I hsol
  have hvpos := lvClassical_v_pos hd hr ha hb.le hu₀I hv₀I hsol hv₀ne
  obtain ⟨x₁, hx₁⟩ := u_le_exp hd hr ha hb.le hu₀I hv₀I hsol hu₀supp
  -- speeds
  set cL := 2 + ε / 2 with hcL
  set cR := S - ε / 2 with hcR
  have hLR : cL < cR := by rw [hcL, hcR]; linarith
  have hcR0 : 0 < cR := by rw [hcR]; linarith
  have hcR2 : cR ^ 2 < 4 * d * r := by
    have hS2 : S ^ 2 = 4 * (r * d) := by rw [hS, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have : cR < S := by rw [hcR]; linarith
    nlinarith
  set μ := (1 + cR ^ 2 / (4 * d * r)) / 2 with hμ
  have hμ1 : μ < 1 := by
    have : cR ^ 2 / (4 * d * r) < 1 := by rw [div_lt_one (by positivity)]; exact hcR2
    rw [hμ]; linarith
  have hμc : cR ^ 2 / (4 * d * r) < μ := by
    have : cR ^ 2 / (4 * d * r) < 1 := by rw [div_lt_one (by positivity)]; exact hcR2
    rw [hμ]; linarith
  set η₀ := (1 - μ) / b with hη₀
  have hη₀0 : 0 < η₀ := div_pos (by linarith) hb
  set X := max 0 (x₁ + log (1 / η₀)) with hX
  have husmall : ∀ t, 0 ≤ t → ∀ x, 2 * t + X ≤ x → b * u t x ≤ 1 - μ := by
    intro t ht x hx
    have h1 := hx₁ t ht x
    have h2 : exp (-(x - 2 * t - x₁)) ≤ η₀ := by
      have h3 : log (1 / η₀) ≤ x - 2 * t - x₁ := by
        have := le_max_right 0 (x₁ + log (1 / η₀)); linarith
      calc exp (-(x - 2 * t - x₁)) ≤ exp (-(log (1 / η₀))) := exp_le_exp.2 (by linarith)
        _ = η₀ := by rw [exp_neg, exp_log (by positivity)]; field_simp
    have : u t x ≤ η₀ := h1.trans h2
    have := mul_le_mul_of_nonneg_left this hb.le
    rw [hη₀, mul_div_cancel₀ _ hb.ne'] at this
    exact this
  -- bump parameters
  set g₀ := r * μ - cR ^ 2 / (4 * d) with hg₀
  have hg₀0 : 0 < g₀ := by
    have h1 : cR ^ 2 / (4 * d) = r * (cR ^ 2 / (4 * d * r)) := by field_simp
    rw [hg₀, h1]
    have := mul_lt_mul_of_pos_left hμc hr
    linarith
  set ω := Real.sqrt (g₀ / (2 * d)) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by positivity)
  have hω2 : d * ω ^ 2 = g₀ / 2 := by
    rw [hω, Real.sq_sqrt (by positivity)]; field_simp
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (cR / (2 * d) * R) with hE
  have hE0 : 0 < E := exp_pos _
  set ℓ := 2 * 1 + X with hℓ
  set xs := ℓ + R with hxs
  have hc1 : ContinuousOn (fun x => v 1 x) (Icc (xs - R) (xs + R)) :=
    (hsol.2.1.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
      (fun x _ => ⟨zero_le_one, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hc1
  have hm0 : 0 < v 1 xm := hvpos 1 one_pos xm
  set εb := min (g₀ / 2 / (r * E)) (v 1 xm / E) with hεb
  have hεb0 : 0 < εb := lt_min (by positivity) (by positivity)
  have hεbE : r * (εb * E) ≤ g₀ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (g₀ / 2 / (r * E)) (v 1 xm / E))
      (show 0 ≤ r * E by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith [show εb * (r * E) = r * (εb * E) by ring]
  have hεbm : εb * E ≤ v 1 xm := by
    have := mul_le_mul_of_nonneg_right (min_le_right (g₀ / 2 / (r * E)) (v 1 xm / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  clear_value S cL cR μ η₀ X g₀ ω R E ℓ xs εb
  have hzone : ∀ t, 2 ≤ t → ∀ x, xs + cL * (t - 1) ≤ x → x ≤ xs + cR * (t - 1) →
      εb ≤ v t x := by
    intro t ht x hx1 hx2
    have ht1 : 0 < t - 1 := by linarith
    obtain ⟨c, hc⟩ : ∃ c, c = (x - xs) / (t - 1) := ⟨_, rfl⟩
    have hccL : cL ≤ c := by rw [hc, le_div_iff₀ ht1]; linarith
    have hccR : c ≤ cR := by rw [hc, div_le_iff₀ ht1]; linarith
    have hcL2 : (2 : ℝ) ≤ cL := by rw [hcL]; linarith
    have key := bumpV_le_rightHalf hd hr ha hb.le hu₀I hv₀I hsol (t₀ := 1) (μ := μ) (c := c)
      (c' := cR) (cl := 2) (ℓ := ℓ) (ε := εb) (ω := ω) (xs := xs) one_pos hεb0 hω0
      (by rw [abs_of_nonneg (by linarith)]; exact hccR) (by linarith) (by rw [hxs, hR])
      (by rw [← hR, ← hE, hω2]; rw [hg₀] at hεbE ⊢; linarith)
      (fun s hs y hy => husmall s (by linarith) y (by rw [hℓ] at hy; linarith))
      (fun y hy => by
        rw [← hR, ← hE]
        rw [abs_le] at hy
        exact hεbm.trans (hmin ⟨by linarith, by linarith⟩)) t (by linarith) x
    have e : x - xs - c * (t - 1) = 0 := by rw [hc]; field_simp; ring
    have hpi : 0 < π / (2 * ω) := by positivity
    have e1 : max (-(π / (2 * ω))) (min (x - xs - c * (t - 1)) (π / (2 * ω))) = 0 := by
      rw [e, min_eq_left hpi.le, max_eq_right (by linarith)]
    have e2 : cosBump d c εb ω 0 = εb := by simp [cosBump]
    rw [e1, e2] at key
    exact key
  -- the cone `(cL + ε/8) t ≤ x ≤ (cR − ε/8) t`
  set T := max 2 (8 * (|xs| + cR) / ε) with hT
  have hconeV : ∀ t, T ≤ t → ∀ x, (cL + ε / 8) * t - 0 ≤ x → x ≤ (cR - ε / 8) * t - 0 →
      εb ≤ v t x := by
    intro t ht x h1 h2
    have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
    have ht8 : 8 * (|xs| + cR) / ε ≤ t := (le_max_right _ _).trans ht
    rw [div_le_iff₀ hε] at ht8
    have hxs1 := le_abs_self xs
    have hxs2 := neg_abs_le xs
    refine hzone t ht2 x ?_ ?_
    · nlinarith
    · nlinarith
  have hconeU : ∀ η' > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (cL + ε / 8) * t - 0 ≤ x →
      x ≤ (cR - ε / 8) * t - 0 → u t x ≤ η' := by
    intro η' hη'
    have hexp : Tendsto (fun t : ℝ => exp (-(ε / 2 * t - x₁))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => ε / 2 * t - x₁) atTop atTop :=
        tendsto_atTop_add_const_right _ (-x₁) (tendsto_id.const_mul_atTop (by positivity))
      exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    filter_upwards [hexp.eventually (gt_mem_nhds hη'), eventually_ge_atTop 0] with t h ht x hx
      _
    have h1 := hx₁ t ht x
    have h2 : exp (-(x - 2 * t - x₁)) ≤ exp (-(ε / 2 * t - x₁)) := by
      apply exp_le_exp.2
      have e : (cL + ε / 8) * t - 0 = 2 * t + ε / 2 * t + ε / 8 * t := by rw [hcL]; ring
      have : 0 ≤ ε / 8 * t := by positivity
      linarith only [hx, e, this]
    linarith
  have hconv := tendsto_zero_one_of_cone hd hr ha hb.le hu₀I hv₀I hsol hεb0 hconeV hconeU
    (ε / 8) (by positivity) η hη
  filter_upwards [hconv, eventually_ge_atTop 0] with t h ht x hx1 hx2
  refine h x ?_ ?_
  · have e : (cL + ε / 8 + ε / 8) * t = (2 + ε) * t - ε / 4 * t := by rw [hcL]; ring
    have : 0 ≤ ε / 4 * t := by positivity
    linarith only [hx1, e, this]
  · have e : (cR - ε / 8 - ε / 8) * t = (S - ε) * t + ε / 4 * t := by rw [hcR]; ring
    have : 0 ≤ ε / 4 * t := by positivity
    linarith only [hx2, e, this]

end GirardinLam.Internal

end
