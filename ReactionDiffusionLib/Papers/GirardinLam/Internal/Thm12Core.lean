/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.SpeedUpSub
public import ReactionDiffusionLib.Papers.GirardinLam.FSpeed
public import ReactionDiffusionLib.Papers.GirardinLam.LambdaV
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Papers.GirardinLam.Internal.ExpBarriers
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVConeLimit
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVPositivity
import ReactionDiffusionLib.Papers.GirardinLam.Internal.FSpeedFacts
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Beta

/-!
# Theorem 1.2 (core): `f(c₂) ≤ c₁`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Theorem 1.2 and its proof (§3.1) through Proposition 1.4.

`thm1_2_core` (with `c₂ ≥ c_LLW` weakened to `c₂ ≥ 2√(1 − a)`): if
`c₂ = sup {c > 0 | (u, v) → (1, 0) uniformly on [0, ct]}`, `2√(1 − a) ≤ c₂ ≤ c₁`,
`2√(rd) ≤ c₁`, and one of the two conditions on `v` holds, then `f(c₂) ≤ c₁`.

Proof (by contradiction, `c₁ < f(c₂)`): `c₂ < 2`; choose `c ∈ (c₂, 2)` with `c₁ < f(c)` and
`c̃ ∈ (max(c₁, c), f(c))`; with `λ = λ(c)`, `k = (λ² + 1 − a)/2`, a small `δ` and
`ω² = 1 − δ + λ(c̃ − c) − c̃²/4 > 0` (this is `c̃ < f(c)`), the sub-solution of `SpeedUpSub`
(profile `χ̂` moving at speed `c`, sine bump moving at speed `c̃` ahead of the `v`-front)
lies below `u` on `{x ≥ st/2}` for some `s` in the set; the bump is placed where `av ≤ δ/2`
(barrier `v_le_exp` in case (1), the hypothesis in case (2)) and below `u(T, ·)` by positivity.
Then `u ≥ k/2` on `[0, (c − ε')t]`, so `(u, v) → (1, 0)` on `[0, (c + c₂)t/2]`
(`tendsto_one_zero_of_cone_lower`), against `c₂ = sup`. The case `c₂ = c₁` needs no separate
argument.

## Main statements

* `GirardinLam.Internal.thm1_2_core`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `u ≤ 0` when `u₀ = 0`. -/
theorem lvClassical_u_nonpos_of_zero (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (h0 : u₀ = 0) :
    ∀ t, 0 ≤ t → ∀ x, u t x ≤ 0 := by
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  intro t ht x
  have key := le_expBarrier (D := 1) (ρ := 1) (lam := 1) (c := 2) (A := 0) (K := a)
    one_pos zero_le_one le_rfl (by norm_num) hU hsol.1
    (e := fun p => a * v p.1 p.2)
    (fun p hp => by
      rw [hUeq p hp]; change _ = 1 * u p.1 p.2 * (1 - u p.1 p.2 - a * v p.1 p.2); ring)
    (fun p hp => by
      have h1 := hmem p.1 (le_of_lt hp.1) p.2
      exact ⟨mul_nonneg ha h1.2.1, by nlinarith [h1.2.2]⟩)
    (fun p hp => ⟨(hmem p.1 hp p.2).1.1, (hmem p.1 hp p.2).1.2⟩)
    (fun y => by
      change u 0 y ≤ _
      rw [(hsol.2.2.2.2.2.1 y).1, h0]
      simp) t ht x
  simpa using key

theorem eventually_mul_exp_le {A lm B ε : ℝ} (hlm : 0 < lm) (hε : 0 < ε) :
    ∀ᶠ D in atTop, A * exp (-(lm * (D + B))) ≤ ε := by
  have h1 : Tendsto (fun D : ℝ => lm * (D + B)) atTop atTop :=
    (tendsto_atTop_add_const_right _ B tendsto_id).const_mul_atTop hlm
  have h2 := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul A
  rw [mul_zero] at h2
  exact (h2.eventually (gt_mem_nhds hε)).mono fun D hD => hD.le

/-- The set of `Theorem 1.2`'s spreading speeds. -/
@[expose] def spreadSet (u v : ℝ → ℝ → ℝ) : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x ≤ c * t →
    |u t x - 1| + |v t x| ≤ η}

/-- Choice of the speeds and exponents for `thm1_2_core`. -/
theorem exists_speedUp_params (ha₀ : 0 < a) (ha₁ : a < 1) {c₁ c₂ : ℝ}
    (hc₂ : 2 * Real.sqrt (1 - a) ≤ c₂) (hc₂₁ : c₂ ≤ c₁) (hcon : c₁ < fSpeed a c₂) :
    ∃ c ct lm k δ ω : ℝ, c₂ < c ∧ c₁ < ct ∧ c < ct ∧ 0 < lm ∧
      lm ^ 2 - c * lm + (1 - a) = 0 ∧ lm ^ 2 < k ∧ k < 1 - a ∧ 0 < δ ∧ δ ≤ k / 2 ∧ 0 < ω ∧
      ω ^ 2 = 1 - δ + lm * (ct - c) - ct ^ 2 / 4 := by
  have hsa : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hsa1 : Real.sqrt (1 - a) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have hc₂0 : 0 < c₂ := by linarith
  have hanti := fSpeed_strictAntiOn ha₁
  -- `c₂ < 2`
  have hc₂2 : c₂ < 2 := by
    by_contra h2; push Not at h2
    have h := hanti.antitoneOn (Set.mem_Ici.2 (show 2 * Real.sqrt (1 - a) ≤ 2 by linarith))
      (Set.mem_Ici.2 hc₂) h2
    rw [fSpeed_two ha₀.le] at h
    linarith
  -- the speeds `c`, `c̃`
  obtain ⟨c, hc₂c, hc2, hfc⟩ : ∃ c, c₂ < c ∧ c < 2 ∧ c₁ < fSpeed a c := by
    have hfcont : ContinuousAt (fSpeed a) c₂ := by unfold fSpeed; fun_prop
    have h1 : ∀ᶠ c in 𝓝 c₂, c₁ < fSpeed a c := hfcont.eventually (lt_mem_nhds hcon)
    have h2 : ∀ᶠ c in 𝓝 c₂, c < 2 := gt_mem_nhds hc₂2
    have h3 : ∀ᶠ c in 𝓝[>] c₂, c₁ < fSpeed a c ∧ c < 2 := nhdsWithin_le_nhds (h1.and h2)
    have h4 : ∀ᶠ c in 𝓝[>] c₂, c₂ < c := self_mem_nhdsWithin
    obtain ⟨c, ⟨h1c, h2c⟩, h3c⟩ := (h3.and h4).exists
    exact ⟨c, h3c, h2c, h1c⟩
  have hca : 2 * Real.sqrt (1 - a) < c := by linarith
  have hc0 : 0 < c := by linarith
  have hcf : c < fSpeed a c := by
    have h := hanti (Set.mem_Ici.2 hca.le)
      (Set.mem_Ici.2 (show 2 * Real.sqrt (1 - a) ≤ 2 by linarith)) hc2
    rw [fSpeed_two ha₀.le] at h
    linarith
  set ct := (max c₁ c + fSpeed a c) / 2 with hct
  have hctc₁ : c₁ < ct := by rw [hct]; linarith [le_max_left c₁ c, max_lt hfc hcf]
  have hctc : c < ct := by rw [hct]; linarith [le_max_right c₁ c, max_lt hfc hcf]
  have hctf : ct < fSpeed a c := by rw [hct]; linarith [max_lt hfc hcf]
  -- the exponents
  set lm := lambdaU a c with hlm
  have hc4 : 4 * (1 - a) ≤ c ^ 2 := by
    have : (2 * Real.sqrt (1 - a)) ^ 2 = 4 * (1 - a) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
    nlinarith
  have hchar : lm ^ 2 - c * lm + (1 - a) = 0 := lambdaU_char hc4
  have hlm0 : 0 < lm := lambdaU_pos ha₁ hc0
  have hlmsq : lm ^ 2 < 1 - a := by
    have hD : 0 < c ^ 2 - 4 * (1 - a) := by
      have : (2 * Real.sqrt (1 - a)) ^ 2 = 4 * (1 - a) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      nlinarith
    have hs := Real.sqrt_pos.2 hD
    have e : c - 2 * lm = Real.sqrt (c ^ 2 - 4 * (1 - a)) := by rw [hlm, lambdaU]; ring
    have : 0 < lm * (c - 2 * lm) := mul_pos hlm0 (by linarith)
    nlinarith
  set k := (lm ^ 2 + (1 - a)) / 2 with hk
  have hk1 : lm ^ 2 < k := by rw [hk]; linarith
  have hk2 : k < 1 - a := by rw [hk]; linarith
  have hk0 : 0 < k := lt_of_le_of_lt (sq_nonneg lm) hk1
  set g := 1 + lm * (ct - c) - ct ^ 2 / 4 with hg
  have hg0 : 0 < g := by
    have hf := fSpeed_eq_lambdaU a c
    rw [← hlm] at hf
    have h1 : 0 ≤ ct - 2 * lm := by
      have := lambdaU_le_half a c; rw [← hlm] at this; linarith
    have h2 : ct - 2 * lm < 2 * Real.sqrt a := by linarith
    have hsa' : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀.le
    have h3 : (ct - 2 * lm) ^ 2 < 4 * a := by
      have := mul_lt_mul'' h2 h2 h1 h1
      nlinarith
    have e : 4 * g = 4 * a - (ct - 2 * lm) ^ 2 := by rw [hg]; linear_combination 4 * hchar
    linarith
  set δ := min (g / 2) (k / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδg : δ ≤ g / 2 := min_le_left _ _
  have hδk : δ ≤ k / 2 := min_le_right _ _
  set ω := Real.sqrt (g - δ) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by linarith)
  have hωeq : ω ^ 2 = 1 - δ + lm * (ct - c) - ct ^ 2 / 4 := by
    rw [hω, Real.sq_sqrt (by linarith), hg]; ring
  exact ⟨c, ct, lm, k, δ, ω, hc₂c, hctc₁, hctc, hlm0, hchar, hk1, hk2, hδ0, hδk, hω0, hωeq⟩

/-- Smallness of `v` ahead of a line of speed `ĉ < c̃`, in both cases of Theorem 1.2. -/
theorem exists_v_small (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb0 : 0 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c₁ ct δ : ℝ}
    (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) (hctc₁ : c₁ < ct) (hδ0 : 0 < δ)
    (hv : (∃ M : ℝ, ∀ x, |v 0 x * Real.exp (lambdaV d r c₁ * x)| ≤ M) ∨
      ∀ c' > c₁, ∃ c : ℝ, (0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t ≤ x →
        |v t x| ≤ η) ∧ c < c') :
    ∃ ĉ C T₀ : ℝ, ĉ < ct ∧ ∀ t, T₀ ≤ t → ∀ x, ĉ * t + C ≤ x → a * v t x ≤ δ / 2 := by
  rcases hv with ⟨Mv, hMv⟩ | hv2
  · have hc₁0 : 0 < c₁ :=
      lt_of_lt_of_le (by have := Real.sqrt_pos.2 (mul_pos hr hd); linarith) hc₁
    have hl0 : 0 < lambdaV d r c₁ := lambdaV_pos hd hr hc₁0
    have hvexp := v_le_exp hd hr ha₀.le hb0.le hu₀I hv₀I hsol hc₁ (M := Mv)
      (fun x => by rw [← (hsol.2.2.2.2.2.1 x).2]; exact hMv x)
    obtain ⟨C, hC⟩ := eventually_atTop.1 (eventually_mul_exp_le (A := a * Mv) (B := 0)
      hl0 (show 0 < δ / 2 by positivity))
    refine ⟨c₁, C, 0, hctc₁, fun t ht x hx => ?_⟩
    have h1 := hvexp t ht x
    have h2 := hC (x - c₁ * t) (by linarith)
    rw [add_zero] at h2
    calc a * v t x ≤ a * (Mv * exp (-(lambdaV d r c₁ * (x - c₁ * t)))) :=
          mul_le_mul_of_nonneg_left h1 ha₀.le
      _ = a * Mv * exp (-(lambdaV d r c₁ * (x - c₁ * t))) := by ring
      _ ≤ δ / 2 := h2
  · obtain ⟨cv, ⟨-, hcv⟩, hcvct⟩ := hv2 ct hctc₁
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hcv (δ / (2 * a)) (by positivity))
    refine ⟨cv, 0, T₀, hcvct, fun t ht x hx => ?_⟩
    have h1 := hT₀ t ht x (by linarith)
    have h2 : v t x ≤ δ / (2 * a) := (le_abs_self _).trans h1
    calc a * v t x ≤ a * (δ / (2 * a)) := mul_le_mul_of_nonneg_left h2 ha₀.le
      _ = δ / 2 := by field_simp

/-- The order at the initial time `T` (in `thm1_2_core`). -/
theorem speedUpSub_init_le {k lm c ct ω M T P Q s m : ℝ} {w : ℝ → ℝ} (hω0 : 0 < ω)
    (hlm0 : 0 < lm) (hk1 : lm ^ 2 < k) (hM0 : 0 ≤ M) (hMk : M ≤ k) (hρ : 0 ≤ lm * (ct - c))
    (hct0 : 0 ≤ ct) (hT0 : 0 < T) (hs0 : 0 < s) (hMm : M ≤ m)
    (hχm : hatChi k lm (s * T - Q) ≤ m)
    (hku : ∀ x, 0 ≤ x → x ≤ s * T → k ≤ w x)
    (hmu : ∀ x, s * T ≤ x → x ≤ P + π / ω → m ≤ w x) (hw0 : ∀ x, 0 ≤ w x) :
    ∀ x, s / 2 * T ≤ x → speedUpSub k lm c ct ω M T P Q (T, x) ≤ w x := by
  obtain ⟨-, -, hrng, hχanti, -⟩ := hatChi_facts hlm0 hk1
  intro x hx
  have hτ : suTau T (T, x) = 0 := by simp [suTau]
  have hyx : suY ct T P (T, x) = x - P := by simp [suY, hτ]
  have hsT : 0 ≤ s / 2 * T := mul_nonneg (by linarith) hT0.le
  by_cases hx1 : x ≤ s * T
  · have hk := hku x (by linarith) hx1
    refine (speedUpSub_le_max _ _ _ _ _ _ _ _ _ _).trans (max_le ?_ ?_)
    · exact (hrng _).2.le.trans hk
    · exact (suZ_le hM0 hω0 hρ hct0 _).trans (hMk.trans hk)
  · push Not at hx1
    by_cases hx2 : x ≤ P + π / ω
    · have hmx := hmu x hx1.le hx2
      refine (speedUpSub_le_max _ _ _ _ _ _ _ _ _ _).trans (max_le ?_ ?_)
      · simp only [hτ, mul_zero, sub_zero]
        exact ((hχanti.antitone (show s * T - Q ≤ x - Q by linarith)).trans hχm).trans hmx
      · exact (suZ_le hM0 hω0 hρ hct0 _).trans (hMm.trans hmx)
    · push Not at hx2
      rw [speedUpSub_of_ge hω0 (by rw [hyx]; linarith)]
      exact hw0 x

/-- The order on the boundary `x = st/2`. -/
theorem speedUpSub_bdry_le {k lm c ct ω M T P Q s t : ℝ} {w : ℝ} (hω0 : 0 < ω)
    (hlm0 : 0 < lm) (hk1 : lm ^ 2 < k) (hsct : s / 2 ≤ ct) (hP2 : s / 2 * T + 1 ≤ P)
    (ht : T ≤ t) (hkw : k ≤ w) :
    speedUpSub k lm c ct ω M T P Q (t, s / 2 * t) ≤ w := by
  obtain ⟨-, -, hrng, -⟩ := hatChi_facts hlm0 hk1
  have hτ : suTau T (t, s / 2 * t) = t - T := suTau_of_le ht
  have hy : suY ct T P (t, s / 2 * t) < 0 := by
    have e : suY ct T P (t, s / 2 * t) = (s / 2 - ct) * (t - T) + (s / 2 * T - P) := by
      simp only [suY, hτ]; ring
    rw [e]
    have : (s / 2 - ct) * (t - T) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  rw [speedUpSub_of_neg hω0 hlm0 hk1 hy]
  exact (hrng _).2.le.trans hkw

/-- The interface, from the upper tail of `χ̂` (prefactor variant). -/
theorem speedUpInterface_of_tail {k lm c ct ω P D₀ K₁ ξ₀ : ℝ} (hK₁ : 0 < K₁) (hctc : c ≤ ct)
    (htail : ∀ ξ, ξ₀ ≤ ξ → hatChi k lm ξ ≤ K₁ * exp (-(lm * ξ)))
    (hD : ξ₀ ≤ D₀ + π / (2 * ω)) :
    SpeedUpInterface k lm c ct ω (2 * K₁ / exp (-(ct / 2 * (π / (2 * ω)))) *
      exp (-(lm * (D₀ + π / (2 * ω))))) P (P - D₀) := by
  intro s' hs'
  have harg : ξ₀ ≤ (ct - c) * s' + P - (P - D₀) + π / (2 * ω) := by
    have : 0 ≤ (ct - c) * s' := mul_nonneg (by linarith) hs'
    linarith
  have h1 := htail _ harg
  have e1 : K₁ * exp (-(lm * ((ct - c) * s' + P - (P - D₀) + π / (2 * ω)))) =
      K₁ * exp (-(lm * (D₀ + π / (2 * ω)))) * exp (-(lm * (ct - c) * s')) := by
    rw [mul_assoc, ← exp_add]; ring_nf
  have e2 : 2 * K₁ / exp (-(ct / 2 * (π / (2 * ω)))) * exp (-(lm * (D₀ + π / (2 * ω)))) *
      exp (-(lm * (ct - c) * s')) * exp (-(ct / 2 * (π / (2 * ω)))) =
      2 * (K₁ * exp (-(lm * (D₀ + π / (2 * ω)))) * exp (-(lm * (ct - c) * s'))) := by
    field_simp
  rw [e2]
  have : 0 < K₁ * exp (-(lm * (D₀ + π / (2 * ω)))) * exp (-(lm * (ct - c) * s')) := by
    positivity
  linarith

/-- **The comparison of Theorem 1.2**: `u` lies above the sub-solution on `{x ≥ st/2}`. -/
theorem exists_speedUpSub_le (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb0 : 0 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c ct lm k δ ω ĉ C T₀ s TS : ℝ}
    (hctc : c < ct) (hlm0 : 0 < lm) (hchar : lm ^ 2 - c * lm + (1 - a) = 0)
    (hk1 : lm ^ 2 < k) (hk2 : k < 1 - a) (hδ0 : 0 < δ) (hδk : δ ≤ k / 2) (hω0 : 0 < ω)
    (hωeq : ω ^ 2 = 1 - δ + lm * (ct - c) - ct ^ 2 / 4) (hĉ : ĉ < ct)
    (hvs : ∀ t, T₀ ≤ t → ∀ x, ĉ * t + C ≤ x → a * v t x ≤ δ / 2) (hs0 : 0 < s)
    (hsct : s / 2 ≤ ct) (huk : ∀ t, TS ≤ t → ∀ x, 0 ≤ x → x ≤ s * t → k ≤ u t x)
    (hupos : ∀ t, 0 < t → ∀ x, 0 < u t x) :
    ∃ T M P Q : ℝ, 0 < T ∧ TS ≤ T ∧ 0 ≤ P ∧ ∀ t, T ≤ t → ∀ x, s / 2 * t ≤ x →
      speedUpSub k lm c ct ω M T P Q (t, x) ≤ u t x := by
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb0.le hu₀I hv₀I hsol
  set T := max (max TS T₀) 1 with hT
  have hT1 : 1 ≤ T := le_max_right _ _
  have hTS' : TS ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT₀' : T₀ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT0 : 0 < T := by linarith
  clear_value T
  set P := max (max (ĉ * T + C) (s / 2 * T + 1)) (s * T) with hP
  have hP1 : ĉ * T + C ≤ P := (le_max_left _ _).trans (le_max_left _ _)
  have hP2 : s / 2 * T + 1 ≤ P := (le_max_right _ _).trans (le_max_left _ _)
  have hP3 : s * T ≤ P := le_max_right _ _
  clear_value P
  have hP0 : 0 ≤ P := le_trans (mul_nonneg hs0.le hT0.le) hP3
  have hvb : ∀ t, T ≤ t → ∀ x, ct * (t - T) + P ≤ x → a * v t x ≤ δ / 2 := by
    intro t ht x hx
    refine hvs t (hT₀'.trans ht) x ?_
    have : ĉ * (t - T) ≤ ct * (t - T) := mul_le_mul_of_nonneg_right hĉ.le (by linarith)
    linarith
  -- the minimum of `u(T, ·)` on `[sT, P + π/ω]`
  have hucont : Continuous fun x => u T x := by
    have h1 : ContinuousOn (fun x => Function.uncurry u (T, x)) univ :=
      hsol.1.comp (by fun_prop) fun x _ => ⟨hT0.le, trivial⟩
    exact continuousOn_univ.1 h1
  have hπω : 0 < π / ω := div_pos pi_pos hω0
  obtain ⟨xm, -, hxmin⟩ := (isCompact_Icc (a := s * T) (b := P + π / ω)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hucont.continuousOn
  have hm0 : 0 < u T xm := hupos T hT0 xm
  -- the profile and the shift `D₀`
  obtain ⟨-, -, -, -, -, -, k₁, K₁, ξ₀, -, hK₁, htail⟩ := hatChi_facts hlm0 hk1
  set G₁ := exp (-(ct / 2 * (π / (2 * ω)))) with hG₁
  obtain ⟨D₀, ⟨hD1, hD2⟩, hD3, hD4, hD5⟩ := (((eventually_ge_atTop (ξ₀ - π / (2 * ω))).and
    (eventually_ge_atTop (ξ₀ - s * T + P))).and ((eventually_mul_exp_le (A := 2 * K₁ / G₁)
      (B := π / (2 * ω)) hlm0 (show 0 < δ / 2 by positivity)).and
      ((eventually_mul_exp_le (A := 2 * K₁ / G₁) (B := π / (2 * ω)) hlm0 hm0).and
        (eventually_mul_exp_le (A := K₁) (B := s * T - P) hlm0 hm0)))).exists
  set M := 2 * K₁ / G₁ * exp (-(lm * (D₀ + π / (2 * ω)))) with hM
  have hM0 : 0 ≤ M := by positivity
  have hint := speedUpInterface_of_tail (c := c) (P := P) hK₁ hctc.le
    (fun ξ hξ => (htail ξ hξ).2) (show ξ₀ ≤ D₀ + π / (2 * ω) by linarith)
  have hρ : 0 ≤ lm * (ct - c) := mul_nonneg hlm0.le (by linarith)
  have hc0 : 0 < c := by
    have : c * lm = lm ^ 2 + (1 - a) := by linarith
    have h1 : 0 < lm ^ 2 + (1 - a) := by nlinarith
    by_contra hcon; push Not at hcon; nlinarith
  have hct0 : 0 ≤ ct := by linarith
  refine ⟨T, M, P, P - D₀, hT0, hTS', hP0, ?_⟩
  refine lvClassical_ge_speedUpSub hd hr ha₀.le hb0.le hu₀I hv₀I hsol (δ := δ)
    (ℓ := fun t => s / 2 * t) (by fun_prop) hT0.le hlm0 hk1 hk2.le hchar hctc.le hω0 hωeq hM0
    hD3 hvb hint ?_ ?_
  · exact speedUpSub_init_le hω0 hlm0 hk1 hM0 (by linarith) hρ hct0 hT0 hs0 hD4
      (by
        obtain ⟨-, -, -, hχanti, -⟩ := hatChi_facts hlm0 hk1
        have e : s * T - (P - D₀) = D₀ + (s * T - P) := by ring
        rw [e]
        exact ((htail _ (by linarith)).2).trans hD5)
      (fun x hx0 hx => huk T hTS' x hx0 hx) (fun x h1 h2 => hxmin ⟨h1, h2⟩)
      (fun x => (hmem T hT0.le x).1.1)
  · intro t ht
    exact speedUpSub_bdry_le hω0 hlm0 hk1 hsct hP2 ht (huk t (hTS'.trans ht) _
      (mul_nonneg (by linarith) (by linarith)) (by nlinarith))

/-- From the comparison: `u ≥ k/2` on `[0, (c − ε)t]` for large `t`. -/
theorem speedUp_lower {k lm c ct ω M T P Q s TS ε : ℝ} (hω0 : 0 < ω) (hlm0 : 0 < lm)
    (hk1 : lm ^ 2 < k) (hT0 : 0 < T) (hP0 : 0 ≤ P) (hε : 0 < ε)
    (hεc : c - ε < ct) (hTS : TS ≤ T)
    (huk : ∀ t, TS ≤ t → ∀ x, 0 ≤ x → x ≤ s * t → k ≤ u t x)
    (hsub : ∀ t, T ≤ t → ∀ x, s / 2 * t ≤ x → speedUpSub k lm c ct ω M T P Q (t, x) ≤ u t x) :
    ∃ T₂, ∀ t, T₂ ≤ t → ∀ x, 0 * t - 0 ≤ x → x ≤ (c - ε) * t - 0 → k / 2 ≤ u t x := by
  obtain ⟨-, -, hrng, hχanti, hχbot, -⟩ := hatChi_facts hlm0 hk1
  have hk0 : 0 < k := lt_of_le_of_lt (sq_nonneg lm) hk1
  obtain ⟨Ξ₁, hΞ₁⟩ : ∃ Ξ₁, ∀ ξ, ξ ≤ Ξ₁ → k / 2 ≤ hatChi k lm ξ := by
    have := hχbot.eventually (lt_mem_nhds (show k / 2 < k by linarith))
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  have hd1 : 0 < ct - (c - ε) := by linarith
  refine ⟨max (max T ((ct * T + 1) / (ct - (c - ε)))) ((c * T - Q - Ξ₁) / ε),
    fun t ht x hx0 hx => ?_⟩
  simp only [zero_mul, sub_zero] at hx0 hx
  have htT : T ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have hta : (ct * T + 1) / (ct - (c - ε)) ≤ t :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htb : (c * T - Q - Ξ₁) / ε ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  by_cases hxs : x ≤ s / 2 * t
  · have := huk t (hTS.trans htT) x hx0 (by nlinarith)
    linarith
  · push Not at hxs
    have hτ : suTau T (t, x) = t - T := suTau_of_le htT
    have hy : suY ct T P (t, x) < 0 := by
      have e : suY ct T P (t, x) = x - ct * (t - T) - P := by simp only [suY, hτ]
      rw [e]
      have h1 : ct * T + 1 ≤ t * (ct - (c - ε)) := by
        rw [div_le_iff₀ hd1] at hta; linarith
      nlinarith
    have h1 := hsub t htT x hxs.le
    rw [speedUpSub_of_neg hω0 hlm0 hk1 hy, hτ] at h1
    have h2 : x - c * (t - T) - Q ≤ Ξ₁ := by
      have : c * T - Q - Ξ₁ ≤ t * ε := by
        rw [div_le_iff₀ hε] at htb; linarith
      nlinarith
    linarith [hΞ₁ _ h2]

/-- The speed set is downward closed. -/
theorem spreadSet_mono {c c' : ℝ} (hc : c' ∈ spreadSet u v) (h0 : 0 < c) (hcc : c ≤ c') :
    c ∈ spreadSet u v := by
  refine ⟨h0, fun η hη => ?_⟩
  filter_upwards [hc.2 η hη, eventually_ge_atTop 0] with t h ht x hx0 hx
  exact h x hx0 (hx.trans (mul_le_mul_of_nonneg_right hcc ht))

/-- **Theorem 1.2, core** (`c₂ ≥ 2√(1 − a)` instead of `c₂ ≥ c_LLW`). -/
theorem thm1_2_core (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    {c₁ c₂ : ℝ} (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) (hc₂ : 2 * Real.sqrt (1 - a) ≤ c₂)
    (hc₂₁ : c₂ ≤ c₁) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hspeed : IsLUB (spreadSet u v) c₂)
    (hv : (∃ M : ℝ, ∀ x, |v 0 x * Real.exp (lambdaV d r c₁ * x)| ≤ M) ∨
      ∀ c' > c₁, ∃ c : ℝ, (0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c * t ≤ x →
        |v t x| ≤ η) ∧ c < c') :
    fSpeed a c₂ ≤ c₁ := by
  by_contra hcon
  push Not at hcon
  have hb0 : 0 < b := by linarith
  have hsa : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hc₂0 : 0 < c₂ := by linarith
  obtain ⟨c, ct, lm, k, δ, ω, hc₂c, hctc₁, hctc, hlm0, hchar, hk1, hk2, hδ0, hδk, hω0, hωeq⟩ :=
    exists_speedUp_params ha₀ ha₁ hc₂ hc₂₁ hcon
  obtain ⟨ĉ, C, T₀, hĉ, hvs⟩ :=
    exists_v_small hd hr ha₀ hb0 hu₀I hv₀I hsol hc₁ hctc₁ hδ0 hv
  obtain ⟨s, ⟨hs0, hsconv⟩, hs2, hsc₂⟩ := hspeed.exists_between (show c₂ / 2 < c₂ by linarith)
  obtain ⟨TS, hTS⟩ := eventually_atTop.1 (hsconv (1 - k) (by linarith))
  have huk : ∀ t, TS ≤ t → ∀ x, 0 ≤ x → x ≤ s * t → k ≤ u t x := by
    intro t ht x hx0 hx
    have h := hTS t ht x hx0 hx
    have := neg_abs_le (u t x - 1)
    have := abs_nonneg (v t x)
    linarith
  have hu₀ne : u₀ ≠ 0 := by
    intro h0
    have h1 := lvClassical_u_nonpos_of_zero hd hr ha₀.le hb0.le hu₀I hv₀I hsol h0
    have h2 := huk (max TS 0) (le_max_left _ _) 0 le_rfl
      (mul_nonneg hs0.le (le_max_right _ _))
    have hk0 : 0 < k := lt_of_le_of_lt (sq_nonneg lm) hk1
    linarith [h1 (max TS 0) (le_max_right _ _) 0]
  have hupos := lvClassical_u_pos hd hr ha₀.le hb0.le hu₀I hv₀I hsol hu₀ne
  obtain ⟨T, M, P, Q, hT0, hTS', hP0, hsub⟩ := exists_speedUpSub_le hd hr ha₀ hb0 hu₀I hv₀I
    hsol hctc hlm0 hchar hk1 hk2 hδ0 hδk hω0 hωeq hĉ hvs hs0 (by linarith) huk hupos
  set ε' := (c - c₂) / 4 with hε'
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  obtain ⟨T₂, hlow⟩ := speedUp_lower (ε := ε') hω0 hlm0 hk1 hT0 hP0 hε'0 (by linarith)
    hTS' huk hsub
  have hk0 : 0 < k := lt_of_le_of_lt (sq_nonneg lm) hk1
  have hconv := tendsto_one_zero_of_cone_lower hd hr ha₀ ha₁ hb hu₀I hv₀I hsol
    (show 0 < k / 2 by positivity) hlow
  have hmemS : c - 2 * ε' ∈ spreadSet u v := by
    refine ⟨by rw [hε']; linarith, fun η hη => ?_⟩
    have hε0 : 0 < min s ε' := lt_min hs0 hε'0
    filter_upwards [hconv (min s ε') hε0 η hη, hsconv η hη, eventually_ge_atTop 0] with t h1 h2
      ht x hx0 hx
    by_cases hxs : x ≤ s * t
    · exact h2 x hx0 hxs
    · push Not at hxs
      refine h1 x ?_ ?_
      · have : min s ε' * t ≤ s * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht
        linarith
      · have : min s ε' * t ≤ ε' * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht
        have e : (c - ε' - min s ε') * t = c * t - ε' * t - min s ε' * t := by ring
        have e2 : (c - 2 * ε') * t = c * t - ε' * t - ε' * t := by ring
        rw [e]; rw [e2] at hx; linarith
  have := hspeed.1 hmemS
  rw [hε'] at this
  linarith

end GirardinLam.Internal

end
