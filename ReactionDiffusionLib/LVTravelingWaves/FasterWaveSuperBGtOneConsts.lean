/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSuperBGtOne
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A supersolution for the construction of faster waves, case `b > 1`: the constants

`exists_fasterWave_kinkSuper_of_one_lt` chooses, in this order, the constants `ν, ν', K`, the points
`ξ₁` (right region) and `x_L` (left region), the slopes `m₁, m₂` on `[x_L, ξ₁]`, then `η`, the
gluing points `x_u, x_w`, and finally `β₀`. It returns the supersolution
`(Ū, W̄) = (min(1, U₀ + ηζ), min(1, W₀ + ηϑ))`, which does not depend on `β ∈ [b, β₀]`.

The hypotheses on the given wave `(U₀, W₀)` at speed `c₀ < c` are the profile equations, strict
monotonicity, the limits, and the Riccati and decay bounds of `LVWaveSpeedTailBounds`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

theorem antitone_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, f' x ≤ 0) : Antitone f :=
  antitone_of_deriv_nonpos (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv ▸ h x)

theorem continuous_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) :
    Continuous f :=
  continuous_iff_continuousAt.2 fun x => (hf x).continuousAt

/-- Properties of `glue x₀ 1 g` for a nonincreasing `g` with `g x₀ = 1`. -/
private theorem glue_one_props {g : ℝ → ℝ} {x₀ : ℝ} (hg : Antitone g) (hx₀ : g x₀ = 1) (x : ℝ) :
    glue x₀ (fun _ => 1) g x ≤ 1 ∧ glue x₀ (fun _ => 1) g x ≤ g x ∧
      min 1 (g x) ≤ glue x₀ (fun _ => 1) g x := by
  rcases lt_or_ge x x₀ with h | h
  · rw [glue_of_lt _ _ h]
    exact ⟨le_rfl, hx₀ ▸ hg h.le, min_le_left _ _⟩
  · rw [glue_of_ge _ _ h]
    exact ⟨hx₀ ▸ hg h, le_rfl, min_le_right _ _⟩

/-- The gluing point of `Ū = min(1, U₀ + ηζ)`. -/
private theorem exists_glue_U {lam ν' η ξ₁ : ℝ} {U0 U0' : ℝ → ℝ} (hlam : 0 < lam) (hν' : 0 ≤ ν')
    (hη0 : 0 < η) (hη : η ≤ 1 / 4) (hU0 : ∀ x, HasDerivAt U0 (U0' x) x)
    (hUpos : ∀ x, 0 ≤ U0 x) (hξ₁0 : 0 ≤ ξ₁) (hUξ : U0 ξ₁ ≤ 1 / 2) :
    ∃ xu, U0 xu + η * rightBlockU lam ν' xu = 1 := by
  have hgUc : Continuous fun x => U0 x + η * rightBlockU lam ν' x :=
      (continuous_of_hasDerivAt hU0).add
    ((continuous_of_hasDerivAt (hasDerivAt_rightBlockU lam ν')).const_mul η)
  refine exists_glue_point hgUc (x₁ := ξ₁) (x₂ := -(1 / (η * lam))) ?_ ?_
  · have h2 := (rightBlockU_le_two (lam := lam) hν' hξ₁0).trans
      (by linarith [expNeg_le_one hlam.le hξ₁0] : 2 * Real.exp (-(lam * ξ₁)) ≤ 2)
    have := mul_le_mul_of_nonneg_left h2 hη0.le
    linarith
  · have he : 1 / η + 1 ≤ Real.exp (-(lam * -(1 / (η * lam)))) := by
      rw [show -(lam * -(1 / (η * lam))) = 1 / η by field_simp]
      exact Real.add_one_le_exp _
    have h1 := mul_le_mul_of_nonneg_left (he.trans (expNeg_le_rightBlockU lam ν' _)) hη0.le
    rw [mul_add, mul_one_div_cancel hη0.ne'] at h1
    linarith [hUpos (-(1 / (η * lam)))]

/-- The gluing point of `W̄ = min(1, W₀ + ηϑ)`. -/
private theorem exists_glue_W {K ν η ξ₁ : ℝ} {W0 W0' : ℝ → ℝ} (hK : 0 < K) (hν : 0 < ν)
    (hη0 : 0 < η) (hηK : η * K ≤ 1 / 4) (hW0 : ∀ x, HasDerivAt W0 (W0' x) x)
    (hWpos : ∀ x, 0 ≤ W0 x) (hξ₁0 : 0 ≤ ξ₁) (hWξ : W0 ξ₁ ≤ 1 / 4) :
    ∃ xw, W0 xw + η * rightBlockW K ν xw = 1 := by
  have hgWc : Continuous fun x => W0 x + η * rightBlockW K ν x := (continuous_of_hasDerivAt hW0).add
    ((continuous_of_hasDerivAt (hasDerivAt_rightBlockW K ν)).const_mul η)
  refine exists_glue_point hgWc (x₁ := ξ₁) (x₂ := -(1 / (η * K * ν))) ?_ ?_
  · have h2 : rightBlockW K ν ξ₁ ≤ K := by
      have := mul_le_mul_of_nonneg_left (expNeg_le_one hν.le hξ₁0) hK.le
      simpa [rightBlockW] using this
    have := mul_le_mul_of_nonneg_left h2 hη0.le
    linarith
  · have he : 1 / (η * K) + 1 ≤ Real.exp (-(ν * -(1 / (η * K * ν)))) := by
      rw [show -(ν * -(1 / (η * K * ν))) = 1 / (η * K) by field_simp]
      exact Real.add_one_le_exp _
    have hηK0 : 0 < η * K := mul_pos hη0 hK
    have h1 := mul_le_mul_of_nonneg_left he hηK0.le
    rw [mul_add, mul_one_div_cancel hηK0.ne'] at h1
    have e : η * rightBlockW K ν (-(1 / (η * K * ν))) =
        η * K * Real.exp (-(ν * -(1 / (η * K * ν)))) := by unfold rightBlockW; ring
    rw [e]
    linarith [hWpos (-(1 / (η * K * ν)))]

/-- The right point `ξ₁`. -/
theorem exists_right_point {a M₀ ν₀ ν' π ξR : ℝ} {U0 W0 : ℝ → ℝ} (hν : ν' < ν₀) (hπ : 0 < π)
    (hUtop : Tendsto U0 atTop (𝓝 0)) (hWtop : Tendsto W0 atTop (𝓝 0)) :
    ∃ ξ₁, 0 ≤ ξ₁ ∧ ∀ x, ξ₁ ≤ x → ξR ≤ x ∧ 0 ≤ x ∧
      2 * a * M₀ * Real.exp (-((ν₀ - ν') * x)) ≤ π / 4 ∧ W0 x ≤ 1 / 4 ∧ U0 x ≤ 1 / 2 := by
  have t1 : Tendsto (fun x => 2 * a * M₀ * Real.exp (-((ν₀ - ν') * x))) atTop (𝓝 0) := by
    simpa using (tendsto_expNeg_atTop (s := ν₀ - ν') (by linarith)).const_mul (2 * a * M₀)
  obtain ⟨ξ₁, hξ₁⟩ := eventually_atTop.1 (((((eventually_ge_atTop ξR).and
    (eventually_ge_atTop 0)).and (t1.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < π / 4)))).and
    (hWtop.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
    (hUtop.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  refine ⟨ξ₁, (hξ₁ ξ₁ le_rfl).1.1.1.2, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hξ₁ x hx
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The left point `x_L` (`b > 1`). -/
private theorem exists_left_point {a b r b₀ K lam ν B ξL : ℝ} {U0 : ℝ → ℝ}
    (ha1 : a < 1) (hb : 1 < b)
    (hνl : ν < lam) (hB : 0 < B) (hUbot : Tendsto U0 atBot (𝓝 1)) :
    ∃ xL', ∀ x, x ≤ xL' → 1 + a ≤ 2 * U0 x ∧ 1 ≤ b * U0 x ∧
      2 * a * K * Real.exp (-(ν * x)) ≤ Real.exp (-(lam * x)) ∧ r * b₀ * (1 - U0 x) ≤ B ∧
      x ≤ ξL := by
  have hb0 : 0 < b := by linarith
  have t2 : Tendsto (fun x => 2 * a * K * Real.exp ((lam - ν) * x)) atBot (𝓝 0) := by
    simpa using (tendsto_expPos_atBot (s := lam - ν) (by linarith)).const_mul (2 * a * K)
  have t3 : Tendsto (fun x => r * b₀ * (1 - U0 x)) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hUbot).const_mul (r * b₀)
  obtain ⟨xL', hxL'⟩ := eventually_atBot.1 (((((hUbot.eventually
    (le_mem_nhds (by linarith : (1 + a) / 2 < 1))).and
    (hUbot.eventually (le_mem_nhds ((div_lt_one hb0).2 hb)))).and
    (t2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))).and
    (t3.eventually (ge_mem_nhds hB))).and (eventually_le_atBot ξL))
  refine ⟨xL', fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hxL' x hx
  refine ⟨by linarith, by rw [div_le_iff₀ hb0] at h2; linarith, ?_, h4, h5⟩
  have e : Real.exp (-(ν * x)) = Real.exp (-(lam * x)) * Real.exp ((lam - ν) * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(lam * x))).le
  linarith

/-- Lower bound and decay of `Ū = glue x_u 1 (U₀ + ηζ)`. -/
private theorem upperU_bounds {lam ν' η s₁ CU xu : ℝ} {U0 : ℝ → ℝ} (hν' : 0 ≤ ν')
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hs₁ : lam ≤ s₁) (hUpos : ∀ x, 0 ≤ U0 x)
    (hCU : ∀ x, 0 ≤ x → U0 x ≤ CU * Real.exp (-(s₁ * x)))
    (hanti : Antitone fun x => U0 x + η * rightBlockU lam ν' x)
    (hxu : U0 xu + η * rightBlockU lam ν' xu = 1) :
    (∀ x, η * min 1 (Real.exp (-(lam * x))) ≤
      glue xu (fun _ => 1) (fun x => U0 x + η * rightBlockU lam ν' x) x) ∧
    ∃ C, ∀ x, 0 ≤ x →
      glue xu (fun _ => 1) (fun x => U0 x + η * rightBlockU lam ν' x) x ≤
        C * Real.exp (-(lam * x)) := by
  have hp := glue_one_props hanti hxu
  have hCU0 : 0 ≤ CU := by
    have := (hUpos 0).trans (hCU 0 le_rfl); simpa using this
  refine ⟨fun x => le_trans ?_ (hp x).2.2, CU + 2 * η, fun x hx => ?_⟩
  · refine le_min ?_ ?_
    · calc η * min 1 (Real.exp (-(lam * x))) ≤ η * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hη0.le
        _ ≤ 1 := by linarith
    · calc η * min 1 (Real.exp (-(lam * x))) ≤ η * Real.exp (-(lam * x)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hη0.le
        _ ≤ η * rightBlockU lam ν' x :=
            mul_le_mul_of_nonneg_left (expNeg_le_rightBlockU _ _ _) hη0.le
        _ ≤ U0 x + η * rightBlockU lam ν' x := by linarith [hUpos x]
  · have h1 := (hp x).2.1
    have h2 := hCU x hx
    have h3 : Real.exp (-(s₁ * x)) ≤ Real.exp (-(lam * x)) := expNeg_le_expNeg hs₁ hx
    have h4 := mul_le_mul_of_nonneg_left (rightBlockU_le_two (lam := lam) hν' hx) hη0.le
    have h5 := mul_le_mul_of_nonneg_left h3 hCU0
    have e : (CU + 2 * η) * Real.exp (-(lam * x)) =
        CU * Real.exp (-(lam * x)) + η * (2 * Real.exp (-(lam * x))) := by ring
    rw [e]; linarith

/-- **The supersolution for faster waves, `b > 1`.** -/
theorem exists_fasterWave_kinkSuper_of_one_lt {d r a b c₀ c lam Lam : ℝ}
    {U0 U0' U0'' W0 W0' W0'' : ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hcc : c₀ < c)
    (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam)
    (hU0 : ∀ x, HasDerivAt U0 (U0' x) x) (hU0' : ∀ x, HasDerivAt U0' (U0'' x) x)
    (hW0 : ∀ x, HasDerivAt W0 (W0' x) x) (hW0' : ∀ x, HasDerivAt W0' (W0'' x) x)
    (he1 : ∀ x, U0'' x + c₀ * U0' x + lvF₁ a (U0 x) (W0 x) = 0)
    (he2 : ∀ x, d * W0'' x + c₀ * W0' x + lvF₂ r b (U0 x) (W0 x) = 0)
    (hUpos : ∀ x, 0 ≤ U0 x) (hU1 : ∀ x, U0 x ≤ 1) (hWpos : ∀ x, 0 ≤ W0 x)
    (hW1 : ∀ x, W0 x ≤ 1) (hUd : ∀ x, U0' x < 0) (hWd : ∀ x, W0' x < 0)
    (hUbot : Tendsto U0 atBot (𝓝 1)) (hUtop : Tendsto U0 atTop (𝓝 0))
    (hWtop : Tendsto W0 atTop (𝓝 0))
    {s₁ ξR CU ν₀ M₀ μ ξL : ℝ} (hs₁ : lam < s₁) (hR : ∀ x, ξR ≤ x → U0' x ≤ -(s₁ * U0 x))
    (hCU : ∀ x, 0 ≤ x → U0 x ≤ CU * Real.exp (-(s₁ * x))) (hν₀ : 0 < ν₀)
    (hM : ∀ x, 0 ≤ x → W0 x ≤ M₀ * Real.exp (-(ν₀ * x))) (hμ0 : 0 < μ)
    (hμ : ∀ x, x ≤ ξL → μ * (1 - W0 x) ≤ -W0' x) :
    ∃ η, 0 < η ∧ η ≤ 1 ∧ ∃ Ub Wb : ℝ → ℝ,
      IsKinkSuper 1 c (fun x => lvF₁ a (Ub x) (Wb x)) Ub ∧ Antitone Ub ∧ Antitone Wb ∧
      (∀ x, 0 ≤ Ub x ∧ Ub x ≤ 1 ∧ 0 ≤ Wb x ∧ Wb x ≤ 1) ∧
      (∀ x, η * min 1 (Real.exp (-(lam * x))) ≤ Ub x) ∧
      (∃ C, ∀ x, 0 ≤ x → Ub x ≤ C * Real.exp (-(lam * x))) ∧ Tendsto Wb atTop (𝓝 0) ∧
      ∃ β₀, b < β₀ ∧ ∀ β, b ≤ β → β ≤ β₀ →
        IsKinkSuper d c (fun x => lvF₂ r β (Ub x) (Wb x)) Wb := by
  have hc0 : 0 < c := by linarith
  have hb0 : 0 < b := by linarith
  have hcc0 : 0 < c - c₀ := by linarith
  have hs₁0 : 0 < s₁ := hlam.trans hs₁
  -- `ν`, `ν'`, `π`, `K`, `b₀`
  obtain ⟨ν, hν0, hνl, hνν₀, hκ⟩ : ∃ ν : ℝ, 0 < ν ∧ ν ≤ lam / 2 ∧ ν ≤ ν₀ / 2 ∧
      0 ≤ c * ν - d * ν ^ 2 := by
    refine ⟨min (min lam ν₀) (c / d) / 2, div_pos (lt_min (lt_min hlam hν₀) (div_pos hc0 hd))
      two_pos, ?_, ?_, ?_⟩
    · have := (min_le_left (min lam ν₀) (c / d)).trans (min_le_left lam ν₀); linarith
    · have := (min_le_left (min lam ν₀) (c / d)).trans (min_le_right lam ν₀); linarith
    · set ν := min (min lam ν₀) (c / d) / 2 with hνe
      have hν0 : 0 < ν := div_pos (lt_min (lt_min hlam hν₀) (div_pos hc0 hd)) two_pos
      have hνc : ν ≤ c / d / 2 := by
        have := min_le_right (min lam ν₀) (c / d); rw [hνe]; linarith
      have hdν : d * ν ≤ c / 2 := by
        have := mul_le_mul_of_nonneg_left hνc hd.le
        rwa [show d * (c / d / 2) = c / 2 by field_simp] at this
      have : 0 ≤ ν * (c - d * ν) := mul_nonneg hν0.le (by linarith)
      linarith [show c * ν - d * ν ^ 2 = ν * (c - d * ν) by ring]
  obtain ⟨ν', hν'0, hν'ν, hν'L⟩ : ∃ ν' : ℝ, 0 < ν' ∧ ν' ≤ ν / 2 ∧ ν' ≤ (Lam - lam) / 2 :=
    ⟨min ν (Lam - lam) / 2, div_pos (lt_min hν0 (by linarith)) two_pos,
      by have := min_le_left ν (Lam - lam); linarith,
      by have := min_le_right ν (Lam - lam); linarith⟩
  have hπ : 0 < ν' * (Lam - lam - ν') := mul_pos hν'0 (by linarith)
  have hK : 0 < 32 * b := by positivity
  have hM₀ : 0 ≤ M₀ := by
    have := (hWpos 0).trans (hM 0 le_rfl); simpa using this
  have hCU0 : 0 ≤ CU := by
    have := (hUpos 0).trans (hCU 0 le_rfl); simpa using this
  -- the points `ξ₁` and `x_L`, the slopes `m₁`, `m₂`
  obtain ⟨ξ₁, hξ₁0, hξ₁⟩ := exists_right_point (a := a) (M₀ := M₀) (ξR := ξR)
    (by linarith : ν' < ν₀) hπ hUtop hWtop
  obtain ⟨xL', hxL'⟩ := exists_left_point (r := r) (b₀ := 2 * b) (K := 32 * b) (ξL := ξL) ha1 hb
    (by linarith : ν < lam) (by positivity : (0 : ℝ) < (c - c₀) * μ / 2) hUbot
  have hL : ∀ x, x ≤ min xL' ξ₁ → _ := fun x hx => hxL' x (hx.trans (min_le_left _ _))
  obtain ⟨m₁, hm₁0, hm₁⟩ := exists_neg_bound (continuous_of_hasDerivAt hU0') hUd (min xL' ξ₁) ξ₁
  obtain ⟨m₂, hm₂0, hm₂⟩ := exists_neg_bound (continuous_of_hasDerivAt hW0') hWd (min xL' ξ₁) ξ₁
  -- `η`
  set xL := min xL' ξ₁ with hxLdef
  set Z := rightBlockU lam ν' xL with hZdef
  set Θ := rightBlockW (32 * b) ν xL with hΘdef
  have hZ0 : 0 ≤ Z := (rightBlockU_pos _ _ _).le
  have hΘ0 : 0 ≤ Θ := mul_nonneg hK.le (Real.exp_pos _).le
  obtain ⟨η, ⟨⟨⟨⟨⟨⟨hη0, hη1⟩, hη2⟩, hη3⟩, hη4⟩, hη5⟩, hη6⟩⟩ :=
    (((((eventually_pos_le one_pos).and
      (eventually_mul_le (32 * b) (by norm_num : (0 : ℝ) < 1 / 4))).and
      (eventually_mul_le (2 * a * (32 * b)) (by positivity :
        (0 : ℝ) < ν' * (Lam - lam - ν') / 4))).and
      (eventually_mul_le (a * (32 * b)) (mul_pos hcc0 hs₁0))).and
      (eventually_mul_le (a * (Z + Θ)) (mul_pos hcc0 hm₁0))).and
      (eventually_mul_le (r * ((2 * b + 1) * Θ + 2 * b * Z)) (by positivity :
        (0 : ℝ) < (c - c₀) * m₂ / 2)) |>.exists
  have hη128 : η ≤ 1 / 128 := by
    have : η * 32 ≤ η * (32 * b) := mul_le_mul_of_nonneg_left (by linarith) hη0.le
    linarith
  -- the gluing points and the upper solution
  obtain ⟨xu, hxu⟩ := exists_glue_U hlam hν'0.le hη0 (by linarith) hU0 hUpos hξ₁0
    (hξ₁ ξ₁ le_rfl).2.2.2.2
  obtain ⟨xw, hxw⟩ := exists_glue_W hK hν0 hη0 hη2 hW0 hWpos hξ₁0 (hξ₁ ξ₁ le_rfl).2.2.2.1
  have hUanti := antitone_of_hasDerivAt_nonpos hU0 fun x => (hUd x).le
  have hWanti := antitone_of_hasDerivAt_nonpos hW0 fun x => (hWd x).le
  have hgUanti : Antitone fun x => U0 x + η * rightBlockU lam ν' x := fun x y h =>
    add_le_add (hUanti h) (mul_le_mul_of_nonneg_left
        (antitone_rightBlockU hlam.le hν'0.le h) hη0.le)
  have hgWanti : Antitone fun x => W0 x + η * rightBlockW (32 * b) ν x := fun x y h =>
    add_le_add (hWanti h) (mul_le_mul_of_nonneg_left (antitone_rightBlockW hK.le hν0.le h) hη0.le)
  have hUbp := glue_one_props hgUanti hxu
  have hWbp := glue_one_props hgWanti hxw
  have hUb0 : ∀ x, U0 x ≤ glue xu (fun _ => 1) (fun x => U0 x + η * rightBlockU lam ν' x) x :=
    fun x => (le_min (hU1 x) (by linarith [mul_nonneg hη0.le (rightBlockU_pos lam ν' x).le])).trans
      (hUbp x).2.2
  have hWb0 : ∀ x, W0 x ≤ glue xw (fun _ => 1) (fun x => W0 x + η * rightBlockW (32 * b) ν x) x :=
    fun x => (le_min (hW1 x) (by
      linarith [(mul_nonneg hη0.le (mul_nonneg hK.le (Real.exp_pos (-(ν * x))).le) :
        0 ≤ η * rightBlockW (32 * b) ν x)])).trans
      (hWbp x).2.2
  obtain ⟨hlow, hdecay⟩ := upperU_bounds hν'0.le hη0 hη1 hs₁.le hUpos hCU hgUanti hxu
  refine ⟨η, hη0, hη1, _, _, ?_, antitone_glue antitone_const hgUanti hxu.symm,
    antitone_glue antitone_const hgWanti hxw.symm, fun x => ⟨(hUpos x).trans (hUb0 x),
    (hUbp x).1, (hWpos x).trans (hWb0 x), (hWbp x).1⟩, hlow, hdecay, ?_, ?_⟩
  · -- the `U`-component
    exact fasterWave_superU_of_one_lt hsum hprod ha hcc.le hlam hν'0.le
        (by linarith) hν0.le hπ.le hη0.le hK.le
      hM₀ hξ₁0 hU0 hU0' he1 hUpos hU1 (fun x => (hUd x).le)
      (fun x hx => hR x (hξ₁ x hx).1) hM (fun x hx => (hξ₁ x hx).2.2.1)
      (by rw [show 2 * a * η * (32 * b) = η * (2 * a * (32 * b)) by ring]; exact hη3)
      (by rw [show a * η * (32 * b) = η * (a * (32 * b)) by ring]; exact hη4) hm₁
      (by rw [show a * η * (Z + Θ) = η * (a * (Z + Θ)) by ring]; exact hη5)
      (fun x hx => (hL x hx).1) (fun x hx => (hL x hx).2.2.1)
      (fun x => (hWbp x).1) (fun x => (hWbp x).2.1) hxu
  · -- `W̄ → 0` at `+∞`
    have hup : Tendsto (fun x => W0 x + η * rightBlockW (32 * b) ν x) atTop (𝓝 0) := by
      have := hWtop.add (((tendsto_expNeg_atTop hν0).const_mul (32 * b)).const_mul η)
      simpa [rightBlockW] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun x => (hWpos x).trans (hWb0 x)) (fun x => (hWbp x).2.1)
  · -- the `W`-component, for `β ∈ [b, b + δ]`
    obtain ⟨δ, ⟨⟨⟨⟨hδ0, hδ1⟩, hδ2⟩, hδ3⟩, hδ4⟩⟩ :=
      ((((eventually_pos_le hb0).and (eventually_mul_le r (by positivity :
        (0 : ℝ) < (c - c₀) * μ / 2))).and
        (eventually_mul_le CU (by positivity : (0 : ℝ) < η * (32 * b) / 8))).and
        (eventually_mul_le r (by positivity : (0 : ℝ) < (c - c₀) * m₂ / 2))) |>.exists
    refine ⟨b + δ, by linarith, fun β hβ hβ' => ?_⟩
    have hβδ : β - b ≤ δ := by linarith
    have hrβ : r * (β - b) ≤ δ * r := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hβδ hr.le
    refine fasterWave_superW_of_one_lt (b₀ := 2 * b) (s₁ := s₁) (CU := CU) (xL := xL)
        (ξ₁ := ξ₁) (m₂ := m₂)
      (μ := μ) hr.le hb0.le hβ (by linarith) hcc.le hν0.le hν'0.le hlam.le
      (by linarith) (by linarith) hκ hη0.le hK.le hξ₁0 hW0 hW0' he2 hWpos hW1 hWanti
      (fun x => (hWd x).le) hUpos hU1 hUb0 (fun x => (hUbp x).1) (fun x => (hUbp x).2.1)
      (fun x hx => (hξ₁ x hx).2.2.2.1) hCU hη2 (by linarith) ?_ hm₂ ?_
      (fun x hx => (hL x hx).2.1) (fun x hx => hμ x (hL x hx).2.2.2.2) (by linarith)
      (fun x hx => (hL x hx).2.2.2.1) hxw
    · calc (β - b) * CU ≤ δ * CU := mul_le_mul_of_nonneg_right hβδ hCU0
        _ ≤ η * (32 * b) / 8 := hδ3
    · have e : r * η * ((2 * b + 1) * Θ + 2 * b * Z) = η * (r * ((2 * b + 1) * Θ + 2 * b * Z)) :=
        by ring
      rw [e]; linarith

end ReactionDiffusionLib.LV

end
