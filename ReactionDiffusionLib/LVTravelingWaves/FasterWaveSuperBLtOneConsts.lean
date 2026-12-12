/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSuperBLtOne
public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveSuperBGtOneConsts

/-!
# A supersolution for the construction of faster waves, case `b < 1`: the constants

`exists_fasterWave_kinkSuper_of_lt_one` chooses `θ = (1 + b)/2`, the constants `ν, ν'`, `K = 16`,
the points `ξ₁` and `x_L ≤ 0`, the slopes `m₁, m₂`, then `η`, the gluing points `x_u ∈ [0, ξ₁]`
(`ζ(x_u) = 1`) and `x_w ∈ [0, ξ₁]` (`ϑ(x_w) = θ`), and finally `β₀`. The left state `(u⋆, w⋆)` of
the given wave enters through `U₀ ≤ u⋆`, `W₀ ≤ w⋆ = 1 − v⋆`, the limits at `−∞`, and the identities
`u⋆ = 1 − a + aw⋆`, `w⋆ = bu⋆`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

private theorem strictAnti_zetaR {lam ν' : ℝ} (hlam : 0 < lam) (hν' : 0 ≤ ν') :
    StrictAnti (rightBlockU lam ν') := fun x y h =>
  add_lt_add_of_lt_of_le (Real.exp_lt_exp.2 (by nlinarith))
    (antitone_expNeg (by linarith) h.le)

private theorem strictAnti_thetaR {K ν : ℝ} (hK : 0 < K) (hν : 0 < ν) : StrictAnti
    (rightBlockW K ν) :=
  fun x y h => mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hK

/-- Properties of `glue x₀ f g` when `f ≤ g` left of `x₀` and `g ≤ f` right of it. -/
private theorem glue_min_props {f g : ℝ → ℝ} {x₀ : ℝ} (hl : ∀ x, x < x₀ → f x ≤ g x)
    (hr : ∀ x, x₀ ≤ x → g x ≤ f x) (x : ℝ) :
    glue x₀ f g x ≤ f x ∧ glue x₀ f g x ≤ g x ∧ (glue x₀ f g x = f x ∨ glue x₀ f g x = g x) := by
  rcases lt_or_ge x x₀ with h | h
  · rw [glue_of_lt _ _ h]; exact ⟨le_rfl, hl x h, Or.inl rfl⟩
  · rw [glue_of_ge _ _ h]; exact ⟨hr x h, le_rfl, Or.inr rfl⟩

/-- A gluing point in `[0, ξ₁]` for a strictly decreasing continuous `g` with
`g ξ₁ ≤ v ≤ g 0`. -/
private theorem exists_glue_point_Icc {g : ℝ → ℝ} {v ξ₁ : ℝ} (hg : Continuous g) (hs : StrictAnti g)
    (h₁ : g ξ₁ ≤ v) (h₂ : v ≤ g 0) : ∃ x₀, 0 ≤ x₀ ∧ x₀ ≤ ξ₁ ∧ g x₀ = v := by
  obtain ⟨x₀, hx₀⟩ := exists_glue_point hg h₁ h₂
  refine ⟨x₀, hs.le_iff_ge.1 ?_, hs.le_iff_ge.1 ?_, hx₀⟩
  · rw [hx₀]; exact h₂
  · rw [hx₀]; exact h₁

/-- The right point `ξ₁` for `b < 1`. -/
private theorem exists_right_point_lt {a M₀ ν₀ ν' π ξR lam ν θ : ℝ} {U0 W0 : ℝ → ℝ} (hν₀ : ν' < ν₀)
    (hπ : 0 < π) (hlam : 0 < lam) (hν : 0 < ν) (hθ : 0 < θ)
    (hUtop : Tendsto U0 atTop (𝓝 0)) (hWtop : Tendsto W0 atTop (𝓝 0)) :
    ∃ ξ₁, 0 ≤ ξ₁ ∧ ∀ x, ξ₁ ≤ x → ξR ≤ x ∧ 0 ≤ x ∧
      2 * a * M₀ * Real.exp (-((ν₀ - ν') * x)) ≤ π / 4 ∧ W0 x ≤ 1 / 4 ∧
      2 * Real.exp (-(lam * x)) ≤ 1 ∧ 16 * Real.exp (-(ν * x)) ≤ θ := by
  obtain ⟨ξ', hξ'0, hξ'⟩ := exists_right_point (a := a) (M₀ := M₀) (ξR := ξR) hν₀ hπ hUtop hWtop
  have t1 : Tendsto (fun x => 2 * Real.exp (-(lam * x))) atTop (𝓝 0) := by
    simpa using (tendsto_expNeg_atTop hlam).const_mul 2
  have t2 : Tendsto (fun x => 16 * Real.exp (-(ν * x))) atTop (𝓝 0) := by
    simpa using (tendsto_expNeg_atTop hν).const_mul 16
  obtain ⟨ξ'', hξ''⟩ := eventually_atTop.1 ((t1.eventually (ge_mem_nhds one_pos)).and
    (t2.eventually (ge_mem_nhds hθ)))
  refine ⟨max ξ' ξ'', hξ'0.trans (le_max_left _ _), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hξ' x ((le_max_left _ _).trans hx)
  exact ⟨h1, h2, h3, h4, (hξ'' x ((le_max_right _ _).trans hx)).1,
    (hξ'' x ((le_max_right _ _).trans hx)).2⟩

/-- The left point `x_L ≤ 0` for `b < 1`. -/
private theorem exists_left_point_lt {a b θ us ws vs : ℝ} {U0 W0 : ℝ → ℝ} (hus0 : 0 < us)
    (haθ : a * θ < 1) (hθb : b < θ) (hvs : 0 < vs) (hus : us = 1 - a + a * ws)
    (hws : ws = b * us) (hUbot : Tendsto U0 atBot (𝓝 us)) (hWbot : Tendsto W0 atBot (𝓝 ws)) :
    ∃ xL, xL ≤ 0 ∧ ∀ x, x ≤ xL → 1 - a - 2 * U0 x + a * W0 x + a * θ * U0 x ≤ 0 ∧
      θ * |b * U0 x - W0 x| ≤ vs * (θ - b) / 8 := by
  have t1 : Tendsto (fun x => 1 - a - 2 * U0 x + a * W0 x + a * θ * U0 x) atBot
      (𝓝 (-(us * (1 - a * θ)))) := by
    have := (((tendsto_const_nhds (x := 1 - a)).sub (hUbot.const_mul 2)).add
      (hWbot.const_mul a)).add (hUbot.const_mul (a * θ))
    convert this using 2
    rw [hws] at hus ⊢; linear_combination hus
  have t2 : Tendsto (fun x => θ * |b * U0 x - W0 x|) atBot (𝓝 0) := by
    have := ((hUbot.const_mul b).sub hWbot).abs.const_mul θ
    simpa [hws] using this
  have hθ0 : 0 < θ - b := by linarith
  have hneg : -(us * (1 - a * θ)) < 0 := by
    have := mul_pos hus0 (show 0 < 1 - a * θ by linarith); linarith
  obtain ⟨xL, hxL⟩ := eventually_atBot.1 (((t1.eventually (ge_mem_nhds hneg)).and
    (t2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < vs * (θ - b) / 8)))).and
    (eventually_le_atBot 0))
  exact ⟨min xL 0, min_le_right _ _, fun x hx =>
    ⟨(hxL x (hx.trans (min_le_left _ _))).1.1, (hxL x (hx.trans (min_le_left _ _))).1.2⟩⟩

/-- **The supersolution for faster waves, `b < 1`.** -/
theorem exists_fasterWave_kinkSuper_of_lt_one {d r a b c₀ c lam Lam us ws vs : ℝ}
    {U0 U0' U0'' W0 W0' W0'' : ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 < b) (hb : b < 1)
    (hcc : c₀ < c) (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (hlam : 0 < lam)
    (hLam : lam < Lam)
    (hU0 : ∀ x, HasDerivAt U0 (U0' x) x) (hU0' : ∀ x, HasDerivAt U0' (U0'' x) x)
    (hW0 : ∀ x, HasDerivAt W0 (W0' x) x) (hW0' : ∀ x, HasDerivAt W0' (W0'' x) x)
    (he1 : ∀ x, U0'' x + c₀ * U0' x + lvF₁ a (U0 x) (W0 x) = 0)
    (he2 : ∀ x, d * W0'' x + c₀ * W0' x + lvF₂ r b (U0 x) (W0 x) = 0)
    (hUpos : ∀ x, 0 ≤ U0 x) (hUs : ∀ x, U0 x ≤ us) (hWpos : ∀ x, 0 ≤ W0 x)
    (hWs : ∀ x, W0 x ≤ ws) (hUd : ∀ x, U0' x < 0) (hWd : ∀ x, W0' x < 0)
    (hUbot : Tendsto U0 atBot (𝓝 us)) (hWbot : Tendsto W0 atBot (𝓝 ws))
    (hUtop : Tendsto U0 atTop (𝓝 0)) (hWtop : Tendsto W0 atTop (𝓝 0))
    (hus0 : 0 < us) (hus1 : us ≤ 1) (hus : us = 1 - a + a * ws) (hws : ws = b * us)
    (hvs : ws + vs = 1) (hvs0 : 0 < vs)
    {s₁ ξR CU ν₀ M₀ : ℝ} (hs₁ : lam < s₁) (hR : ∀ x, ξR ≤ x → U0' x ≤ -(s₁ * U0 x))
    (hCU : ∀ x, 0 ≤ x → U0 x ≤ CU * Real.exp (-(s₁ * x))) (hν₀ : 0 < ν₀)
    (hM : ∀ x, 0 ≤ x → W0 x ≤ M₀ * Real.exp (-(ν₀ * x))) :
    ∃ η, 0 < η ∧ η ≤ 1 ∧ ∃ Ub Wb : ℝ → ℝ,
      IsKinkSuper 1 c (fun x => lvF₁ a (Ub x) (Wb x)) Ub ∧ Antitone Ub ∧ Antitone Wb ∧
      (∀ x, 0 ≤ Ub x ∧ Ub x ≤ 2 ∧ 0 ≤ Wb x ∧ Wb x ≤ 1) ∧
      (∀ x, η * min 1 (Real.exp (-(lam * x))) ≤ Ub x) ∧
      (∃ C, ∀ x, 0 ≤ x → Ub x ≤ C * Real.exp (-(lam * x))) ∧ Tendsto Wb atTop (𝓝 0) ∧
      (∀ x, Wb x + vs / 2 ≤ 1) ∧
      ∃ β₀, b < β₀ ∧ ∀ β, b ≤ β → β ≤ β₀ →
        IsKinkSuper d c (fun x => lvF₂ r β (Ub x) (Wb x)) Wb := by
  have hc0 : 0 < c := by linarith
  have hcc0 : 0 < c - c₀ := by linarith
  have hs₁0 : 0 < s₁ := hlam.trans hs₁
  set θ := (1 + b) / 2 with hθdef
  have hθb : b < θ := by rw [hθdef]; linarith
  have hθ1 : θ < 1 := by rw [hθdef]; linarith
  have hθ0 : 0 < θ := by linarith
  have haθ : a * θ < 1 := by nlinarith
  have hW1 : ∀ x, W0 x ≤ 1 := fun x => by linarith [hWs x]
  have hU1 : ∀ x, U0 x ≤ 1 := fun x => (hUs x).trans hus1
  -- `ν`, `ν'`, `π`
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
  have hM₀ : 0 ≤ M₀ := by
    have := (hWpos 0).trans (hM 0 le_rfl); simpa using this
  have hCU0 : 0 ≤ CU := by
    have := (hUpos 0).trans (hCU 0 le_rfl); simpa using this
  -- the points `ξ₁`, `x_L` and the slopes
  obtain ⟨ξ₁, hξ₁0, hξ₁⟩ := exists_right_point_lt (a := a) (M₀ := M₀) (ξR := ξR)
    (by linarith : ν' < ν₀) hπ hlam hν0 hθ0 hUtop hWtop
  obtain ⟨xL, hxL0, hL⟩ := exists_left_point_lt hus0 haθ hθb hvs0 hus hws hUbot hWbot
  obtain ⟨m₁, hm₁0, hm₁⟩ := exists_neg_bound (continuous_of_hasDerivAt hU0') hUd xL ξ₁
  obtain ⟨m₂, hm₂0, hm₂⟩ := exists_neg_bound (continuous_of_hasDerivAt hW0') hWd xL ξ₁
  -- `η`
  set Z := rightBlockU lam ν' xL with hZdef
  set Θ := rightBlockW 16 ν xL with hΘdef
  have hZ0 : 0 ≤ Z := (rightBlockU_pos _ _ _).le
  have hΘ0 : 0 ≤ Θ := mul_nonneg (by norm_num) (Real.exp_pos _).le
  obtain ⟨η, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hη0, hη1⟩, hη2⟩, hη3⟩, hη4⟩, hη5⟩, hη6⟩, hη7⟩, hη8⟩, hη9⟩⟩ :=
    ((((((((eventually_pos_le one_pos).and
      (eventually_mul_le 16 (by norm_num : (0 : ℝ) < 1 / 4))).and
      (eventually_mul_le (2 * a * 16) (by positivity :
        (0 : ℝ) < ν' * (Lam - lam - ν') / 4))).and
      (eventually_mul_le (a * 16) (mul_pos hcc0 hs₁0))).and
      (eventually_mul_le (a * (Z + Θ)) (mul_pos hcc0 hm₁0))).and
      (eventually_mul_le (r * ((1 + 1) * Θ + 1 * Z)) (by positivity :
        (0 : ℝ) < (c - c₀) * m₂ / 2))).and
      (eventually_mul_le 3 (mul_pos hcc0 hm₁0))).and
      (eventually_mul_le (r * θ) (mul_pos hcc0 hm₂0))).and
      (eventually_mul_le (2 * θ) hvs0) |>.exists
  -- the gluing points
  obtain ⟨xu, hxu0, hxu1, hxu⟩ := exists_glue_point_Icc (v := 1)
    (continuous_of_hasDerivAt (hasDerivAt_rightBlockU lam ν')) (strictAnti_zetaR hlam hν'0.le)
    ((rightBlockU_le_two hν'0.le hξ₁0).trans (hξ₁ ξ₁ le_rfl).2.2.2.2.1)
    (by norm_num [rightBlockU])
  obtain ⟨xw, hxw0, hxw1, hxw⟩ := exists_glue_point_Icc (v := θ)
    (continuous_of_hasDerivAt (hasDerivAt_rightBlockW 16 ν)) (strictAnti_thetaR (by norm_num) hν0)
    (hξ₁ ξ₁ le_rfl).2.2.2.2.2 (by simp [rightBlockW]; linarith)
  have hzanti := antitone_rightBlockU hlam.le hν'0.le
  have hθanti := antitone_rightBlockW (by norm_num : (0 : ℝ) ≤ 16) hν0.le
  have hUanti := antitone_of_hasDerivAt_nonpos hU0 fun x => (hUd x).le
  have hWanti := antitone_of_hasDerivAt_nonpos hW0 fun x => (hWd x).le
  -- the upper solution and its bounds
  have hUbp := glue_min_props (f := fun x => U0 x + η) (g := fun x => U0 x + η *
      rightBlockU lam ν' x)
    (x₀ := xu)
    (fun x hx => by
      have := mul_le_mul_of_nonneg_left (hxu ▸ hzanti hx.le : 1 ≤ rightBlockU lam ν' x) hη0.le
      linarith)
    (fun x hx => by
      have := mul_le_mul_of_nonneg_left (hxu ▸ hzanti hx : rightBlockU lam ν' x ≤ 1) hη0.le
      linarith)
  have hWbp := glue_min_props (f := fun x => W0 x + θ * η)
    (g := fun x => W0 x + η * rightBlockW 16 ν x) (x₀ := xw)
    (fun x hx => by
      have := mul_le_mul_of_nonneg_left (hxw ▸ hθanti hx.le : θ ≤ rightBlockW 16 ν x) hη0.le
      linarith)
    (fun x hx => by
      have := mul_le_mul_of_nonneg_left (hxw ▸ hθanti hx : rightBlockW 16 ν x ≤ θ) hη0.le
      linarith)
  have hUb0 : ∀ x, U0 x ≤
      glue xu (fun x => U0 x + η) (fun x => U0 x + η * rightBlockU lam ν' x) x :=
    fun x => by
      rcases (hUbp x).2.2 with h | h <;> rw [h]
      · linarith
      · linarith [mul_nonneg hη0.le (rightBlockU_pos lam ν' x).le]
  have hWb0 : ∀ x, W0 x ≤
      glue xw (fun x => W0 x + θ * η) (fun x => W0 x + η * rightBlockW 16 ν x) x :=
    fun x => by
      rcases (hWbp x).2.2 with h | h <;> rw [h]
      · linarith [mul_nonneg hθ0.le hη0.le]
      · linarith [(mul_nonneg hη0.le (mul_nonneg (by norm_num) (Real.exp_pos (-(ν * x))).le) :
          0 ≤ η * rightBlockW 16 ν x)]
  have hWb1 : ∀ x, glue xw (fun x => W0 x + θ * η)
      (fun x => W0 x + η * rightBlockW 16 ν x) x ≤ 1 := fun x => by
    have := (hWbp x).1
    linarith [hWs x, show θ * η ≤ vs / 2 by linarith]
  have hgUanti : Antitone fun x => U0 x + η * rightBlockU lam ν' x := fun x y h =>
    add_le_add (hUanti h) (mul_le_mul_of_nonneg_left (hzanti h) hη0.le)
  have hgWanti : Antitone fun x => W0 x + η * rightBlockW 16 ν x := fun x y h =>
    add_le_add (hWanti h) (mul_le_mul_of_nonneg_left (hθanti h) hη0.le)
  refine ⟨η, hη0, hη1, _, _, ?_,
    antitone_glue (fun x y h => by linarith [hUanti h]) hgUanti
      (by simp only [hxu, mul_one]),
    antitone_glue (fun x y h => by linarith [hWanti h]) hgWanti
      (by simp only [hxw, mul_comm]),
    fun x => ⟨(hUpos x).trans (hUb0 x), by
      have := (hUbp x).1; linarith [hUs x], (hWpos x).trans (hWb0 x),
      hWb1 x⟩, fun x => ?_, ?_, ?_, fun x => ?_, ?_⟩
  · -- the `U`-component
    exact fasterWave_superU_of_lt_one hsum hprod ha ha1.le hcc.le hlam hν'0.le
        (by linarith) hν0.le hπ.le
      hη0.le (by norm_num) hM₀ hθ0.le hθ1.le hξ₁0 (hxL0.trans hxu0) hxu1 hU0 hU0' he1 hUpos
      hU1 (fun x => (hUd x).le) hWpos hW1 (fun x hx => hR x (hξ₁ x hx).1) hM
      (fun x hx => (hξ₁ x hx).2.2.1)
      (by rw [show 2 * a * η * 16 = η * (2 * a * 16) by ring]; exact hη3)
      (by rw [show a * η * 16 = η * (a * 16) by ring]; exact hη4) hm₁
      (by rw [show a * η * (rightBlockU lam ν' xL + rightBlockW 16 ν xL) = η *
          (a * (Z + Θ)) by ring]
          exact hη5)
      (by linarith) (fun x hx => (hL x hx).1) hWb1 (fun x => (hWbp x).1)
      (fun x => (hWbp x).2.1) hxu
  · -- the lower bound
    rcases (hUbp x).2.2 with h | h <;> rw [h]
    · calc η * min 1 (Real.exp (-(lam * x))) ≤ η * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hη0.le
        _ ≤ U0 x + η := by linarith [hUpos x]
    · calc η * min 1 (Real.exp (-(lam * x))) ≤ η * Real.exp (-(lam * x)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hη0.le
        _ ≤ η * rightBlockU lam ν' x :=
            mul_le_mul_of_nonneg_left (expNeg_le_rightBlockU _ _ _) hη0.le
        _ ≤ U0 x + η * rightBlockU lam ν' x := by linarith [hUpos x]
  · -- the decay
    refine ⟨CU + 2 * η, fun x hx => ?_⟩
    have h1 := (hUbp x).2.1
    have h2 := hCU x hx
    have h3 : Real.exp (-(s₁ * x)) ≤ Real.exp (-(lam * x)) := expNeg_le_expNeg hs₁.le hx
    have h4 := mul_le_mul_of_nonneg_left (rightBlockU_le_two (lam := lam) hν'0.le hx) hη0.le
    have h5 := mul_le_mul_of_nonneg_left h3 hCU0
    have e : (CU + 2 * η) * Real.exp (-(lam * x)) =
        CU * Real.exp (-(lam * x)) + η * (2 * Real.exp (-(lam * x))) := by ring
    rw [e]; linarith
  · -- `W̄ → 0` at `+∞`
    have hup : Tendsto (fun x => W0 x + η * rightBlockW (16) ν x) atTop (𝓝 0) := by
      have := hWtop.add (((tendsto_expNeg_atTop hν0).const_mul (16)).const_mul η)
      simpa [rightBlockW] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun x => (hWpos x).trans (hWb0 x)) (fun x => (hWbp x).2.1)
  · -- `W̄ ≤ 1 − v⋆/2`
    have := (hWbp x).1
    linarith [hWs x, show θ * η ≤ vs / 2 by linarith]
  · -- the `W`-component, for `β ∈ [b, b + δ]`
    obtain ⟨δ, ⟨⟨⟨⟨hδ0, hδ1⟩, hδ2⟩, hδ3⟩, hδ4⟩⟩ :=
      ((((eventually_pos_le (by linarith : (0 : ℝ) < (θ - b) / 2)).and
        (eventually_mul_le us (by positivity : (0 : ℝ) < (θ - b) * η / 4))).and
        (eventually_mul_le CU (by positivity : (0 : ℝ) < η * 16 / 8))).and
        (eventually_mul_le r (by positivity : (0 : ℝ) < (c - c₀) * m₂ / 2))) |>.exists
    refine ⟨b + δ, by linarith, fun β hβ hβ' => ?_⟩
    have hβδ : β - b ≤ δ := by linarith
    have hrβ : r * (β - b) ≤ δ * r := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hβδ hr.le
    refine fasterWave_superW_of_lt_one (s₁ := s₁) (CU := CU) (us := us) (vs := vs)
        (xL := xL) (ξ₁ := ξ₁)
      (m₂ := m₂) hr.le hb0.le hb.le hβ (by linarith) hθ1.le hcc.le hν0.le hν'0.le hlam.le
      (by linarith) (by linarith) hκ hη0.le (by norm_num) hξ₁0 (hxL0.trans hxw0) hxw1
      hvs0.le hW0 hW0' he2 hWpos (fun x => by linarith [hWs x]) (fun x => (hWd x).le)
      hUpos hU1 hUs (fun x => (hUpos x).trans (hUb0 x)) (fun x => (hUbp x).1)
      (fun x => (hUbp x).2.1) (fun x hx => (hξ₁ x hx).2.2.2.1) hCU (by linarith)
      (by linarith) ?_ (by linarith) ?_ hm₂ ?_ (by linarith) (fun x hx => (hL x hx).2) hxw
    · calc (β - b) * CU ≤ δ * CU := mul_le_mul_of_nonneg_right hβδ hCU0
        _ ≤ η * 16 / 8 := hδ3
    · calc (β - b) * us ≤ δ * us := mul_le_mul_of_nonneg_right hβδ hus0.le
        _ ≤ (θ - b) * η / 4 := hδ2
    · have e : r * η * ((1 + 1) * rightBlockW 16 ν xL + 1 * rightBlockU lam ν' xL) =
          η * (r * ((1 + 1) * Θ + 1 * Z)) := by ring
      rw [e]; linarith

end ReactionDiffusionLib.LV

end
