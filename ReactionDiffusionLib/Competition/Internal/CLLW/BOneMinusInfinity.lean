/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
import ReactionDiffusionLib.Competition.Internal.CLLW.StrictMono
import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineMaxPrinciple
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Monotone Lotka–Volterra waves with `b = 1` at `−∞`

K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Lemma 3.8: if `b = 1` and `c > 0`, a monotone
wave `(U, V)` with `0 ≤ U ≤ 1`, `0 ≤ V ≤ 1` (so `(u⋆, v⋆) = (1, 0)`) satisfies `V'/V → 0` and
`(1 − U)/V → a` as `ξ → −∞`; hence `U − (1 − V) = (1 − a + o(1)) V`.

Proof. (i) `k = V'/V > 0` solves a Riccati equation `k' = −k² − (c/d)k − q/d` with
`q = r(1 − U − V) → 0`; where `k ≥ θ` and `|q| ≤ cθ/2`, `(1/k)' > 1`, so `1/k` would vanish at
a finite point to the left. (ii) `e = (1 − U) − aV` solves `e'' + ce' − Ue = −a(V'' + cV')`,
and `|V'' + cV'| = o(V)` by (i). Comparison with `2ηV + M e^{γξ}` on a left half-line (maximum
principle with the negative zero-order coefficient `−U`) gives `|e| ≤ 2ηV + M e^{γξ}`, and
`e^{γξ} = o(V)` by (i).

## Main statements

* `ReactionDiffusionLib.Competition.Internal.lvWave_bOne_tail_minus`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Filter Topology Set Real

/-- Maximum principle on a left half-line: if `f'' + cf' − mf ≥ 0` on `(−∞, X]` with `m > 0`
there, `f → 0` at `−∞` and `f X ≤ 0`, then `f ≤ 0` on `(−∞, X]`. -/
private theorem nonpos_of_ode_subsolution_Iic {f f₁ f₂ m : ℝ → ℝ} {c X : ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hm : ∀ x ≤ X, 0 < m x) (hineq : ∀ x ≤ X, 0 ≤ f₂ x + c * f₁ x - m x * f x)
    (hbot : Tendsto f atBot (𝓝 0)) (hX : f X ≤ 0) : ∀ x ≤ X, f x ≤ 0 := by
  intro x₀ hx₀
  by_contra hpos
  push Not at hpos
  obtain ⟨A₀, hA₀⟩ := eventually_atBot.1 (hbot.eventually (gt_mem_nhds hpos))
  set A := min A₀ (x₀ - 1) with hA
  have hAx : A < x₀ := (min_le_right _ _).trans_lt (by linarith)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hAx.le.trans hx₀))
    hfc.continuousOn
  have hfz : f x₀ ≤ f z := hzmax ⟨hAx.le, hx₀⟩
  have hzA : A < z := by
    rcases hz.1.eq_or_lt with h | h
    · have : f A < f x₀ := hA₀ A (min_le_left _ _)
      rw [h] at this
      linarith
    · exact h
  have hzX : z < X := by
    rcases hz.2.eq_or_lt with h | h
    · rw [h] at hfz
      linarith
    · exact h
  have hloc : IsLocalMax f z := hzmax.isLocalMax (Icc_mem_nhds hzA hzX)
  have h1 : f₁ z = 0 := hloc.hasDerivAt_eq_zero (hf z)
  have h2 : f₂ z ≤ 0 := by
    have := Wave.nonneg_of_isLocalMin_of_hasDerivWithinAt_Ici (ψ := fun x ↦ -f x)
      (ψ1 := fun x ↦ -f₁ x) (ψ2 := -f₂ z) hloc.neg
      (Eventually.of_forall fun y ↦ (hf y).neg) (hf₁ z).neg.hasDerivWithinAt
    linarith
  have h3 := hineq z hzX.le
  have h4 := mul_pos (hm z hzX.le) (hpos.trans_le hfz)
  rw [h1] at h3
  linarith

/-- Riccati blow-up backwards: if `V, V' > 0` and `dV'' + cV' + qV = 0` with `c, d > 0` and
`q → 0` at `−∞`, then `V'/V → 0` at `−∞`. -/
private theorem tendsto_deriv_div_atBot_of_riccati {V V₁ V₂ q : ℝ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hd : 0 < d) (hV : ∀ x, HasDerivAt V (V₁ x) x) (hV₁ : ∀ x, HasDerivAt V₁ (V₂ x) x)
    (hpos : ∀ x, 0 < V x) (hpos₁ : ∀ x, 0 < V₁ x)
    (hode : ∀ x, d * V₂ x + c * V₁ x + q x * V x = 0) (hq : Tendsto q atBot (𝓝 0)) :
    Tendsto (fun x ↦ V₁ x / V x) atBot (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun l hl ↦ Eventually.of_forall fun x ↦ hl.trans (div_pos (hpos₁ x) (hpos x)), ?_⟩
  intro θ hθ
  have hcθ : 0 < c * θ / 2 := by positivity
  obtain ⟨ξθ, hξθ⟩ := eventually_atBot.1 (hq.eventually (Metric.ball_mem_nhds 0 hcθ))
  rw [eventually_atBot]
  refine ⟨ξθ, fun ξ₁ hξ₁ ↦ ?_⟩
  by_contra hk
  push Not at hk
  have hk' : θ * V ξ₁ ≤ V₁ ξ₁ := (le_div_iff₀ (hpos ξ₁)).1 hk
  set g : ℝ → ℝ := fun x ↦ V x / V₁ x with hg_def
  have hgpos : ∀ x, 0 < g x := fun x ↦ div_pos (hpos x) (hpos₁ x)
  set g' : ℝ → ℝ := fun x ↦ 1 + c / d * g x + q x / d * g x ^ 2 with hg'_def
  have hg : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    refine ((hV x).div (hV₁ x) (hpos₁ x).ne').congr_deriv ?_
    have hV₂ : V₂ x = -(c * V₁ x + q x * V x) / d := by
      rw [eq_div_iff hd.ne']; linear_combination hode x
    have hne := (hpos₁ x).ne'
    simp only [hg'_def, hg_def, hV₂]
    field_simp
    ring
  -- where `g ≤ 1/θ` and `|q| < cθ/2`, `g' > 1`
  have hbound : ∀ x ≤ ξθ, g x * θ ≤ 1 → 1 < g' x := by
    intro x hx hgx
    have hqx : -(c * θ / 2) < q x := by
      have := hξθ x hx
      rw [Real.dist_eq, sub_zero] at this
      linarith [neg_abs_le (q x)]
    have hg0 := hgpos x
    have h1 : -(c * θ / 2) * g x ^ 2 < q x * g x ^ 2 := mul_lt_mul_of_pos_right hqx (by positivity)
    have h2 : c * θ / 2 * g x ^ 2 ≤ c / 2 * g x := by
      have : c / 2 * g x * (g x * θ) ≤ c / 2 * g x * 1 :=
        mul_le_mul_of_nonneg_left hgx (by positivity)
      nlinarith
    have h3 : 0 < (c * g x + q x * g x ^ 2) / d := div_pos (by nlinarith) hd
    have : g' x = 1 + (c * g x + q x * g x ^ 2) / d := by
      simp only [hg'_def]; field_simp; ring
    linarith
  -- reflect: `G t = g (ξ₁ - t)`
  set G : ℝ → ℝ := fun t ↦ g (ξ₁ - t) with hG_def
  have hG : ∀ t, HasDerivAt G (-g' (ξ₁ - t)) t := by
    intro t
    refine ((hg (ξ₁ - t)).comp t ((hasDerivAt_id' t).const_sub ξ₁)).congr_deriv ?_
    ring
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t ↦ (hG t).continuousAt
  have hg1 : g ξ₁ * θ ≤ 1 := by
    rw [hg_def, div_mul_eq_mul_div, div_le_one (hpos₁ ξ₁)]; linarith
  set T := g ξ₁ + 1 with hT
  have hT0 : 0 ≤ T := by linarith [hgpos ξ₁]
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := G) (f' := fun t ↦ -g' (ξ₁ - t))
    (a := 0) (b := T) hGc.continuousOn (fun t _ ↦ (hG t).hasDerivWithinAt)
    (B := fun t ↦ g ξ₁ - t) (B' := fun _ ↦ -1) (by simp [hG_def])
    (by fun_prop) (fun t _ ↦ ((hasDerivAt_id t).const_sub (g ξ₁)).hasDerivWithinAt)
    (by
      intro t ht hGB
      have hx : ξ₁ - t ≤ ξθ := by linarith [ht.1]
      have hgt : g (ξ₁ - t) * θ ≤ 1 := by
        have : g (ξ₁ - t) = g ξ₁ - t := hGB
        rw [this]; nlinarith [ht.1]
      have := hbound _ hx hgt
      linarith)
    (right_mem_Icc.2 hT0)
  have : 0 < G T := hgpos _
  simp only [hT] at key
  linarith

/-- **Note, Lemma 3.8 (the case `b = 1` at `−∞`).** Let `b = 1`, `c > 0`, and let `(U, V)` be a
traveling wave of speed `c` with `U` nonincreasing, `V` nondecreasing, `0 ≤ U ≤ 1` and
`0 ≤ V ≤ 1`. Then, as `ξ → −∞`, `V'/V → 0` and `(1 − U)/V → a`; consequently
`(U − (1 − V))/V → 1 − a`, that is `U − W = (1 − a + o(1)) V` with `W = 1 − V`. -/
theorem lvWave_bOne_tail_minus {d r a c : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hc : 0 < c) (hw : IsLVTravelingWave d r a 1 c U V)
    (hU : Antitone U) (hV : Monotone V) (hUb : ∀ ξ, 0 ≤ U ξ ∧ U ξ ≤ 1)
    (hVb : ∀ ξ, 0 ≤ V ξ ∧ V ξ ≤ 1) :
    Tendsto (fun ξ ↦ deriv V ξ / V ξ) atBot (𝓝 0) ∧
      Tendsto (fun ξ ↦ (1 - U ξ) / V ξ) atBot (𝓝 a) ∧
      Tendsto (fun ξ ↦ (U ξ - (1 - V ξ)) / V ξ) atBot (𝓝 (1 - a)) := by
  have hus : lvUStar a 1 = 1 := by simp [lvUStar]
  have hvs : lvVStar a 1 = 0 := by simp [lvVStar]
  have hstrict := lvWave_deriv_strict_of_monotone hd hr ha₀ ha₁ one_pos hw hU hV
    (by rw [hus]; exact hUb) (by rw [hvs]; exact hVb)
  obtain ⟨hU2, hV2, hodeU, hodeV, hUbot, hVbot, -, -⟩ := hw
  rw [hus] at hUbot
  rw [hvs] at hVbot
  have hU1 : ContDiff ℝ 1 (deriv U) := (show ContDiff ℝ (1 + 1) U from hU2).deriv'
  have hV1 : ContDiff ℝ 1 (deriv V) := (show ContDiff ℝ (1 + 1) V from hV2).deriv'
  have hdU : ∀ x, HasDerivAt U (deriv U x) x := fun x ↦
    ((hU2.differentiable (by norm_num)) x).hasDerivAt
  have hdV : ∀ x, HasDerivAt V (deriv V x) x := fun x ↦
    ((hV2.differentiable (by norm_num)) x).hasDerivAt
  have hddU : ∀ x, HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x ↦
    ((hU1.differentiable one_ne_zero) x).hasDerivAt
  have hddV : ∀ x, HasDerivAt (deriv V) (deriv (deriv V) x) x := fun x ↦
    ((hV1.differentiable one_ne_zero) x).hasDerivAt
  have hVpos : ∀ x, 0 < V x := fun x ↦
    (hVb (x - 1)).1.trans_lt (strictMono_of_deriv_pos (fun y ↦ (hstrict y).2) (by linarith))
  set q : ℝ → ℝ := fun x ↦ r * (1 - V x - U x) with hq_def
  have hq : Tendsto q atBot (𝓝 0) := by
    have := ((hVbot.const_sub 1).sub hUbot).const_mul r
    simpa using this
  -- (i) `V'/V → 0`
  have hk := tendsto_deriv_div_atBot_of_riccati hc hd hdV hddV hVpos (fun x ↦ (hstrict x).2)
    (q := q) (fun x ↦ by simp only [hq_def]; linear_combination hodeV x) hq
  refine ⟨hk, ?_⟩
  -- `(V'' + cV')/V → 0`
  have hS : Tendsto (fun x ↦ (deriv (deriv V) x + c * deriv V x) / V x) atBot (𝓝 0) := by
    have hlim := (hk.const_mul (c * (1 - 1 / d))).sub (hq.div_const d)
    simp only [mul_zero, zero_div, sub_zero] at hlim
    refine hlim.congr fun x ↦ ?_
    have hne := (hVpos x).ne'
    have hV₂ : deriv (deriv V) x = -(c * deriv V x + q x * V x) / d := by
      rw [eq_div_iff hd.ne']; simp only [hq_def]; linear_combination hodeV x
    rw [hV₂]
    field_simp
    ring
  -- (ii) `e = 1 − U − aV`
  set e : ℝ → ℝ := fun x ↦ 1 - U x - a * V x with he_def
  have he : Tendsto e atBot (𝓝 0) := by
    have := (hUbot.const_sub 1).sub (hVbot.const_mul a)
    simpa using this
  have heV : Tendsto (fun x ↦ e x / V x) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η := ε / 4 with hη
    have hη0 : 0 < η := by positivity
    set δ := min (1 / 4) (η / a) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη0 ha₀)
    obtain ⟨X₁, hX₁⟩ :=
      eventually_atBot.1 (hUbot.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
    obtain ⟨X₂, hX₂⟩ := eventually_atBot.1 (hS.eventually (Metric.ball_mem_nhds 0 hδ0))
    set X := min X₁ X₂ with hX
    set γ : ℝ := 1 / (2 * (c + 1)) with hγ
    have hγ0 : 0 < γ := by positivity
    have hγ2 : γ * (2 * (c + 1)) = 1 := by rw [hγ]; field_simp
    have hγh : γ ≤ 1 / 2 := by nlinarith [mul_nonneg hγ0.le hc.le]
    have hγc : c * γ ≤ 1 / 2 := by nlinarith
    have hγq : γ ^ 2 + c * γ ≤ 3 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hγh hγ0.le]
    have hE : ∀ x, HasDerivAt (fun x ↦ exp (γ * x)) (γ * exp (γ * x)) x := fun x ↦ by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul γ).exp
    have hE₁ : ∀ x, HasDerivAt (fun x ↦ γ * exp (γ * x)) (γ * (γ * exp (γ * x))) x :=
      fun x ↦ (hE x).const_mul γ
    set M := |e X| / exp (γ * X) with hM
    have hM0 : 0 ≤ M := div_nonneg (abs_nonneg _) (exp_pos _).le
    have hMX : M * exp (γ * X) = |e X| := div_mul_cancel₀ _ (exp_pos _).ne'
    -- comparison with `2ηV + M e^{γξ}` on `(−∞, X]`
    have hcmp : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ x ≤ X,
        σ * e x - 2 * η * V x - M * exp (γ * x) ≤ 0 := by
      intro σ hσ
      have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      refine nonpos_of_ode_subsolution_Iic (c := c) (m := U)
        (f := fun x ↦ σ * e x - 2 * η * V x - M * exp (γ * x))
        (f₁ := fun x ↦ σ * (-deriv U x - a * deriv V x) - 2 * η * deriv V x -
          M * (γ * exp (γ * x)))
        (f₂ := fun x ↦ σ * (-deriv (deriv U) x - a * deriv (deriv V) x) -
          2 * η * deriv (deriv V) x - M * (γ * (γ * exp (γ * x))))
        (fun x ↦ ?_) (fun x ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_ ?_
      · refine (((((hasDerivAt_const x (1 : ℝ)).sub (hdU x)).sub
          ((hdV x).const_mul a)).const_mul σ).sub ((hdV x).const_mul (2 * η))).sub
          ((hE x).const_mul M) |>.congr_deriv ?_
        ring
      · refine (((((hddU x).neg).sub ((hddV x).const_mul a)).const_mul σ).sub
          ((hddV x).const_mul (2 * η))).sub ((hE₁ x).const_mul M) |>.congr_deriv ?_
        ring
      · exact (by norm_num : (0 : ℝ) < 3 / 4).trans (hX₁ x (hx.trans (min_le_left _ _)))
      · have hU34 : 3 / 4 < U x := hX₁ x (hx.trans (min_le_left _ _))
        have hVx := hVpos x
        set S := deriv (deriv V) x + c * deriv V x with hS_def
        have hS' : |S| ≤ δ * V x := by
          have h := hX₂ x (hx.trans (min_le_right _ _))
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hVx,
            div_lt_iff₀ hVx] at h
          exact h.le
        have haδ : a * δ ≤ η := (le_div_iff₀' ha₀).1 (min_le_right _ _)
        have t1 : |σ * (-a * S)| ≤ η * V x := by
          rw [abs_mul, hσabs, one_mul, abs_mul, abs_neg, abs_of_pos ha₀]
          calc a * |S| ≤ a * (δ * V x) := mul_le_mul_of_nonneg_left hS' ha₀.le
            _ = (a * δ) * V x := by ring
            _ ≤ η * V x := mul_le_mul_of_nonneg_right haδ hVx.le
        have t1' := neg_abs_le (σ * (-a * S))
        have t2 : S ≤ V x / 4 := by
          have := (le_abs_self S).trans hS'
          nlinarith [mul_le_mul_of_nonneg_right (min_le_left (1 / 4 : ℝ) (η / a)) hVx.le]
        have t2' : 2 * η * S ≤ 2 * η * (V x / 4) := mul_le_mul_of_nonneg_left t2 (by positivity)
        have t3 : 2 * η * (3 / 4) * V x ≤ 2 * η * U x * V x := by
          have := mul_le_mul_of_nonneg_left hU34.le (by positivity : (0 : ℝ) ≤ 2 * η)
          exact mul_le_mul_of_nonneg_right this hVx.le
        have t4 : 0 ≤ M * exp (γ * x) * (U x - γ ^ 2 - c * γ) :=
          mul_nonneg (mul_nonneg hM0 (exp_pos _).le) (by linarith)
        have key : σ * (-deriv (deriv U) x - a * deriv (deriv V) x) -
            2 * η * deriv (deriv V) x - M * (γ * (γ * exp (γ * x))) +
            c * (σ * (-deriv U x - a * deriv V x) - 2 * η * deriv V x -
              M * (γ * exp (γ * x))) -
            U x * (σ * e x - 2 * η * V x - M * exp (γ * x)) =
            σ * (-a * S) - 2 * η * S + 2 * η * U x * V x +
              M * exp (γ * x) * (U x - γ ^ 2 - c * γ) := by
          simp only [hS_def, he_def]
          linear_combination (-σ) * hodeU x
        rw [key]
        linarith
      · have := ((he.const_mul σ).sub (hVbot.const_mul (2 * η))).sub
          ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hγ0)).const_mul M)
        simpa using this
      · show σ * e X - 2 * η * V X - M * exp (γ * X) ≤ 0
        rw [hMX]
        have h1 := le_abs_self (σ * e X)
        rw [abs_mul, hσabs, one_mul] at h1
        nlinarith [mul_pos hη0 (hVpos X)]
    have hbnd : ∀ x ≤ X, |e x| ≤ 2 * η * V x + M * exp (γ * x) := fun x hx ↦
      abs_le.2 ⟨by linarith [hcmp (-1) (Or.inr rfl) x hx],
        by linarith [hcmp 1 (Or.inl rfl) x hx]⟩
    -- `V ≥ C e^{γξ/2}` near `−∞`
    obtain ⟨X₃, hX₃⟩ := eventually_atBot.1 (hk.eventually (gt_mem_nhds (half_pos hγ0)))
    set w : ℝ → ℝ := fun x ↦ exp (-(γ / 2) * x) * V x with hw_def
    have hw' : ∀ x, HasDerivAt w (exp (-(γ / 2) * x) * (deriv V x - γ / 2 * V x)) x := by
      intro x
      refine (((hasDerivAt_id' x).const_mul (-(γ / 2))).exp.mul (hdV x)).congr_deriv ?_
      ring
    have hanti : AntitoneOn w (Iic X₃) :=
      antitoneOn_of_deriv_nonpos (convex_Iic X₃)
        (continuous_iff_continuousAt.2 fun x ↦ (hw' x).continuousAt).continuousOn
        (fun x _ ↦ (hw' x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [interior_Iic] at hx
          rw [(hw' x).deriv]
          have h := hX₃ x hx.le
          rw [div_lt_iff₀ (hVpos x)] at h
          exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
    have hw0 : 0 < w X₃ := mul_pos (exp_pos _) (hVpos _)
    have htend : Tendsto (fun x ↦ M * exp (γ / 2 * x)) atBot (𝓝 0) := by
      have := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (half_pos hγ0))).const_mul M
      simpa using this
    obtain ⟨X₄, hX₄⟩ := eventually_atBot.1 (htend.eventually (gt_mem_nhds (mul_pos hη0 hw0)))
    rw [eventually_atBot]
    refine ⟨min X (min X₃ X₄), fun x hx ↦ ?_⟩
    have hxX : x ≤ X := hx.trans (min_le_left _ _)
    have hx3 : x ≤ X₃ := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hx4 : x ≤ X₄ := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbx := hbnd x hxX
    have hwx : w X₃ ≤ w x := hanti (mem_Iic.2 hx3) (mem_Iic.2 le_rfl) hx3
    have hee : exp (γ / 2 * x) * exp (-(γ / 2) * x) = 1 := by
      rw [← exp_add]; ring_nf; exact exp_zero
    have hVx : V x = exp (γ / 2 * x) * w x := by
      simp only [hw_def]; linear_combination (-(V x)) * hee
    have hEx : exp (γ * x) = exp (γ / 2 * x) * exp (γ / 2 * x) := by
      rw [← exp_add]; ring_nf
    have e0 := exp_pos (γ / 2 * x)
    have h4 := mul_lt_mul_of_pos_right (hX₄ x hx4) e0
    have h5 := mul_le_mul_of_nonneg_left hwx (mul_nonneg hη0.le e0.le)
    have hME : M * exp (γ * x) ≤ η * V x := by
      rw [hEx, hVx]; nlinarith
    have hVx0 := hVpos x
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hVx0, div_lt_iff₀ hVx0]
    have : ε * V x = 4 * (η * V x) := by rw [hη]; ring
    nlinarith [mul_pos hη0 hVx0]
  have hpV : Tendsto (fun x ↦ (1 - U x) / V x) atBot (𝓝 a) := by
    have := heV.add_const a
    rw [zero_add] at this
    refine this.congr fun x ↦ ?_
    have hne := (hVpos x).ne'
    simp only [he_def]
    field_simp
    ring
  refine ⟨hpV, ?_⟩
  have := hpV.const_sub 1
  refine this.congr fun x ↦ ?_
  have hne := (hVpos x).ne'
  field_simp
  ring

end ReactionDiffusionLib.Competition.Internal

end
