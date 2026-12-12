/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.LinearODEGlobalExistence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Positivity for a linear second-order ODE and the minimal speed bound

For a solution of `U'' + c U' + q U = 0` on `ℝ` with continuous `q`:

* `pos_of_linear_ode`: if `U ≥ 0` and `U ≢ 0`, then `U > 0` (uniqueness for the linear ODE
  satisfied by `(U, U')`);
* `speed_ge`: if moreover `q → κ > 0` and `U → 0` at `+∞`, then `c ≥ 2√κ`. For `c ≤ 0` this
  uses the monotonicity of `U' e^{cξ}`; for `c² < 4κ` the Riccati variable `v = −U'/U − c/2`
  satisfies `v' ≥ v² + ε` and blows up in finite time.

Also two elementary tools on half-lines: `le_of_deriv_ge` (a lower bound on the derivative gives
linear growth) and `riccati_blowup` (`f' ≥ f²`, `f > 0` somewhere is impossible on a half-line).
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- A lower bound `m` on the derivative on `[x₀, ∞)` gives `f x ≥ f x₀ + m (x − x₀)`. -/
theorem le_of_deriv_ge {f f' : ℝ → ℝ} {x₀ m : ℝ}
    (hf : ∀ x, x₀ ≤ x → HasDerivAt f (f' x) x) (hm : ∀ x, x₀ ≤ x → m ≤ f' x) :
    ∀ x, x₀ ≤ x → f x₀ + m * (x - x₀) ≤ f x := by
  intro x hx
  have hg : ∀ y, x₀ ≤ y → HasDerivAt (fun y => f y - m * y) (f' y - m) y := fun y hy => by
    have h := (hf y hy).sub ((hasDerivAt_id y).const_mul m)
    simp only [id, mul_one] at h
    exact h
  have hmono : MonotoneOn (fun y => f y - m * y) (Ici x₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x₀)
    · intro y hy; exact (hg y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hg y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hg y (le_of_lt hy)).deriv]
      linarith [hm y (le_of_lt hy)]
  have := hmono (show x₀ ∈ Ici x₀ from le_rfl) (show x ∈ Ici x₀ from hx) hx
  simp only at this
  nlinarith

/-- A Riccati inequality `f' ≥ f²` on `[x₀, ∞)` with `f x₀ > 0` is impossible. -/
theorem riccati_blowup {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ x, x₀ ≤ x → HasDerivAt f (f' x) x) (hR : ∀ x, x₀ ≤ x → f x ^ 2 ≤ f' x)
    (h0 : 0 < f x₀) : False := by
  have hge : ∀ x, x₀ ≤ x → f x₀ ≤ f x := fun x hx => by
    have := le_of_deriv_ge (m := 0) hf (fun y hy => (sq_nonneg _).trans (hR y hy)) x hx
    linarith
  have hpos : ∀ x, x₀ ≤ x → 0 < f x := fun x hx => h0.trans_le (hge x hx)
  have hg : ∀ x, x₀ ≤ x → HasDerivAt (fun y => -(f y)⁻¹) (f' x / f x ^ 2) x := by
    intro x hx
    have := ((hf x hx).inv (hpos x hx).ne').neg
    convert this using 1
    ring
  have hg1 : ∀ x, x₀ ≤ x → 1 ≤ f' x / f x ^ 2 := by
    intro x hx
    rw [le_div_iff₀ (pow_pos (hpos x hx) 2)]
    linarith [hR x hx]
  obtain ⟨x₁, hx₁d⟩ : ∃ x₁, x₁ = x₀ + (f x₀)⁻¹ + 1 := ⟨_, rfl⟩
  have hx₁ : x₀ ≤ x₁ := by
    have : 0 < (f x₀)⁻¹ := inv_pos.mpr h0
    linarith
  have h := le_of_deriv_ge hg hg1 x₁ hx₁
  have hneg : -(f x₁)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr (hpos x₁ hx₁))
  have : x₁ - x₀ = (f x₀)⁻¹ + 1 := by rw [hx₁d]; ring
  rw [this] at h
  linarith

/-- The linear map `(y, z) ↦ (z, −c z − q y)` of the first-order system of
`U'' + c U' + q U = 0`, as a continuous family of continuous linear maps. -/
noncomputable def odeMat (c : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-c) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
    q t • (0 : ℝ × ℝ →L[ℝ] ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem odeMat_apply (c : ℝ) (q : ℝ → ℝ) (t y z : ℝ) :
    odeMat c q t (y, z) = (z, -c * z - q t * y) := by
  simp [odeMat]
  ring

theorem continuous_odeMat (c : ℝ) {q : ℝ → ℝ} (hq : Continuous q) : Continuous (odeMat c q) :=
  continuous_const.add (hq.smul continuous_const)

/-- **Positivity.** A nonnegative, not identically zero solution of `U'' + c U' + q U = 0`
(continuous `q`) is positive. -/
theorem pos_of_linear_ode {U U' U'' q : ℝ → ℝ} {c : ℝ} (hq : Continuous q)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (heq : ∀ x, U'' x + c * U' x + q x * U x = 0) (hnn : ∀ x, 0 ≤ U x) (hne : ∃ x, U x ≠ 0) :
    ∀ x, 0 < U x := by
  intro x₀
  rcases (hnn x₀).lt_or_eq with h | h
  · exact h
  exfalso
  have hmin : IsLocalMin U x₀ := Filter.Eventually.of_forall fun y => by
    simp only [← h]; exact hnn y
  have hd0 : U' x₀ = 0 := hmin.hasDerivAt_eq_zero (hU x₀)
  have hX : ∀ t, HasDerivAt (fun t => (U t, U' t))
      (odeMat c q t ((fun t => (U t, U' t)) t) + (fun _ => ((0 : ℝ), (0 : ℝ))) t) t := by
    intro t
    refine HasDerivAt.congr_deriv (HasDerivAt.prodMk (hU t) (hU' t)) ?_
    rw [odeMat_apply]
    ext
    · simp
    · simp; linarith [heq t]
  have hZ : ∀ t, HasDerivAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ)))
      (odeMat c q t ((fun _ : ℝ => ((0 : ℝ), (0 : ℝ))) t) + (fun _ => ((0 : ℝ), (0 : ℝ))) t) t := by
    intro t
    refine (hasDerivAt_const t ((0 : ℝ), (0 : ℝ))).congr_deriv ?_
    rw [odeMat_apply]
    ext <;> simp
  have hEq := linear_unique (continuous_odeMat c hq) continuous_const hX hZ
    (t₀ := x₀) (by simp [← h, hd0])
  obtain ⟨y, hy⟩ := hne
  exact hy (congrArg Prod.fst (congrFun hEq y))

/-- **Speed bound.** A nonnegative, nontrivial solution of `U'' + c U' + q U = 0` with
continuous `q → κ > 0` and `U → 0` at `+∞` has `c ≥ 2√κ`. -/
theorem speed_ge {U U' U'' q : ℝ → ℝ} {c κ : ℝ} (hκ : 0 < κ) (hq : Continuous q)
    (hqlim : Tendsto q atTop (𝓝 κ))
    (hU : ∀ x, HasDerivAt U (U' x) x) (hU' : ∀ x, HasDerivAt U' (U'' x) x)
    (heq : ∀ x, U'' x + c * U' x + q x * U x = 0) (hnn : ∀ x, 0 ≤ U x) (hne : ∃ x, U x ≠ 0)
    (hlim : Tendsto U atTop (𝓝 0)) : 2 * Real.sqrt κ ≤ c := by
  have hpos := pos_of_linear_ode hq hU hU' heq hnn hne
  by_contra hc
  rw [not_le] at hc
  rcases le_or_gt c 0 with hc0 | hc0
  · -- `c ≤ 0`: `U' e^{cξ}` is nonincreasing where `q > 0`
    obtain ⟨ξ₁, hξ₁⟩ := eventually_atTop.1
      (hqlim.eventually (Ioi_mem_nhds (half_lt_self hκ)))
    have hφ : ∀ x, ξ₁ ≤ x → HasDerivAt (fun y => -(U' y * Real.exp (c * y)))
        (q x * U x * Real.exp (c * x)) x := by
      intro x _
      have he : HasDerivAt (fun y => Real.exp (c * y)) (Real.exp (c * x) * c) x := by
        simpa using ((hasDerivAt_id x).const_mul c).exp
      convert ((hU' x).mul he).neg using 1
      have := heq x
      have hU'' : U'' x = -(c * U' x) - q x * U x := by linarith
      rw [hU'']; ring
    have hφ0 : ∀ x, ξ₁ ≤ x → (0 : ℝ) ≤ q x * U x * Real.exp (c * x) := fun x hx => by
      have := hξ₁ x hx
      have : (0 : ℝ) < κ / 2 := by positivity
      exact mul_nonneg (mul_nonneg (by linarith) (hpos x).le) (Real.exp_pos _).le
    -- `U' ≥ 0` on `[ξ₁, ∞)`
    have hU'nn : ∀ x, ξ₁ ≤ x → 0 ≤ U' x := by
      intro x₀ hx₀
      by_contra hneg
      rw [not_le] at hneg
      have hle : ∀ x, x₀ ≤ x → U' x ≤ U' x₀ := by
        intro x hx
        have h1 := le_of_deriv_ge (m := 0) (fun y hy => hφ y (hx₀.trans hy))
          (fun y hy => hφ0 y (hx₀.trans hy)) x hx
        simp only [zero_mul, add_zero, neg_le_neg_iff] at h1
        -- `U' x e^{cx} ≤ U' x₀ e^{cx₀}`
        have hex : Real.exp (c * x) ≤ Real.exp (c * x₀) :=
          Real.exp_le_exp.2 (by nlinarith)
        have hpx := Real.exp_pos (c * x)
        by_contra hgt
        rw [not_le] at hgt
        have : U' x₀ * Real.exp (c * x₀) < U' x * Real.exp (c * x) := by
          calc U' x₀ * Real.exp (c * x₀) ≤ U' x₀ * Real.exp (c * x) :=
                mul_le_mul_of_nonpos_left hex hneg.le
            _ < U' x * Real.exp (c * x) := mul_lt_mul_of_pos_right hgt hpx
        linarith
      have hlin := le_of_deriv_ge (m := -U' x₀) (fun y hy => (hU y).neg)
        (fun y hy => by simpa using hle y hy)
      obtain ⟨x₁, hx₁d⟩ : ∃ x₁, x₁ = x₀ + U x₀ / (-U' x₀) + 1 := ⟨_, rfl⟩
      have hx₁ : x₀ ≤ x₁ := by
        have : 0 ≤ U x₀ / (-U' x₀) := div_nonneg (hpos x₀).le (by linarith)
        linarith
      have h := hlin x₁ hx₁
      have hxx : x₁ - x₀ = U x₀ / (-U' x₀) + 1 := by rw [hx₁d]; ring
      rw [hxx, mul_add, mul_div_cancel₀ _ (by linarith : -U' x₀ ≠ 0)] at h
      simp only [Pi.neg_apply] at h
      have := hpos x₁
      linarith
    -- hence `U ≥ U ξ₁ > 0` on `[ξ₁, ∞)`, contradicting `U → 0`
    have hge : ∀ x, ξ₁ ≤ x → U ξ₁ ≤ U x := fun x hx => by
      have := le_of_deriv_ge (m := 0) (fun y _ => hU y) hU'nn x hx
      linarith
    obtain ⟨ξ₂, hξ₂⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (hpos ξ₁)))
    have := hξ₂ (max ξ₁ ξ₂) (le_max_right _ _)
    have := hge (max ξ₁ ξ₂) (le_max_left _ _)
    linarith
  · -- `0 < c < 2√κ`: Riccati blow-up of `v = −U'/U − c/2`
    have hc2 : c ^ 2 < 4 * κ := by
      have hs := Real.sq_sqrt hκ.le
      nlinarith [Real.sqrt_nonneg κ]
    set ε := (κ - c ^ 2 / 4) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    obtain ⟨ξ₁, hξ₁⟩ := eventually_atTop.1
      (hqlim.eventually (Ioi_mem_nhds (show κ - ε < κ by linarith)))
    set v : ℝ → ℝ := fun y => -(U' y / U y) - c / 2 with hv
    have hvd : ∀ x, HasDerivAt v (v x ^ 2 + q x - c ^ 2 / 4) x := by
      intro x
      have hd := (((hU' x).div (hU x) (hpos x).ne').neg).sub_const (c / 2)
      convert hd using 1
      have hU'' : U'' x = -(c * U' x) - q x * U x := by linarith [heq x]
      have hUx := (hpos x).ne'
      simp only [hv]
      rw [hU'']
      field_simp
      ring
    have hqε : ∀ x, ξ₁ ≤ x → ε ≤ q x - c ^ 2 / 4 := fun x hx => by
      have := hξ₁ x hx
      rw [hε] at this ⊢
      linarith
    have hvε : ∀ x, ξ₁ ≤ x → ε ≤ v x ^ 2 + q x - c ^ 2 / 4 := fun x hx => by
      nlinarith [sq_nonneg (v x), hqε x hx]
    obtain ⟨x₀, hx₀d⟩ : ∃ x₀, x₀ = ξ₁ + (|v ξ₁| + 1) / ε := ⟨_, rfl⟩
    have hx₀ : ξ₁ ≤ x₀ := by
      have : 0 ≤ (|v ξ₁| + 1) / ε := by positivity
      linarith
    have hv0 : 0 < v x₀ := by
      have h := le_of_deriv_ge (fun y _ => hvd y) hvε x₀ hx₀
      have hxx : x₀ - ξ₁ = (|v ξ₁| + 1) / ε := by rw [hx₀d]; ring
      rw [hxx, mul_div_cancel₀ _ hεpos.ne'] at h
      have := neg_abs_le (v ξ₁)
      linarith
    exact riccati_blowup (fun y _ => hvd y)
      (fun y hy => by linarith [hqε y (hx₀.trans hy)]) hv0

end ReactionDiffusionLib.ODE

end
