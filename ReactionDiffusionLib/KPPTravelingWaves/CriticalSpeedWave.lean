/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.KPPTravelingWaves.WaveFromKinkSuperSub
public import ReactionDiffusionLib.Foundations.LinearODETools.GlueKinkSuperSub
public import ReactionDiffusionLib.Foundations.LinearODETools.AntitoneGlueChoices
public import ReactionDiffusionLib.Foundations.LinearODETools.ExpC2SecondDerivTest

/-!
# KPP waves of critical speed

For `c = 2√ν` (write `s = √ν`) the linear operator `∂² + 2s∂ + s²` has the double root `−s`.
The function `min(ν, A ξ e^{−sξ})` is an upper solution, and
`ε (ξ − (1 − e^{−sξ/2})/s)₊ e^{−sξ}` a lower solution (`L[G e^{−sξ}] = G'' e^{−sξ}` with
`G'' = (s/4) e^{−sξ/2} > 0`), so `kpp_wave_of_bounds` gives a strictly decreasing wave with
`k (1+ξ) e^{−sξ} ≤ Φ ≤ K (1+ξ) e^{−sξ}` for large `ξ` (`kpp_wave_critical`).
-/

public section

namespace ReactionDiffusionLib.KPP

open Set Filter Topology Real ReactionDiffusionLib.ODE

/-- `y²/2 ≤ e^y` for `y ≥ 0`. -/
theorem sq_half_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ exp y := by
  have := Real.quadratic_le_exp_of_nonneg hy; linarith

/-- **The upper solution** `min(ν, A ξ e^{−sξ})` and its properties. -/
theorem critical_kinkSuper {ν s : ℝ} (hs : 0 < s) (hsν : s ^ 2 = ν) :
    ∃ A ξ₂ : ℝ, 0 < A ∧ ν * s ≤ A ∧ 1 / s ≤ ξ₂ ∧
      IsKinkSuper 1 (2 * s) (fun x => glue ξ₂ (fun _ => ν) (fun x => A * (x * exp (-(s * x)))) x *
        (ν - glue ξ₂ (fun _ => ν) (fun x => A * (x * exp (-(s * x)))) x))
        (glue ξ₂ (fun _ => ν) (fun x => A * (x * exp (-(s * x))))) ∧
      Antitone (glue ξ₂ (fun _ => ν) (fun x => A * (x * exp (-(s * x))))) ∧
      Tendsto (glue ξ₂ (fun _ => ν) (fun x => A * (x * exp (-(s * x))))) atTop (𝓝 0) ∧
      (∀ x, 0 ≤ glue ξ₂ (fun _ => ν) (fun x => A * (x * exp (-(s * x)))) x ∧
        glue ξ₂ (fun _ => ν) (fun x => A * (x * exp (-(s * x)))) x ≤ ν) := by
  have hν : 0 < ν := by rw [← hsν]; positivity
  set A := 2 * ν * s * exp 1
  have hA : 0 < A := by positivity
  set g : ℝ → ℝ := fun x => A * (x * exp (-(s * x)))
  set e1 : ℝ → ℝ := fun x => exp (-(s * x))
  have he1 : ∀ x, HasDerivAt e1 (-s * e1 x) x := fun x => hasDerivAt_expNeg s x
  have hg : ∀ x, HasDerivAt g (A * e1 x * (1 - s * x)) x := fun x => by
    have h := ((hasDerivAt_id' x).mul (he1 x)).const_mul A
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [g, e1, Pi.mul_apply]
  have hg' : ∀ x, HasDerivAt (fun x => A * e1 x * (1 - s * x)) (A * e1 x * (s ^ 2 * x - 2 * s)) x :=
    fun x => by
      have h := ((he1 x).const_mul A).mul ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_id' x).const_mul s))
      refine (h.congr_deriv (by simp only [Pi.sub_apply]; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)
      simp only [Pi.mul_apply, Pi.sub_apply]
  have cg : Continuous g := by simp only [g]; fun_prop
  -- `g` is decreasing on `[1/s, ∞)`
  have hgdec : AntitoneOn g (Ici (1 / s)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) cg.continuousOn
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hg x).deriv]
    have h1 : 1 ≤ s * x := by
      have := mem_Ioi.1 hx; rw [div_lt_iff₀ hs] at this; linarith
    have := exp_pos (-(s * x))
    simp only [e1]; nlinarith [mul_nonneg (mul_pos hA this).le (sub_nonneg.2 h1)]
  -- the gluing point
  have hg1 : g (1 / s) = 2 * ν := by
    simp only [g, A]
    rw [show -(s * (1 / s)) = -1 by field_simp, Real.exp_neg]
    field_simp
  set X := max (1 / s) (2 * A / (s ^ 2 * ν))
  have hgX : g X ≤ ν := by
    have hX0 : 0 < X := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hX2 : 2 * A / (s ^ 2 * ν) ≤ X := le_max_right _ _
    have he := sq_half_le_exp (by positivity : 0 ≤ s * X)
    simp only [g]
    rw [Real.exp_neg]
    rw [div_le_iff₀ (by positivity)] at hX2
    have hp : 0 < exp (s * X) := exp_pos _
    rw [show A * (X * (exp (s * X))⁻¹) = A * X / exp (s * X) by field_simp, div_le_iff₀ hp]
    nlinarith [mul_pos hX0 hX0]
  obtain ⟨ξ₂, ⟨hξ₂a, hξ₂b⟩, hgξ₂⟩ : ∃ ξ₂ ∈ Icc (1 / s) X, g ξ₂ = ν := by
    have := intermediate_value_Icc' (le_max_left (1 / s) (2 * A / (s ^ 2 * ν)))
      cg.continuousOn (show ν ∈ Icc (g X) (g (1 / s)) from ⟨hgX, by rw [hg1]; linarith⟩)
    exact this
  have hgle : ∀ x, ξ₂ ≤ x → g x ≤ ν := fun x hx => by
    rw [← hgξ₂]; exact hgdec (mem_Ici.2 hξ₂a) (mem_Ici.2 (hξ₂a.trans hx)) hx
  have hg0 : ∀ x, 0 ≤ x → 0 ≤ g x := fun x hx => by
    simp only [g]; have := exp_pos (-(s * x)); positivity
  have hξ₂0 : 0 < ξ₂ := lt_of_lt_of_le (by positivity) hξ₂a
  have hνA : ν * s ≤ A := by
    have h1 : (1 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ν * s)
    simp only [A]; nlinarith [mul_pos hν hs]
  refine ⟨A, ξ₂, hA, hνA, hξ₂a, ?_, ?_, ?_, fun x => ?_⟩
  · refine isKinkSuper_glue (f' := fun _ => 0) (f'' := fun _ => 0) (fun x => hasDerivAt_const x ν)
      (fun x => hasDerivAt_const x 0) hg hg' hgξ₂.symm ?_ (fun x hx => ?_) (fun x hx => ?_)
    · have h1 : 1 ≤ s * ξ₂ := by rw [div_le_iff₀ hs] at hξ₂a; linarith
      have := exp_pos (-(s * ξ₂)); simp only [e1]; nlinarith
    · simp only [glue_of_lt _ _ hx]; ring_nf; exact le_rfl
    · simp only [glue_of_ge _ _ hx.le]
      have hL : 1 * (A * e1 x * (s ^ 2 * x - 2 * s)) + 2 * s * (A * e1 x * (1 - s * x)) +
          g x * (ν - g x) = -(g x * g x) := by
        simp only [g, e1]; rw [← hsν]; ring
      rw [hL]; nlinarith [sq_nonneg (g x)]
  · intro x y hxy
    rcases lt_or_ge y ξ₂ with hy | hy
    · rw [glue_of_lt _ _ hy, glue_of_lt _ _ (lt_of_le_of_lt hxy hy)]
    · rw [glue_of_ge _ _ hy]
      rcases lt_or_ge x ξ₂ with hx | hx
      · rw [glue_of_lt _ _ hx]; exact hgle y hy
      · rw [glue_of_ge _ _ hx]
        exact hgdec (mem_Ici.2 (hξ₂a.trans hx)) (mem_Ici.2 (hξ₂a.trans hy)) hxy
  · -- `g → 0`
    have hbound : ∀ x, 0 < x → g x ≤ 2 * A / s ^ 2 * x⁻¹ := fun x hx => by
      have he := sq_half_le_exp (by positivity : 0 ≤ s * x)
      simp only [g]
      rw [Real.exp_neg]
      have hp : 0 < exp (s * x) := exp_pos _
      rw [show A * (x * (exp (s * x))⁻¹) = A * x / exp (s * x) by field_simp,
        div_le_iff₀ hp]
      rw [show 2 * A / s ^ 2 * x⁻¹ * exp (s * x) = 2 * A * exp (s * x) / (s ^ 2 * x) by
        field_simp]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hx hx]
    have hlim : Tendsto (fun x : ℝ => 2 * A / s ^ 2 * x⁻¹) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.const_mul (2 * A / s ^ 2)
      simpa using this
    have hgt : Tendsto g atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (by filter_upwards [eventually_ge_atTop 0] with x hx using hg0 x hx)
        (by filter_upwards [eventually_gt_atTop 0] with x hx using hbound x hx)
    refine hgt.congr' ?_
    filter_upwards [eventually_ge_atTop ξ₂] with x hx
    rw [glue_of_ge _ _ hx]
  · rcases lt_or_ge x ξ₂ with h | h
    · rw [glue_of_lt _ _ h]; exact ⟨hν.le, le_rfl⟩
    · rw [glue_of_ge _ _ h]; exact ⟨hg0 x (hξ₂0.le.trans h), hgle x h⟩

/-- `G(x) = x − (1 − e^{−sx/2})/s`. -/
@[expose] noncomputable def criticalShape (s x : ℝ) : ℝ := x - (1 - exp (-(s / 2 * x))) / s

/-- The critical lower solution `ε (G e^{−s·})₊`. -/
@[expose] noncomputable def criticalSub (s ε : ℝ) : ℝ → ℝ :=
  glue 0 (fun _ => 0) (fun x => ε * (criticalShape s x * exp (-(s * x))))

theorem criticalShape_bounds {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x / 2 ≤ criticalShape s x ∧ criticalShape s x ≤ x := by
  unfold criticalShape
  have h1 : exp (-(s / 2 * x)) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
  have h2 : 1 - s / 2 * x ≤ exp (-(s / 2 * x)) := by linarith [add_one_le_exp (-(s / 2 * x))]
  constructor
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at *
    have : (1 - exp (-(s / 2 * x))) / s ≤ x / 2 := by
      rw [div_le_iff₀ hs]; nlinarith
    linarith
  · have : 0 ≤ (1 - exp (-(s / 2 * x))) / s := div_nonneg (by linarith) hs.le
    linarith

/-- **The lower solution** `ε (G e^{−s·})₊`. -/
theorem critical_kinkSub {ν s : ℝ} (hs : 0 < s) (hsν : s ^ 2 = ν) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ν * s ∧
      IsKinkSub 1 (2 * s) (fun x => criticalSub s ε x * (ν - criticalSub s ε x)) (criticalSub s ε) ∧
      (∀ x, 0 ≤ criticalSub s ε x) ∧
      (∀ x, 0 ≤ x → ε / 2 * (x * exp (-(s * x))) ≤ criticalSub s ε x ∧
        criticalSub s ε x ≤ ε * (x * exp (-(s * x)))) := by
  have hν : 0 < ν := by rw [← hsν]; positivity
  set ε := min (s ^ 3 / 32) (ν * s)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ s ^ 3 / 32 := min_le_left _ _
  set e1 : ℝ → ℝ := fun x => exp (-(s * x))
  set e2 : ℝ → ℝ := fun x => exp (-(s / 2 * x))
  have he1 : ∀ x, HasDerivAt e1 (-s * e1 x) x := fun x => hasDerivAt_expNeg s x
  have he2 : ∀ x, HasDerivAt e2 (-(s / 2) * e2 x) x := fun x => hasDerivAt_expNeg (s / 2) x
  have he12 : ∀ x, e1 x = e2 x * e2 x := fun x => by
    simp only [e1, e2]; rw [← exp_add]; ring_nf
  set G := criticalShape s
  set G1 : ℝ → ℝ := fun x => 1 - e2 x / 2
  set G2 : ℝ → ℝ := fun x => s / 4 * e2 x
  have hG : ∀ x, HasDerivAt G (G1 x) x := fun x => by
    have h := (hasDerivAt_id' x).sub (((hasDerivAt_const x (1 : ℝ)).sub (he2 x)).div_const s)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [G1]; field_simp; ring
    · simp only [G, criticalShape, e2, Pi.sub_apply]
  have hG1 : ∀ x, HasDerivAt G1 (G2 x) x := fun x => by
    have h := (hasDerivAt_const x (1 : ℝ)).sub ((he2 x).div_const 2)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [G2]; ring
    · simp only [G1, Pi.sub_apply]
  set φ : ℝ → ℝ := fun x => ε * (G x * e1 x)
  set φ1 : ℝ → ℝ := fun x => ε * (e1 x * (G1 x - s * G x))
  set φ2 : ℝ → ℝ := fun x => ε * (e1 x * (G2 x - 2 * s * G1 x + s ^ 2 * G x))
  have hφ : ∀ x, HasDerivAt φ (φ1 x) x := fun x => by
    have h := ((hG x).mul (he1 x)).const_mul ε
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [φ1]; ring
    · simp only [φ, Pi.mul_apply]
  have hφ1 : ∀ x, HasDerivAt φ1 (φ2 x) x := fun x => by
    have h := ((he1 x).mul ((hG1 x).sub ((hG x).const_mul s))).const_mul ε
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [φ2, Pi.sub_apply]; ring
    · simp only [φ1, Pi.mul_apply, Pi.sub_apply]
  have hcs : criticalSub s ε = glue 0 (fun _ => 0) φ := rfl
  refine ⟨ε, hε, min_le_right _ _, ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [hcs]
    refine isKinkSub_glue (f' := fun _ => 0) (f'' := fun _ => 0) (fun x => hasDerivAt_const x 0)
      (fun x => hasDerivAt_const x 0) hφ hφ1 (by simp [φ, G, criticalShape]) ?_ (fun x hx => ?_)
      (fun x hx => ?_)
    · simp only [φ1, G1, G, criticalShape, e1, e2, mul_zero, neg_zero, exp_zero, sub_self, zero_div,
        sub_zero, one_mul]
      nlinarith
    · simp only [glue_of_lt _ _ hx]; ring_nf; exact le_rfl
    · simp only [glue_of_ge _ _ hx.le]
      obtain ⟨hGl, hGu⟩ := criticalShape_bounds (s := s) hs hx.le
      have he2p : 0 < e2 x := exp_pos _
      have he1p : 0 < e1 x := exp_pos _
      have hx2 : x ^ 2 * e2 x ≤ 8 / s ^ 2 := by
        have he := sq_half_le_exp (by positivity : 0 ≤ s / 2 * x)
        have hinv : e2 x * exp (s / 2 * x) = 1 := by
          simp only [e2]; rw [← exp_add]; simp
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hG0 : 0 ≤ G x := le_trans (by linarith) hGl
      have hφsq : φ x * φ x ≤ ε * e1 x * G2 x := by
        have hGsq : G x * G x ≤ x ^ 2 := by nlinarith
        have hcalc : ε * (x ^ 2 * e2 x) ≤ s / 4 := by
          calc ε * (x ^ 2 * e2 x) ≤ s ^ 3 / 32 * (8 / s ^ 2) := by
                apply mul_le_mul hε1 hx2 (by positivity) (by positivity)
            _ = s / 4 := by field_simp; ring
        have h3 : ε * (G x * G x) * e2 x ≤ s / 4 := by
          have h5 : ε * (G x * G x) ≤ ε * x ^ 2 := mul_le_mul_of_nonneg_left hGsq hε.le
          have h6 := mul_le_mul_of_nonneg_right h5 he2p.le
          linarith
        have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ε * e2 x ^ 3)
        simp only [φ, G2]
        rw [he12 x]
        calc ε * (G x * (e2 x * e2 x)) * (ε * (G x * (e2 x * e2 x)))
            = ε * (G x * G x) * e2 x * (ε * e2 x ^ 3) := by ring
          _ ≤ s / 4 * (ε * e2 x ^ 3) := h4
          _ = ε * (e2 x * e2 x) * (s / 4 * e2 x) := by ring
      have hexp : 1 * φ2 x + 2 * s * φ1 x + φ x * (ν - φ x) =
          ε * e1 x * G2 x - φ x * φ x := by
        simp only [φ, φ1, φ2]; rw [← hsν]; ring
      rw [hexp]; linarith
  · rw [hcs]
    rcases lt_or_ge x 0 with h | h
    · rw [glue_of_lt _ _ h]
    · rw [glue_of_ge _ _ h]
      have hG0 := (criticalShape_bounds (s := s) hs h).1
      have := exp_pos (-(s * x))
      simp only [φ, G, e1]
      exact mul_nonneg hε.le (mul_nonneg (by linarith) this.le)
  · rw [hcs, glue_of_ge _ _ hx]
    obtain ⟨hGl, hGu⟩ := criticalShape_bounds (s := s) hs hx
    have he := exp_pos (-(s * x))
    simp only [φ, G, e1]
    constructor <;> nlinarith [mul_nonneg hx he.le, mul_pos hε he]

/-- **KPP waves of critical speed** `c = 2√ν`, with the tail `≍ (1+ξ) e^{−√ν ξ}`. -/
theorem kpp_wave_critical {ν c : ℝ} (hν : 0 < ν) (hc : c = 2 * Real.sqrt ν) :
    ∃ Φ : ℝ → ℝ, IsKPPTravelingWave ν c Φ ∧ (∀ x, deriv Φ x < 0) ∧
      (∀ x, 0 < Φ x ∧ Φ x < ν) ∧ ∃ k K x₀ : ℝ, 0 < k ∧ ∀ x, x₀ ≤ x →
        k * ((1 + x) * exp (-(Real.sqrt ν * x))) ≤ Φ x ∧
          Φ x ≤ K * ((1 + x) * exp (-(Real.sqrt ν * x))) := by
  set s := Real.sqrt ν
  have hs : 0 < s := Real.sqrt_pos.2 hν
  have hsν : s ^ 2 = ν := Real.sq_sqrt hν.le
  subst hc
  obtain ⟨A, ξ₂, hA, hνA, hξ₂, hUb, hanti, hUb0, hUbb⟩ := critical_kinkSuper hs hsν
  obtain ⟨ε, hε, hεν, hUl, hUl0, hUlb⟩ := critical_kinkSub hs hsν
  have hAε : ε ≤ A := hεν.trans hνA
  set Ub := glue ξ₂ (fun _ => ν) (fun x => A * (x * exp (-(s * x))))
  have hξ₂0 : 0 < ξ₂ := lt_of_lt_of_le (by positivity) hξ₂
  have hord : ∀ x, criticalSub s ε x ≤ Ub x := fun x => by
    rcases lt_or_ge x 0 with h | h
    · have : criticalSub s ε x = 0 := by simp only [criticalSub, glue_of_lt _ _ h]
      rw [this]; exact (hUbb x).1
    · have hu := (hUlb x h).2
      have he := exp_pos (-(s * x))
      rcases lt_or_ge x ξ₂ with h' | h'
      · simp only [Ub, glue_of_lt _ _ h']
        have hxe : x * exp (-(s * x)) ≤ 1 / s := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hs]
          have := add_one_le_exp (s * x); nlinarith
        have : ε * (x * exp (-(s * x))) ≤ ε * (1 / s) := mul_le_mul_of_nonneg_left hxe hε.le
        have h2 : ε * (1 / s) ≤ ν := by rw [mul_one_div, div_le_iff₀ hs]; linarith
        linarith
      · simp only [Ub, glue_of_ge _ _ h']
        have : ε * (x * exp (-(s * x))) ≤ A * (x * exp (-(s * x))) :=
          mul_le_mul_of_nonneg_right hAε (mul_nonneg h he.le)
        linarith
  have hpos : ∃ x, 0 < criticalSub s ε x := by
    refine ⟨1, lt_of_lt_of_le ?_ (hUlb 1 zero_le_one).1⟩
    have := exp_pos (-(s * 1)); positivity
  obtain ⟨Φ, hΦ, hd, hrange, hbet⟩ := kpp_wave_of_bounds hν hUb hUl hord
    (fun x => ⟨hUl0 x, (hUbb x).2⟩) hanti hpos hUb0
  refine ⟨Φ, hΦ, hd, hrange, ε / 4, A, max ξ₂ 1, by positivity, fun x hx => ⟨?_, ?_⟩⟩
  · have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
    have hlow := (hUlb x (by linarith)).1.trans (hbet x).1
    have he := exp_pos (-(s * x))
    nlinarith [mul_pos hε he]
  · have hx2 : ξ₂ ≤ x := (le_max_left _ _).trans hx
    have hup := (hbet x).2
    simp only [Ub, glue_of_ge _ _ hx2] at hup
    have he := exp_pos (-(s * x))
    nlinarith [mul_pos hA he]

end ReactionDiffusionLib.KPP
