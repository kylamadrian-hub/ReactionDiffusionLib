/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.CorrectorAlongWave

/-!
# A corrector for Lotka–Volterra waves

For a strictly monotone wave `(U, V)` of the Lotka–Volterra system with competition coefficient
`β`, at speed `c = λ + Λ`, `λΛ = 1 − a`, with `U ≍ e^{−λξ}` on a right half-line, there is a `C²`
pair `(P, Q)` on `ℝ` with

    P'' + c P' + (1 − 2U − aV) P − aU Q = U',
    d Q'' + c Q' + r(1 − 2V − βU) Q − rβV P = V',

`P < 0` on `[−1, ∞)`, `Q > 0` on `[−1, 1]`, and on `[−1, ∞)`

    U + |P| + |P'| ≤ C₀ (1+|ξ|)(−U'),   (1 − V) + |Q| + |Q'| ≤ C₀ (1+|ξ|) V'.

The pair is `(P, Q) = A (U', V') + (P̃, Q̃)` with `(P̃, Q̃)` from `exists_corrector_alongWave` and
`A` large; no differentiability of the wave in the speed `c` is used.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Real

/-- **A corrector for Lotka–Volterra waves.** -/
theorem exists_lvCorrector {d r a β c lam Lam : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 < β) (hsum : lam + Lam = c)
    (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam)
    (h : IsLVTravelingWave d r a β c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ)
    {κ C ξs : ℝ} (hκ : 0 < κ)
    (hb : ∀ ξ, ξs ≤ ξ → κ * Real.exp (-(lam * ξ)) ≤ U ξ ∧ U ξ ≤ C * Real.exp (-(lam * ξ))) :
    ∃ P Q : ℝ → ℝ, ContDiff ℝ 2 P ∧ ContDiff ℝ 2 Q ∧
      (∀ ξ, deriv (deriv P) ξ + c * deriv P ξ + (1 - 2 * U ξ - a * V ξ) * P ξ
        - a * U ξ * Q ξ = deriv U ξ) ∧
      (∀ ξ, d * deriv (deriv Q) ξ + c * deriv Q ξ + r * (1 - 2 * V ξ - β * U ξ) * Q ξ
        - r * β * V ξ * P ξ = deriv V ξ) ∧
      (∀ ξ, -1 ≤ ξ → P ξ < 0) ∧ (∀ ξ, -1 ≤ ξ → ξ ≤ 1 → 0 < Q ξ) ∧
      ∃ C₀, ∀ ξ, -1 ≤ ξ →
        U ξ + |P ξ| + |deriv P ξ| ≤ C₀ * (1 + |ξ|) * -deriv U ξ ∧
        (1 - V ξ) + |Q ξ| + |deriv Q ξ| ≤ C₀ * (1 + |ξ|) * deriv V ξ := by
  obtain ⟨γ, ρ, hγ, hρ, hdc, hdr, ⟨a₀, ε, K₁, ξ₁, ha₀, hε, hT1⟩, ⟨ξ₂, k, K₂, hk, hT2⟩,
      ⟨K₄, hK₄, hT4⟩⟩ := lvWave_tail_asymptotics hd hr ha0 ha1 hβ hsum hprod hlam hLam h hmono hκ hb
  obtain ⟨X, κ₀, Cc, hX, hκ₀, hneg, Pt, Pt₁, Pt₂, Qt, Qt₁, Qt₂, hP, hP₁, cP₂, hQ, hQ₁, cQ₂,
      eP, eQ, hbd, ξ₃, hξ₃⟩ :=
    exists_corrector_alongWave hd hr ha0 ha1 hβ hsum hprod hlam hLam h hmono hγ hρ hdc hdr
      (fun ξ hξ => (hb ξ hξ).2) ha₀ hε (fun ξ hξ => (hT1 ξ hξ).2)
      (fun ξ hξ => ⟨(hT2 ξ hξ).2.1, (hT2 ξ hξ).2.2.1⟩)
  have hCc : 0 ≤ Cc :=
    nonneg_of_le_mul_exp (by positivity) (weightP_pos hX) (hbd X le_rfl).1
  -- regularity
  obtain ⟨-, hU2⟩ := hasDerivAt_of_contDiff_two h.1
  obtain ⟨-, hV2⟩ := hasDerivAt_of_contDiff_two h.2.1
  obtain ⟨hU3, hV3⟩ := lvWave_contDiff_three hd h
  have cU : Continuous U := h.1.continuous
  have cV : Continuous V := h.2.1.continuous
  have cU' : Continuous (deriv U) := h.1.continuous_deriv (by norm_num)
  have cV' : Continuous (deriv V) := h.2.1.continuous_deriv (by norm_num)
  have cU'' : Continuous (deriv (deriv U)) :=
    continuous_iff_continuousAt.2 fun x => (hU3 x).continuousAt
  have cV'' : Continuous (deriv (deriv V)) :=
    continuous_iff_continuousAt.2 fun x => (hV3 x).continuousAt
  have cPt : Continuous Pt := continuous_iff_continuousAt.2 fun x => (hP x).continuousAt
  have cPt₁ : Continuous Pt₁ := continuous_iff_continuousAt.2 fun x => (hP₁ x).continuousAt
  have cQt : Continuous Qt := continuous_iff_continuousAt.2 fun x => (hQ x).continuousAt
  have cQt₁ : Continuous Qt₁ := continuous_iff_continuousAt.2 fun x => (hQ₁ x).continuousAt
  have cU3 : Continuous fun ξ => -c * deriv (deriv U) ξ -
      (deriv U ξ * (1 - U ξ - a * V ξ) + U ξ * (-deriv U ξ - a * deriv V ξ)) := by fun_prop
  have cV3 : Continuous fun ξ => (-c * deriv (deriv V) ξ -
      r * (deriv V ξ * (1 - V ξ - β * U ξ) + V ξ * (-deriv V ξ - β * deriv U ξ))) / d := by
    fun_prop
  -- the multiple of the translation mode
  obtain ⟨ξ₅, h5X, h53, h52, h51⟩ : ∃ ξ₅ : ℝ, X ≤ ξ₅ ∧ ξ₃ ≤ ξ₅ ∧ ξ₂ ≤ ξ₅ ∧ 1 ≤ ξ₅ :=
    ⟨max (max X ξ₃) (max ξ₂ 1), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨A₁, hA₁0, hA₁⟩ := exists_A (a := -1) (b := ξ₅) (by linarith) cPt
    (g := fun x => -deriv U x) (by fun_prop) fun x _ => neg_pos.2 (hmono x).1
  obtain ⟨A₂, hA₂0, hA₂⟩ := exists_A (a := -1) (b := 1) (by norm_num)
    (f := fun x => -Qt x) (by fun_prop) cV' fun x _ => (hmono x).2
  set A := max A₁ A₂
  have hA0 : 0 ≤ A := hA₁0.trans (le_max_left _ _)
  obtain ⟨cdP, dP, ddP⟩ := contDiff_two_lin A hU2 hU3 cU3 hP hP₁ cP₂
  obtain ⟨cdQ, dQ, ddQ⟩ := contDiff_two_lin A hV2 hV3 cV3 hQ hQ₁ cQ₂
  refine ⟨fun x => A * deriv U x + Pt x, fun x => A * deriv V x + Qt x, cdP, cdQ,
    fun ξ => ?_, fun ξ => ?_, fun ξ hξ => ?_, fun ξ hξ hξ1 => ?_, ?_⟩
  · rw [ddP, dP]
    obtain ⟨t1, -⟩ := lvWave_translationMode (d := d) (r := r) (a := a) (β := β) (c := c) (U := U)
      (V := V) hd ξ
    beta_reduce
    linear_combination A * t1 + eP ξ
  · rw [ddQ, dQ]
    obtain ⟨-, t2⟩ := lvWave_translationMode (d := d) (r := r) (a := a) (β := β) (c := c) (U := U)
      (V := V) hd ξ
    beta_reduce
    linear_combination A * t2 + eQ ξ
  · beta_reduce
    rcases le_or_gt ξ ξ₅ with hle | hgt
    · have := hA₁ A (le_max_left _ _) ξ ⟨hξ, hle⟩
      beta_reduce at this
      linarith
    · have h1 : A * deriv U ξ ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨hA0, (hmono ξ).1.le⟩)
      have h2 := hξ₃ ξ (by linarith)
      linarith
  · beta_reduce
    have := hA₂ A (le_max_right _ _) ξ ⟨hξ, hξ1⟩
    beta_reduce at this
    linarith
  · rw [dP, dQ]
    beta_reduce
    obtain ⟨KP, hKP, hP'⟩ := exists_le_mul_on_Ici (-1)
      (f := fun x => U x + |A * deriv U x + Pt x| + |A * deriv (deriv U) x + Pt₁ x|)
      (g := fun x => (1 + |x|) * -deriv U x) (by fun_prop) (by fun_prop)
      (fun x _ => mul_pos (by positivity) (neg_pos.2 (hmono x).1)) (X := ξ₅)
      (C := K₄ + A + A * K₄ + Cc / κ₀) fun x hx => by
        have hx0 : 0 ≤ x := by linarith
        have hT := hT4 x hx0
        have hb' := (hbd x (h5X.trans hx)).1
        unfold weightP at hb'
        exact evP (hmono x).1 hA0 hx0 hK₄ hCc hκ₀ hT.1 hT.2.2.2.2.2.1 hb'
          (by linarith [hneg x (h5X.trans hx)])
    obtain ⟨KQ, hKQ, hQ'⟩ := exists_le_mul_on_Ici (-1)
      (f := fun x => (1 - V x) + |A * deriv V x + Qt x| + |A * deriv (deriv V) x + Qt₁ x|)
      (g := fun x => (1 + |x|) * deriv V x) (by fun_prop) (by fun_prop)
      (fun x _ => mul_pos (by positivity) (hmono x).2) (X := ξ₅)
      (C := K₄ + A + A * K₄ + Cc / k) fun x hx => by
        have hx0 : 0 ≤ x := by linarith
        have hT := hT4 x hx0
        have hb' := (hbd x (h5X.trans hx)).2
        unfold weightQ at hb'
        exact evQ (hmono x).2 hA0 hx0 hK₄ hCc hk hT.2.2.1 hT.2.2.2.2.2.2 hb'
          (hT2 x (h52.trans hx)).1
    refine ⟨max KP KQ, fun ξ hξ => ⟨?_, ?_⟩⟩
    · have h1 := hP' ξ hξ
      have hg : 0 ≤ (1 + |ξ|) * -deriv U ξ :=
        (mul_pos (by positivity) (neg_pos.2 (hmono ξ).1)).le
      calc _ ≤ KP * ((1 + |ξ|) * -deriv U ξ) := h1
        _ ≤ max KP KQ * ((1 + |ξ|) * -deriv U ξ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hg
        _ = _ := by ring
    · have h1 := hQ' ξ hξ
      have hg : 0 ≤ (1 + |ξ|) * deriv V ξ := (mul_pos (by positivity) (hmono ξ).2).le
      calc _ ≤ KQ * ((1 + |ξ|) * deriv V ξ) := h1
        _ ≤ max KP KQ * ((1 + |ξ|) * deriv V ξ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hg
        _ = _ := by ring

end ReactionDiffusionLib.LV
