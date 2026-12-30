/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.WaveCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Compactness for the Lotka–Volterra wave system with varying parameters

Adapted from `ReactionDiffusionLib.Competition.Internal.Wave.exists_lvLimit` (same proof): the
coefficients `(r, a, b)` may vary along the sequence and converge. Used by the lower
semicontinuity of the minimal wave speed in the parameters (`SpeedLowerSemicont`).

## Main statements

* `exists_lvLimit_params`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib.Competition.Internal.Wave

/-- A differentiable function whose derivative is bounded by `C` on `(−∞, L]`, composed with
`x ↦ min x L`, is Lipschitz with constant `C`. -/
private theorem lipschitzWith_comp_min' {f : ℝ → ℝ} {C L : ℝ} (hC : 0 ≤ C)
    (hf : Differentiable ℝ f) (hbd : ∀ x ≤ L, |deriv f x| ≤ C) :
    LipschitzWith C.toNNReal fun x => f (min x L) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hC]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Iic L) (C := C)
    (fun z _ => hf z) (fun z hz => by simpa using hbd z hz) (convex_Iic L)
    (min_le_right y L) (min_le_right x L)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (abs_min_sub_min_le_max x L y L).trans (by simp)

/-- **Compactness for the wave system with varying parameters** (copy of `exists_lvLimit`
with `r n → rL`, `a n → aL`, `b n → bL`). Let `(U n, V n)` solve the Lotka–Volterra wave system
with speed `c n` on `(−∞, L n]`, with `|U|, |V|, |U'|, |U''|, |V'|, |V''| ≤ C` there, and
`c n → c`. Then there are a subsequence and continuous functions `(U, P, V, Q)` such that for
every `M` with `M ≤ L n` along the subsequence eventually: `U n → U`, `(U n)' → P`, `V n → V`,
`(V n)' → Q` at every point of `(−∞, M]`, and `(U, P, V, Q)` solves the wave system with speed
`c` on `(−∞, M)`. -/
theorem exists_lvLimit_params {d C cL rL aL bL : ℝ} (hd : 0 < d) {c r a b : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 cL)) (hra : Tendsto r atTop (𝓝 rL))
    (haa : Tendsto a atTop (𝓝 aL)) (hba : Tendsto b atTop (𝓝 bL)) (U V : ℕ → ℝ → ℝ) (L : ℕ → ℝ)
    (hU : ∀ n, Differentiable ℝ (U n)) (hU' : ∀ n, Differentiable ℝ (deriv (U n)))
    (hV : ∀ n, Differentiable ℝ (V n)) (hV' : ∀ n, Differentiable ℝ (deriv (V n)))
    (hbd : ∀ n, ∀ x ≤ L n, |U n x| ≤ C ∧ |V n x| ≤ C ∧ |deriv (U n) x| ≤ C ∧
      |deriv (deriv (U n)) x| ≤ C ∧ |deriv (V n) x| ≤ C ∧ |deriv (deriv (V n)) x| ≤ C)
    (hUeq : ∀ n, ∀ x ≤ L n, deriv (deriv (U n)) x + c n * deriv (U n) x +
      U n x * (1 - U n x - a n * V n x) = 0)
    (hVeq : ∀ n, ∀ x ≤ L n, d * deriv (deriv (V n)) x + c n * deriv (V n) x +
      r n * V n x * (1 - V n x - b n * U n x) = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ UL P VL Q : ℝ → ℝ, Continuous UL ∧ Continuous P ∧
      Continuous VL ∧ Continuous Q ∧ ∀ M : ℝ, (∀ᶠ n in atTop, M ≤ L (φ n)) →
        (∀ x ≤ M, Tendsto (fun n => U (φ n) x) atTop (𝓝 (UL x)) ∧
          Tendsto (fun n => deriv (U (φ n)) x) atTop (𝓝 (P x)) ∧
          Tendsto (fun n => V (φ n) x) atTop (𝓝 (VL x)) ∧
          Tendsto (fun n => deriv (V (φ n)) x) atTop (𝓝 (Q x))) ∧
        IsLVSolOn d rL aL bL cL (Iio M) UL P VL Q := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbd 0 (L 0) le_rfl).1
  -- a subsequence of the functions cut off at `L n` which converges at every point
  have hlip : ∀ n, LipschitzWith C.toNNReal fun x : ℝ => (U n (min x (L n)),
      deriv (U n) (min x (L n)), V n (min x (L n)), deriv (V n) (min x (L n))) := by
    intro n
    have h1 := lipschitzWith_comp_min' hC (hU n) fun x hx => (hbd n x hx).2.2.1
    have h2 := lipschitzWith_comp_min' hC (hU' n) fun x hx => (hbd n x hx).2.2.2.1
    have h3 := lipschitzWith_comp_min' hC (hV n) fun x hx => (hbd n x hx).2.2.2.2.1
    have h4 := lipschitzWith_comp_min' hC (hV' n) fun x hx => (hbd n x hx).2.2.2.2.2
    simpa using h1.prodMk (h2.prodMk (h3.prodMk h4))
  obtain ⟨φ, hφ, G, hGlip, hG⟩ := exists_subseq_tendsto_of_lipschitzWith (R := C) (e₀ := 0)
    (fun n (x : ℝ) => (U n (min x (L n)), deriv (U n) (min x (L n)), V n (min x (L n)),
      deriv (V n) (min x (L n)))) hlip (by
      intro n x
      have h := hbd n (min x (L n)) (min_le_right _ _)
      rw [dist_zero_right]
      simp only [Prod.norm_mk, Real.norm_eq_abs, max_le_iff]
      exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1⟩)
  have hGc := hGlip.continuous
  have hULc : Continuous fun x => (G x).1 := continuous_fst.comp hGc
  have hPc : Continuous fun x => (G x).2.1 := continuous_fst.comp (continuous_snd.comp hGc)
  have hVLc : Continuous fun x => (G x).2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hGc))
  have hQc : Continuous fun x => (G x).2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hGc))
  refine ⟨φ, hφ, fun x => (G x).1, fun x => (G x).2.1, fun x => (G x).2.2.1,
    fun x => (G x).2.2.2, hULc, hPc, hVLc, hQc, fun M hM => ?_⟩
  -- convergence on `(−∞, M]`
  have hlim : ∀ x ≤ M, Tendsto (fun n => U (φ n) x) atTop (𝓝 (G x).1) ∧
      Tendsto (fun n => deriv (U (φ n)) x) atTop (𝓝 (G x).2.1) ∧
      Tendsto (fun n => V (φ n) x) atTop (𝓝 (G x).2.2.1) ∧
      Tendsto (fun n => deriv (V (φ n)) x) atTop (𝓝 (G x).2.2.2) := by
    intro x hx
    have hmin : ∀ᶠ n in atTop, min x (L (φ n)) = x := hM.mono fun n hn =>
      min_eq_left (hx.trans hn)
    have h0 := hG x
    have h1 := (continuous_fst.tendsto (G x)).comp h0
    have h2 := (continuous_fst.tendsto (G x).2).comp ((continuous_snd.tendsto (G x)).comp h0)
    have h3 := (continuous_fst.tendsto (G x).2.2).comp ((continuous_snd.tendsto (G x).2).comp
      ((continuous_snd.tendsto (G x)).comp h0))
    have h4 := (continuous_snd.tendsto (G x).2.2).comp ((continuous_snd.tendsto (G x).2).comp
      ((continuous_snd.tendsto (G x)).comp h0))
    exact ⟨h1.congr' (hmin.mono fun n hn => by simp [hn]),
      h2.congr' (hmin.mono fun n hn => by simp [hn]),
      h3.congr' (hmin.mono fun n hn => by simp [hn]),
      h4.congr' (hmin.mono fun n hn => by simp [hn])⟩
  refine ⟨hlim, fun x hx => ?_⟩
  rw [mem_Iio] at hx
  have hxI : x ∈ Ioo (x - 1) M := ⟨by linarith, hx⟩
  have hcφ : Tendsto (fun n => c (φ n)) atTop (𝓝 cL) := hc.comp hφ.tendsto_atTop
  have hrφ : Tendsto (fun n => r (φ n)) atTop (𝓝 rL) := hra.comp hφ.tendsto_atTop
  have haφ : Tendsto (fun n => a (φ n)) atTop (𝓝 aL) := haa.comp hφ.tendsto_atTop
  have hbφ : Tendsto (fun n => b (φ n)) atTop (𝓝 bL) := hba.comp hφ.tendsto_atTop
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `U' = P`
    exact hasDerivAt_of_tendsto_of_abs_le (f := fun n => U (φ n))
      (g := fun n => deriv (U (φ n))) (C := C)
      (Eventually.of_forall fun n y _ => (hU (φ n) y).hasDerivAt)
      (fun n => (hU' (φ n)).continuous)
      (hM.mono fun n hn y hy => (hbd (φ n) y (hy.2.trans hn)).2.2.1)
      (fun y hy => (hlim y hy.2).1) (fun y hy => (hlim y hy.2).2.1) hPc hxI
  · -- `P' = −cP − U(1 − U − aV)`
    refine hasDerivAt_of_tendsto_of_abs_le (f := fun n => deriv (U (φ n)))
      (g := fun n y => -(c (φ n) * deriv (U (φ n)) y) -
        U (φ n) y * (1 - U (φ n) y - a (φ n) * V (φ n) y))
      (gL := fun y => -(cL * (G y).2.1) - (G y).1 * (1 - (G y).1 - aL * (G y).2.2.1)) (C := C)
      (hM.mono fun n hn y hy => ?_) (fun n => ?_) (hM.mono fun n hn y hy => ?_)
      (fun y hy => (hlim y hy.2).2.1) (fun y hy => ?_) (by fun_prop) hxI
    · have h := hUeq (φ n) y (hy.2.trans hn)
      convert (hU' (φ n) y).hasDerivAt using 1
      linarith
    · have h1 := (hU (φ n)).continuous
      have h2 := (hU' (φ n)).continuous
      have h3 := (hV (φ n)).continuous
      fun_prop
    · have h := hUeq (φ n) y (hy.2.trans hn)
      have h' := (hbd (φ n) y (hy.2.trans hn)).2.2.2.1
      rwa [show -(c (φ n) * deriv (U (φ n)) y) -
        U (φ n) y * (1 - U (φ n) y - a (φ n) * V (φ n) y) = deriv (deriv (U (φ n))) y by linarith]
    · obtain ⟨h1, h2, h3, -⟩ := hlim y hy.2
      exact (hcφ.mul h2).neg.sub (h1.mul ((tendsto_const_nhds.sub h1).sub (haφ.mul h3)))
  · -- `V' = Q`
    exact hasDerivAt_of_tendsto_of_abs_le (f := fun n => V (φ n))
      (g := fun n => deriv (V (φ n))) (C := C)
      (Eventually.of_forall fun n y _ => (hV (φ n) y).hasDerivAt)
      (fun n => (hV' (φ n)).continuous)
      (hM.mono fun n hn y hy => (hbd (φ n) y (hy.2.trans hn)).2.2.2.2.1)
      (fun y hy => (hlim y hy.2).2.2.1) (fun y hy => (hlim y hy.2).2.2.2) hQc hxI
  · -- `Q' = (−cQ − rV(1 − V − bU))/d`
    refine hasDerivAt_of_tendsto_of_abs_le (f := fun n => deriv (V (φ n)))
      (g := fun n y => (-(c (φ n) * deriv (V (φ n)) y) -
        r (φ n) * V (φ n) y * (1 - V (φ n) y - b (φ n) * U (φ n) y)) / d)
      (gL := fun y => (-(cL * (G y).2.2.2) -
        rL * (G y).2.2.1 * (1 - (G y).2.2.1 - bL * (G y).1)) / d) (C := C)
      (hM.mono fun n hn y hy => ?_) (fun n => ?_) (hM.mono fun n hn y hy => ?_)
      (fun y hy => (hlim y hy.2).2.2.2) (fun y hy => ?_) (by fun_prop) hxI
    · have h := hVeq (φ n) y (hy.2.trans hn)
      convert (hV' (φ n) y).hasDerivAt using 1
      rw [div_eq_iff hd.ne']
      linarith
    · have h1 := (hU (φ n)).continuous
      have h2 := (hV' (φ n)).continuous
      have h3 := (hV (φ n)).continuous
      fun_prop
    · have h := hVeq (φ n) y (hy.2.trans hn)
      have h' := (hbd (φ n) y (hy.2.trans hn)).2.2.2.2.2
      rwa [show (-(c (φ n) * deriv (V (φ n)) y) -
        r (φ n) * V (φ n) y * (1 - V (φ n) y - b (φ n) * U (φ n) y)) / d =
          deriv (deriv (V (φ n))) y by
        rw [div_eq_iff hd.ne']
        linarith]
    · obtain ⟨h1, -, h3, h4⟩ := hlim y hy.2
      exact ((hcφ.mul h4).neg.sub ((hrφ.mul h3).mul
        ((tendsto_const_nhds.sub h3).sub (hbφ.mul h1)))).div_const d

end GirardinLam.Internal

end
