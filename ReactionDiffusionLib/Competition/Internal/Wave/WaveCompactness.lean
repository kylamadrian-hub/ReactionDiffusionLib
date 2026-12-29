/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.Compactness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Compactness for solutions of the Lotka–Volterra wave system

A sequence of solutions `(U n, V n)` of the wave system
`U'' + c U' + U(1 − U − aV) = 0`, `d V'' + c V' + r V(1 − V − bU) = 0` on half-lines
`(−∞, L n]`, with speeds `c n → c` and bounds for `U`, `V` and their first and second
derivatives which do not depend on `n`, has a subsequence which converges, together with the
first derivatives, at every point of every half-line `(−∞, M]` contained in almost all of the
half-lines `(−∞, L n]`; the limit solves the system with speed `c` on `(−∞, M)`.

The limit is described by four continuous functions `(U, P, V, Q)` with `U' = P`, `V' = Q`
(`IsLVSolOn`), so that nothing is said about derivatives at the end point `M`.

## Main definitions

* `IsLVSolOn`: the wave system as a first-order system on a set.

## Main statements

* `exists_lvLimit`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-- The functions `(U, P, V, Q)` solve the wave system of the Lotka–Volterra competition system
on the set `S`, written as a first-order system: `U' = P`, `P' = −cP − U(1 − U − aV)`,
`V' = Q`, `Q' = (−cQ − rV(1 − V − bU))/d` at every point of `S`. -/
@[expose] def IsLVSolOn (d r a b c : ℝ) (S : Set ℝ) (U P V Q : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, HasDerivAt U (P x) x ∧ HasDerivAt P (-(c * P x) - U x * (1 - U x - a * V x)) x ∧
    HasDerivAt V (Q x) x ∧ HasDerivAt Q ((-(c * Q x) - r * V x * (1 - V x - b * U x)) / d) x

/-- A differentiable function whose derivative is bounded by `C` on `(−∞, L]`, composed with
`x ↦ min x L`, is Lipschitz with constant `C`. -/
private theorem lipschitzWith_comp_min {f : ℝ → ℝ} {C L : ℝ} (hC : 0 ≤ C)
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

/-- **Compactness for the wave system.** Let `(U n, V n)` solve the Lotka–Volterra wave system
with speed `c n` on `(−∞, L n]`, with `|U|, |V|, |U'|, |U''|, |V'|, |V''| ≤ C` there, and
`c n → c`. Then there are a subsequence and continuous functions `(U, P, V, Q)` such that for
every `M` with `M ≤ L n` along the subsequence eventually: `U n → U`, `(U n)' → P`, `V n → V`,
`(V n)' → Q` at every point of `(−∞, M]`, and `(U, P, V, Q)` solves the wave system with speed
`c` on `(−∞, M)`. -/
theorem exists_lvLimit {d r a b C cL : ℝ} (hd : 0 < d) {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 cL)) (U V : ℕ → ℝ → ℝ) (L : ℕ → ℝ)
    (hU : ∀ n, Differentiable ℝ (U n)) (hU' : ∀ n, Differentiable ℝ (deriv (U n)))
    (hV : ∀ n, Differentiable ℝ (V n)) (hV' : ∀ n, Differentiable ℝ (deriv (V n)))
    (hbd : ∀ n, ∀ x ≤ L n, |U n x| ≤ C ∧ |V n x| ≤ C ∧ |deriv (U n) x| ≤ C ∧
      |deriv (deriv (U n)) x| ≤ C ∧ |deriv (V n) x| ≤ C ∧ |deriv (deriv (V n)) x| ≤ C)
    (hUeq : ∀ n, ∀ x ≤ L n, deriv (deriv (U n)) x + c n * deriv (U n) x +
      U n x * (1 - U n x - a * V n x) = 0)
    (hVeq : ∀ n, ∀ x ≤ L n, d * deriv (deriv (V n)) x + c n * deriv (V n) x +
      r * V n x * (1 - V n x - b * U n x) = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ UL P VL Q : ℝ → ℝ, Continuous UL ∧ Continuous P ∧
      Continuous VL ∧ Continuous Q ∧ ∀ M : ℝ, (∀ᶠ n in atTop, M ≤ L (φ n)) →
        (∀ x ≤ M, Tendsto (fun n => U (φ n) x) atTop (𝓝 (UL x)) ∧
          Tendsto (fun n => deriv (U (φ n)) x) atTop (𝓝 (P x)) ∧
          Tendsto (fun n => V (φ n) x) atTop (𝓝 (VL x)) ∧
          Tendsto (fun n => deriv (V (φ n)) x) atTop (𝓝 (Q x))) ∧
        IsLVSolOn d r a b cL (Iio M) UL P VL Q := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbd 0 (L 0) le_rfl).1
  -- a subsequence of the functions cut off at `L n` which converges at every point
  have hlip : ∀ n, LipschitzWith C.toNNReal fun x : ℝ => (U n (min x (L n)),
      deriv (U n) (min x (L n)), V n (min x (L n)), deriv (V n) (min x (L n))) := by
    intro n
    have h1 := lipschitzWith_comp_min hC (hU n) fun x hx => (hbd n x hx).2.2.1
    have h2 := lipschitzWith_comp_min hC (hU' n) fun x hx => (hbd n x hx).2.2.2.1
    have h3 := lipschitzWith_comp_min hC (hV n) fun x hx => (hbd n x hx).2.2.2.2.1
    have h4 := lipschitzWith_comp_min hC (hV' n) fun x hx => (hbd n x hx).2.2.2.2.2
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
        U (φ n) y * (1 - U (φ n) y - a * V (φ n) y))
      (gL := fun y => -(cL * (G y).2.1) - (G y).1 * (1 - (G y).1 - a * (G y).2.2.1)) (C := C)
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
      rwa [show -(c (φ n) * deriv (U (φ n)) y) - U (φ n) y * (1 - U (φ n) y - a * V (φ n) y) =
        deriv (deriv (U (φ n))) y by linarith]
    · obtain ⟨h1, h2, h3, -⟩ := hlim y hy.2
      exact (hcφ.mul h2).neg.sub (h1.mul ((tendsto_const_nhds.sub h1).sub (h3.const_mul a)))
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
        r * V (φ n) y * (1 - V (φ n) y - b * U (φ n) y)) / d)
      (gL := fun y => (-(cL * (G y).2.2.2) -
        r * (G y).2.2.1 * (1 - (G y).2.2.1 - b * (G y).1)) / d) (C := C)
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
        r * V (φ n) y * (1 - V (φ n) y - b * U (φ n) y)) / d = deriv (deriv (V (φ n))) y by
        rw [div_eq_iff hd.ne']
        linarith]
    · obtain ⟨h1, -, h3, h4⟩ := hlim y hy.2
      exact ((hcφ.mul h4).neg.sub ((h3.const_mul r).mul
        ((tendsto_const_nhds.sub h3).sub (h1.const_mul b)))).div_const d

end ReactionDiffusionLib.Competition.Internal.Wave

end
