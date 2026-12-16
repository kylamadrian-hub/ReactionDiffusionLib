/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin

/-!
# Continuous partial derivatives give a `C¹` function

On an open set `U ⊆ ℝ^d = Fin d → ℝ`, a function whose derivatives along the coordinate lines
(`s ↦ g (update y i s)`) exist at every point of `U` and are continuous on `U` is Fréchet
differentiable on `U`, with derivative `h ↦ Σ_i h_i ∂_i g`, and is `C¹` on `U`.

This is the classical statement (e.g. Krylov, *Lectures on Elliptic and Parabolic Equations in
Sobolev Spaces*, GSM 96, uses it tacitly for the classes `C^{r,k+2r}`); it connects the
coordinate-line derivatives of `IsC12BarWitness` with Fréchet-derivative results.
Proof: telescoping along the coordinate path `x → x + h_0 e_0 → ⋯ → x + h` and the mean value
inequality on each coordinate segment.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open Set Filter Topology Metric

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coordinate path: the first `k` coordinates of `x` moved by `h`. -/
def coordPath (x h : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  fun i => if (i : ℕ) < k then x i + h i else x i

theorem coordPath_zero (x h : Fin d → ℝ) : coordPath x h 0 = x := by
  funext i; simp [coordPath]

theorem coordPath_last (x h : Fin d → ℝ) : coordPath x h d = x + h := by
  funext i; simp [coordPath, i.isLt]

theorem coordPath_apply_self (x h : Fin d → ℝ) (k : Fin d) : coordPath x h k k = x k := by
  simp [coordPath]

theorem coordPath_succ (x h : Fin d → ℝ) (k : Fin d) :
    coordPath x h ((k : ℕ) + 1) = Function.update (coordPath x h k) k (x k + h k) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [coordPath]
  · rw [Function.update_of_ne hi]
    have hne : (i : ℕ) ≠ k := fun h' => hi (Fin.ext h')
    simp only [coordPath]
    by_cases hlt : (i : ℕ) < k
    · simp [hlt, show (i : ℕ) < k + 1 by omega]
    · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]

/-- The derivative `h ↦ Σ_i h_i c_i` built from the partial derivatives `c_i`. -/
noncomputable def partialsCLM (c : Fin d → F) : (Fin d → ℝ) →L[ℝ] F :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (c i)

theorem partialsCLM_apply (c : Fin d → F) (h : Fin d → ℝ) :
    partialsCLM c h = ∑ i, h i • c i := by
  simp [partialsCLM]

theorem norm_partialsCLM_le (c : Fin d → F) : ‖partialsCLM c‖ ≤ ∑ i, ‖c i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    fun h => ?_
  rw [partialsCLM_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (norm_nonneg _)

theorem partialsCLM_sub (c c' : Fin d → F) :
    partialsCLM c - partialsCLM c' = partialsCLM (c - c') := by
  ext1 h
  simp [partialsCLM_apply, smul_sub, Finset.sum_sub_distrib]

/-- **Continuous partial derivatives give the Fréchet derivative.** -/
theorem hasFDerivAt_of_hasDerivAt_update {g : (Fin d → ℝ) → F} {g' : Fin d → (Fin d → ℝ) → F}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hg : ∀ i, ∀ y ∈ U, HasDerivAt (fun s => g (Function.update y i s)) (g' i y) (y i))
    (hc : ∀ i, ContinuousOn (g' i) U) {x : Fin d → ℝ} (hx : x ∈ U) :
    HasFDerivAt g (partialsCLM fun i => g' i x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc0
  set ε := c / (d + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ i, ‖g' i y - g' i x‖ ≤ ε := by
    refine Filter.Eventually.and (hU.mem_nhds hx : ∀ᶠ y in 𝓝 x, y ∈ U)
      (Filter.eventually_all.2 fun i => ?_)
    have hca := (hc i).continuousAt (hU.mem_nhds hx)
    filter_upwards [Metric.tendsto_nhds.1 hca ε hε] with y hy
    rw [← dist_eq_norm]; exact hy.le
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  have hgood : ∀ y, ‖y - x‖ ≤ ‖h‖ → y ∈ U ∧ ∀ i, ‖g' i y - g' i x‖ ≤ ε := fun y hy =>
    hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hy.trans_lt hh)
  -- one coordinate step
  have hterm : ∀ k : Fin d, ‖g (coordPath x h ((k : ℕ) + 1)) - g (coordPath x h k) -
      h k • g' k x‖ ≤ ε * ‖h‖ := by
    intro k
    set q := coordPath x h k with hq
    set S := uIcc (x k) (x k + h k) with hS
    have hyS : ∀ s ∈ S, ‖Function.update q k s - x‖ ≤ ‖h‖ := by
      intro s hs
      rw [hS] at hs
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      by_cases hik : i = k
      · subst hik
        rw [Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
        refine le_trans ?_ (norm_le_pi_norm h i)
        rw [Real.norm_eq_abs]
        rcases le_total 0 (h i) with h0 | h0
        · rw [uIcc_of_le (by linarith)] at hs
          rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg h0]; linarith [hs.2]
        · rw [uIcc_of_ge (by linarith)] at hs
          rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos h0]; linarith [hs.1]
      · rw [Pi.sub_apply, Function.update_of_ne hik]
        simp only [hq, coordPath]
        split_ifs
        · simpa using norm_le_pi_norm h i
        · simp
    let f : ℝ → F := fun s => g (Function.update q k s) - s • g' k x
    have hf : ∀ s ∈ S, HasDerivWithinAt f (g' k (Function.update q k s) - g' k x) S s := by
      intro s hs
      have hU' := (hgood _ (hyS s hs)).1
      have h1 := hg k _ hU'
      simp only [Function.update_idem, Function.update_self] at h1
      have h2 := (hasDerivAt_id s).smul_const (g' k x)
      simp only [id, one_smul] at h2
      exact (h1.sub h2).hasDerivWithinAt
    have hbound : ∀ s ∈ S, ‖g' k (Function.update q k s) - g' k x‖ ≤ ε := fun s hs =>
      (hgood _ (hyS s hs)).2 k
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbound
      (convex_uIcc _ _)
      (left_mem_uIcc : x k ∈ S) (right_mem_uIcc : x k + h k ∈ S)
    have hq0 : Function.update q k (x k) = q := by
      rw [← coordPath_apply_self x h k]; exact Function.update_eq_self _ _
    have heq : f (x k + h k) - f (x k) =
        g (coordPath x h ((k : ℕ) + 1)) - g (coordPath x h k) - h k • g' k x := by
      simp only [f, hq0, coordPath_succ]
      rw [add_smul]; abel
    rw [← heq]
    refine hmv.trans ?_
    rw [add_sub_cancel_left, Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h k) hε.le
  -- telescoping
  have hsum : g (x + h) - g x =
      ∑ k : Fin d, (g (coordPath x h ((k : ℕ) + 1)) - g (coordPath x h k)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => g (coordPath x h (k + 1)) - g (coordPath x h k)) d,
      Finset.sum_range_sub (fun k => g (coordPath x h k)), coordPath_last, coordPath_zero]
  rw [partialsCLM_apply, hsum, ← Finset.sum_sub_distrib]
  calc ‖∑ k : Fin d, (g (coordPath x h ((k : ℕ) + 1)) - g (coordPath x h k) - h k • g' k x)‖
      ≤ ∑ _k : Fin d, ε * ‖h‖ := norm_sum_le_of_le _ fun k _ => hterm k
    _ = d * ε * ‖h‖ := by simp [Finset.sum_const, mul_assoc]
    _ ≤ c * ‖h‖ := by
        gcongr
        rw [hεdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

/-- **Continuous partial derivatives give a `C¹` function** on an open set. -/
theorem contDiffOn_of_hasDerivAt_update {g : (Fin d → ℝ) → F} {g' : Fin d → (Fin d → ℝ) → F}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hg : ∀ i, ∀ y ∈ U, HasDerivAt (fun s => g (Function.update y i s)) (g' i y) (y i))
    (hc : ∀ i, ContinuousOn (g' i) U) : ContDiffOn ℝ 1 g U := by
  have hD := fun y (hy : y ∈ U) => hasFDerivAt_of_hasDerivAt_update hU hg hc hy
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun y hy => (hD y hy).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr ?_ fun y hy => (hD y hy).fderiv
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  have hfin : ∀ᶠ z in 𝓝[U] y, ∀ i, dist (g' i z) (g' i y) < ε / (d + 1) :=
    Filter.eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (hc i y hy) _ (by positivity)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1 hfin
  refine ⟨δ, hδ, fun z hz hzy => ?_⟩
  have hz' := hδU ⟨Metric.mem_ball.2 hzy, hz⟩
  rw [dist_eq_norm, partialsCLM_sub]
  refine (norm_partialsCLM_le _).trans_lt ?_
  calc ∑ i, ‖(fun i => g' i z) i - (fun i => g' i y) i‖ ≤ ∑ _i : Fin d, ε / (d + 1) :=
        Finset.sum_le_sum fun i _ => by
          have := hz' i; rw [dist_eq_norm] at this; exact this.le
    _ = d * (ε / (d + 1)) := by simp
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

end ReactionDiffusionLib.ParabolicSobolev

end
