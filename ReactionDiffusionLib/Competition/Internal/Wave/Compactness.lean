/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.Instances.Rat

/-!
# Compactness for sequences of functions on the line with a common Lipschitz bound

Two tools for passing to the limit in sequences of solutions of ordinary differential equations
with uniform bounds (the Arzelà–Ascoli theorem with a diagonal argument, in the form needed):

* a bounded sequence of functions `ℝ → E` with a common Lipschitz constant has a subsequence
  which converges at every point;
* if `f n → fL` and `(f n)' = g n → gL` pointwise on an interval, the `g n` are bounded there
  and `gL` is continuous, then `fL' = gL` in the interior.

## Main statements

* `exists_subseq_tendsto_of_lipschitzWith`
* `hasDerivAt_of_tendsto_of_abs_le`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology Metric
open scoped NNReal

/-- **Pointwise compactness.** A sequence of functions `F n : ℝ → E` with values in a fixed ball
of a proper metric space and a common Lipschitz constant has a subsequence which converges at
every point; the limit has the same Lipschitz constant. -/
theorem exists_subseq_tendsto_of_lipschitzWith {E : Type*} [MetricSpace E] [ProperSpace E]
    {K : ℝ≥0} {R : ℝ} {e₀ : E} (F : ℕ → ℝ → E) (hF : ∀ n, LipschitzWith K (F n))
    (hbd : ∀ n x, dist (F n x) e₀ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℝ → E, LipschitzWith K G ∧
      ∀ x, Tendsto (fun n => F (φ n) x) atTop (𝓝 (G x)) := by
  -- a subsequence which converges at the rational points
  have hcpt : IsCompact (Set.pi univ fun _ : ℚ => closedBall e₀ R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall e₀ R
  obtain ⟨g, -, φ, hφ, hg⟩ := hcpt.tendsto_subseq (x := fun n (q : ℚ) => F n q)
    fun n q _ => mem_closedBall.2 (hbd n q)
  have hq : ∀ q : ℚ, Tendsto (fun n => F (φ n) q) atTop (𝓝 (g q)) := fun q =>
    (tendsto_pi_nhds.1 hg) q
  -- at every real point the subsequence is a Cauchy sequence
  have hcauchy : ∀ x : ℝ, CauchySeq fun n => F (φ n) x := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hKδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (K : ℝ) * δ < ε / 3 := by
      refine ⟨ε / (3 * (K + 1)), by positivity, ?_⟩
      have hK1 : (0 : ℝ) < K + 1 := by positivity
      rw [show (K : ℝ) * (ε / (3 * (K + 1))) = ε / 3 * (K / (K + 1)) by field_simp]
      have : (K : ℝ) / (K + 1) < 1 := by
        rw [div_lt_one hK1]
        linarith
      nlinarith
    obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (show x < x + δ by linarith)
    have hdq : dist x q < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hq q).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 : dist (F (φ m) x) (F (φ m) q) ≤ K * δ :=
      ((hF (φ m)).dist_le_mul x q).trans (mul_le_mul_of_nonneg_left hdq.le K.coe_nonneg)
    have h2 : dist (F (φ n) q) (F (φ n) x) ≤ K * δ := by
      rw [dist_comm]
      exact ((hF (φ n)).dist_le_mul x q).trans (mul_le_mul_of_nonneg_left hdq.le K.coe_nonneg)
    have h3 := hN m hm n hn
    have h4 := dist_triangle4 (F (φ m) x) (F (φ m) q) (F (φ n) q) (F (φ n) x)
    linarith
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨φ, hφ, G, LipschitzWith.of_dist_le_mul fun x y => ?_, hG⟩
  exact le_of_tendsto' ((hG x).dist (hG y)) fun n => (hF (φ n)).dist_le_mul x y

/-- **Derivative of a pointwise limit.** If `(f n)' = g n` on `[x₁, x₂]` for large `n`, the
`g n` are continuous and bounded on `[x₁, x₂]` by a common constant, `f n → fL` and `g n → gL` at
every point of `[x₁, x₂]`, and `gL` is continuous, then `fL' = gL` on `(x₁, x₂)`. -/
theorem hasDerivAt_of_tendsto_of_abs_le {f g : ℕ → ℝ → ℝ} {fL gL : ℝ → ℝ} {x₁ x₂ C : ℝ}
    (hf : ∀ᶠ n in atTop, ∀ x ∈ Icc x₁ x₂, HasDerivAt (f n) (g n x) x)
    (hgc : ∀ n, Continuous (g n)) (hg : ∀ᶠ n in atTop, ∀ x ∈ Icc x₁ x₂, |g n x| ≤ C)
    (hflim : ∀ x ∈ Icc x₁ x₂, Tendsto (fun n => f n x) atTop (𝓝 (fL x)))
    (hglim : ∀ x ∈ Icc x₁ x₂, Tendsto (fun n => g n x) atTop (𝓝 (gL x)))
    (hgL : Continuous gL) {x : ℝ} (hx : x ∈ Ioo x₁ x₂) : HasDerivAt fL (gL x) x := by
  have hx₁₂ : x₁ ≤ x₂ := hx.1.le.trans hx.2.le
  -- the integral formula for the limit
  have hint : ∀ y ∈ Icc x₁ x₂, fL y = fL x₁ + ∫ t in x₁..y, gL t := by
    intro y hy
    have hsub : uIoc x₁ y ⊆ Icc x₁ x₂ := by
      rw [uIoc_of_le hy.1]
      exact fun t ht => ⟨ht.1.le, ht.2.trans hy.2⟩
    have h1 : Tendsto (fun n => ∫ t in x₁..y, g n t) atTop (𝓝 (∫ t in x₁..y, gL t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
        (Eventually.of_forall fun n => (hgc n).aestronglyMeasurable) ?_
        intervalIntegrable_const ?_
      · filter_upwards [hg] with n hn
        exact Eventually.of_forall fun t ht => hn t (hsub ht)
      · exact Eventually.of_forall fun t ht => hglim t (hsub ht)
    have h2 : ∀ᶠ n in atTop, ∫ t in x₁..y, g n t = f n y - f n x₁ := by
      filter_upwards [hf] with n hn
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hn t ?_)
        ((hgc n).intervalIntegrable _ _)
      rw [uIcc_of_le hy.1] at ht
      exact ⟨ht.1, ht.2.trans hy.2⟩
    have h3 : Tendsto (fun n => f n y - f n x₁) atTop (𝓝 (∫ t in x₁..y, gL t)) :=
      h1.congr' h2
    have h4 := tendsto_nhds_unique h3 ((hflim y hy).sub (hflim x₁ ⟨le_rfl, hx₁₂⟩))
    linarith
  have hd : HasDerivAt (fun y => fL x₁ + ∫ t in x₁..y, gL t) (gL x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hgL.intervalIntegrable _ _)
      (hgL.stronglyMeasurableAtFilter _ _) hgL.continuousAt).const_add (fL x₁)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using hint y hy

end ReactionDiffusionLib.Competition.Internal.Wave

end
