/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The explicit solution of the logistic ODE

For `0 < c ≤ k`, the function `ρ(t) = k / (1 + (k/c − 1) e^{−kt})` (`logisticSol k c`) solves the
logistic equation `ρ' = ρ(k − ρ)` with `ρ(0) = c` (`hasDerivAt_logisticSol`, `logisticSol_zero`). It
satisfies `0 < ρ ≤ k` (`logisticSol_pos`, `logisticSol_le`), is continuous
(`continuous_logisticSol`) and `ρ(t) → k` as `t → ∞` (`tendsto_logisticSol`). It is used as a
spatially homogeneous subsolution of KPP-type equations.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- The logistic profile `ρ(t) = k / (1 + (k/c − 1) e^{−kt})`: `ρ' = ρ(k − ρ)`, `ρ(0) = c`,
`ρ → k`. -/
@[expose] noncomputable def logisticSol (k c t : ℝ) : ℝ := k /
    (1 + (k / c - 1) * Real.exp (-(k * t)))

lemma logisticSol_den_pos {k c : ℝ} (hc : 0 < c) (hck : c ≤ k) (t : ℝ) :
    0 < 1 + (k / c - 1) * Real.exp (-(k * t)) := by
  have : 0 ≤ k / c - 1 := by rw [sub_nonneg, le_div_iff₀ hc]; linarith
  positivity

lemma logisticSol_pos {k c : ℝ} (hc : 0 < c) (hck : c ≤ k) (t : ℝ) : 0 < logisticSol k c t :=
  div_pos (hc.trans_le hck) (logisticSol_den_pos hc hck t)

lemma logisticSol_le {k c : ℝ} (hc : 0 < c) (hck : c ≤ k) (t : ℝ) : logisticSol k c t ≤ k := by
  have : 0 ≤ k / c - 1 := by rw [sub_nonneg, le_div_iff₀ hc]; linarith
  unfold logisticSol
  rw [div_le_iff₀ (logisticSol_den_pos hc hck t)]
  have h1 : 0 ≤ (k / c - 1) * Real.exp (-(k * t)) := by positivity
  nlinarith [hc.trans_le hck]

lemma logisticSol_zero {k c : ℝ} (hc : 0 < c) (hck : c ≤ k) : logisticSol k c 0 = c := by
  have hk := (hc.trans_le hck).ne'
  unfold logisticSol
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, add_sub_cancel]
  field_simp

lemma hasDerivAt_logisticSol {k c : ℝ} (hc : 0 < c) (hck : c ≤ k) (t : ℝ) :
    HasDerivAt (logisticSol k c) (logisticSol k c t * (k - logisticSol k c t)) t := by
  have h1 : HasDerivAt (fun t => -(k * t)) (-k) t :=
    (((hasDerivAt_id' t).const_mul k).neg).congr_deriv (by ring)
  have hD : HasDerivAt (fun t => 1 + (k / c - 1) * Real.exp (-(k * t)))
      ((k / c - 1) * (Real.exp (-(k * t)) * (-k))) t :=
    (h1.exp.const_mul (k / c - 1)).const_add 1
  have key : HasDerivAt (logisticSol k c)
      ((0 * (1 + (k / c - 1) * Real.exp (-(k * t))) -
        k * ((k / c - 1) * (Real.exp (-(k * t)) * (-k)))) /
        (1 + (k / c - 1) * Real.exp (-(k * t))) ^ 2) t :=
    (hasDerivAt_const t k).div hD (logisticSol_den_pos hc hck t).ne'
  convert key using 1
  have hD0 := (logisticSol_den_pos hc hck t).ne'
  unfold logisticSol
  field_simp
  ring

lemma continuous_logisticSol {k c : ℝ} (hc : 0 < c) (hck : c ≤ k) : Continuous (logisticSol k c) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_logisticSol hc hck t).continuousAt

lemma tendsto_logisticSol {k c : ℝ} (hc : 0 < c) (hck : c ≤ k) :
    Tendsto (logisticSol k c) atTop (𝓝 k) := by
  have hk : 0 < k := hc.trans_le hck
  have h1 : Tendsto (fun t => Real.exp (-(k * t))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)
  have h2 : Tendsto (fun t => 1 + (k / c - 1) * Real.exp (-(k * t))) atTop (𝓝 1) := by
    simpa using (h1.const_mul (k / c - 1)).const_add 1
  have h3 : Tendsto (logisticSol k c) atTop (𝓝 (k / 1)) :=
    (tendsto_const_nhds (x := k)).div h2 one_ne_zero
  rwa [div_one] at h3

end ReactionDiffusionLib.ODE
