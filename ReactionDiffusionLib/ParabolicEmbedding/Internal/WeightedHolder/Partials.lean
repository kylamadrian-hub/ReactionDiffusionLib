/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Fréchet differentiability from continuous partial derivatives on `ℝⁿ`

If the partial derivatives `D_i f` of `f : ℝⁿ → ℝ` (derivatives along the coordinate lines)
exist on an open set `V` and are continuous there, then `f` is Fréchet differentiable on `V`
with derivative `h ↦ Σ_i h_i D_i f`. The proof is the classical one: move from `y` to `y + h`
one coordinate at a time and apply the mean value theorem on each coordinate segment.

## Main statements

* `hasFDerivAt_of_continuousOn_partials`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.WeightedHolder

open Set Filter Topology

variable {n : ℕ}

lemma euclidean_norm_le_of_abs_le {v w : EuclideanSpace ℝ (Fin n)} (h : ∀ j, |v j| ≤ |w j|) :
    ‖v‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  exact sq_le_sq.2 (h j)

/-- The vector `Σ_{i ∈ S} h_i e_i`. -/
def partialVec (h : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ S, h i • EuclideanSpace.single i (1 : ℝ)

lemma partialVec_apply (h : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) (j : Fin n) :
    partialVec h S j = if j ∈ S then h j else 0 := by
  classical
  simp [partialVec, Pi.single_apply, Finset.sum_ite_eq]

lemma partialVec_univ (h : EuclideanSpace ℝ (Fin n)) : partialVec h Finset.univ = h := by
  ext j
  simp [partialVec_apply]

lemma partialVec_insert (h : EuclideanSpace ℝ (Fin n)) {S : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ S) :
    partialVec h (insert a S) = partialVec h S + h a • EuclideanSpace.single a (1 : ℝ) := by
  rw [partialVec, Finset.sum_insert ha, add_comm]
  rfl

lemma norm_partialVec_add_le (h : EuclideanSpace ℝ (Fin n)) {S : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ S) {s : ℝ} (hs : |s| ≤ |h a|) :
    ‖partialVec h S + s • EuclideanSpace.single a (1 : ℝ)‖ ≤ ‖h‖ := by
  classical
  refine euclidean_norm_le_of_abs_le fun j => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, partialVec_apply, smul_eq_mul]
  simp only [EuclideanSpace.single]
  by_cases hj : j = a
  · subst hj
    simp [ha, hs]
  · by_cases hjS : j ∈ S <;> simp [hj, hjS]

lemma abs_le_of_mem_uIcc {s b : ℝ} (hs : s ∈ uIcc 0 b) : |s| ≤ |b| := by
  rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

/-- **Fréchet differentiability from continuous partial derivatives.** -/
theorem hasFDerivAt_of_continuousOn_partials {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V)
    (hf : ∀ i, ∀ y ∈ V,
      HasDerivAt (fun s : ℝ => f (y + s • EuclideanSpace.single i (1 : ℝ))) (g i y) 0)
    (hg : ∀ i, ContinuousOn (g i) V) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ V) :
    HasFDerivAt f (∑ i, g i y • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set ε := c / (n + 1) with hε_def
  have hε : 0 < ε := by positivity
  have hev : ∀ᶠ z in 𝓝 y, z ∈ V ∧ ∀ i, dist (g i z) (g i y) < ε := by
    refine (hV.eventually_mem hy).and (eventually_all.2 fun i => ?_)
    exact Metric.tendsto_nhds.1 ((hg i).continuousAt (hV.mem_nhds hy)) ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  -- coordinate-by-coordinate estimate
  have key : ∀ S : Finset (Fin n),
      |f (y + partialVec h S) - f y - ∑ i ∈ S, h i * g i y| ≤ ε * ∑ i ∈ S, |h i| := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [partialVec]
    | insert a S ha ih =>
      set p := y + partialVec h S
      have hmem : ∀ s ∈ uIcc 0 (h a), p + s • EuclideanSpace.single a (1 : ℝ) ∈ V ∧
          ∀ i, dist (g i (p + s • EuclideanSpace.single a (1 : ℝ))) (g i y) < ε := by
        intro s hs
        refine hball ?_
        rw [dist_eq_norm, show p + s • EuclideanSpace.single a (1 : ℝ) - y =
          partialVec h S + s • EuclideanSpace.single a (1 : ℝ) by simp only [p]; abel]
        exact (norm_partialVec_add_le h ha (abs_le_of_mem_uIcc hs)).trans_lt hh
      have hderiv : ∀ s ∈ uIcc 0 (h a),
          HasDerivWithinAt (fun r : ℝ => f (p + r • EuclideanSpace.single a (1 : ℝ)) - r * g a y)
            (g a (p + s • EuclideanSpace.single a (1 : ℝ)) - g a y) (uIcc 0 (h a)) s := by
        intro s hs
        have h0 := hf a _ (hmem s hs).1
        have h1 : HasDerivAt (fun r : ℝ => f (p + s • EuclideanSpace.single a (1 : ℝ) +
            (r - s) • EuclideanSpace.single a (1 : ℝ)))
            (g a (p + s • EuclideanSpace.single a (1 : ℝ))) s := by
          have := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h0)
          simpa using this
        have h2 : (fun r : ℝ => f (p + s • EuclideanSpace.single a (1 : ℝ) +
            (r - s) • EuclideanSpace.single a (1 : ℝ))) =
            fun r : ℝ => f (p + r • EuclideanSpace.single a (1 : ℝ)) := by
          funext r
          congr 1
          rw [add_assoc, ← add_smul]
          congr 2
          ring
        rw [h2] at h1
        exact (h1.sub ((hasDerivAt_id s).mul_const (g a y) |>.congr_deriv (by simp))
          ).hasDerivWithinAt
      have hbd : ∀ s ∈ uIcc 0 (h a),
          ‖g a (p + s • EuclideanSpace.single a (1 : ℝ)) - g a y‖ ≤ ε := fun s hs =>
        (by simpa [dist_eq_norm] using ((hmem s hs).2 a).le)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
        (convex_uIcc 0 (h a)) left_mem_uIcc right_mem_uIcc
      simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at hmvt
      rw [partialVec_insert h ha, Finset.sum_insert ha, Finset.sum_insert ha, mul_add]
      have heq : f (y + (partialVec h S + h a • EuclideanSpace.single a (1 : ℝ))) - f y -
          (h a * g a y + ∑ i ∈ S, h i * g i y) =
          (f (p + h a • EuclideanSpace.single a (1 : ℝ)) - h a * g a y - f p) +
            (f (y + partialVec h S) - f y - ∑ i ∈ S, h i * g i y) := by
        simp only [p, add_assoc]; ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      simpa [abs_sub_comm] using hmvt
  have hlin : (∑ i, g i y • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) h =
      ∑ i, h i * g i y := by
    simp [mul_comm]
  have hsum : ∑ i, |h i| ≤ n * ‖h‖ := by
    calc ∑ i, |h i| ≤ ∑ _i : Fin n, ‖h‖ :=
          Finset.sum_le_sum fun i _ => by simpa using PiLp.norm_apply_le h i
      _ = n * ‖h‖ := by simp
  have := key Finset.univ
  rw [partialVec_univ, ← hlin] at this
  rw [Real.norm_eq_abs]
  refine this.trans ?_
  calc ε * ∑ i, |h i| ≤ ε * (n * ‖h‖) := mul_le_mul_of_nonneg_left hsum hε.le
    _ ≤ c * ‖h‖ := by
      rw [hε_def, ← mul_assoc, div_mul_eq_mul_div]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (by positivity)]
      nlinarith

end ReactionDiffusionLib.ParabolicEmbedding.WeightedHolder

end
