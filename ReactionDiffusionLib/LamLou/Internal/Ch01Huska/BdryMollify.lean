/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongABP
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.MollifyClassical

/-!
# Uniform convergence of the mollified spatial gradient (internal)

For `u ∈ W^{2,1}_p(Q)` (`Q` open) whose spatial slices are differentiable on `Q` with a
derivative `Du` continuous on `Q`, the spatial derivatives of the mollifications
`ū_k = mollify k ((interior Q).indicator u)` converge to `Du` uniformly on every compact
`K ⊆ Q`: the weak derivative `u_{x_i}` agrees a.e. with the classical one
(`TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv`), so the mollified derivative fields are
mollifications of the continuous functions `Du(·) eᵢ`
(`Ch01KS.eventually_abs_mollify_sub_le`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.eventually_norm_fderiv_mollify_sub_le`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.ParabolicEmbedding.Bounded ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology Convolution

variable {n : ℕ}

/-- `‖L‖ ≤ ∑ᵢ |L eᵢ|` for a linear functional on `ℝⁿ`. -/
theorem opNorm_le_sum_abs (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, |L (EuclideanSpace.single i 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
  gcongr
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

/-- Mollification only sees the a.e. class. -/
theorem mollify_congr_ae {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (h : f =ᵐ[volume] g) (k : ℕ) :
    mollify volume k f = mollify volume k g := by
  unfold mollify
  exact convolution_congr _ h (Filter.EventuallyEq.refl _ _)

/-- **Uniform convergence of the mollified spatial derivative.** -/
theorem eventually_norm_fderiv_mollify_sub_le {p : ℝ} (hp : 1 ≤ p)
    {Q K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K ⊆ Q)
    {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hW : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
      (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)))
    {Du : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hDu : ∀ X ∈ Q, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) (hDuc : ContinuousOn Du Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ X ∈ K,
      ‖fderiv ℝ (fun y => mollify volume k ((interior Q).indicator u) (y, X.2)) X.1 - Du X‖ ≤
        ε := by
  have hQi : interior Q = Q := hQ.interior_eq
  obtain ⟨-, hux, -, -, hwk, -, -⟩ := isW21pSobolev_re hW
  -- the classical derivative fields
  set D : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun i X => Du X (EuclideanSpace.single i 1)
    with hD
  have hDc : ∀ i, ContinuousOn (D i) Q := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
      hDuc
  have hline : ∀ i, ∀ X ∈ Q, HasLineDerivAt ℝ u (D i X) X (EuclideanSpace.single i 1, 0) := by
    intro i X hX
    have h1 : HasDerivAt (fun s : ℝ => X.1 + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        X.1
    have h2 := (hDu X hX).comp_hasDerivAt_of_eq (x := (0 : ℝ)) h1 (by simp)
    unfold HasLineDerivAt
    convert h2 using 1
    funext s
    simp only [Function.comp_apply]
    congr 1
    ext <;> simp
  have hae : ∀ i, (interior Q).indicator (ux i) =ᵐ[volume] (interior Q).indicator (D i) := by
    intro i
    have h1 := (hwk i).ae_eq_lineDeriv (by
        change LocallyIntegrableOn (fun X => lineDeriv ℝ u X (EuclideanSpace.single i 1, 0))
          (interior Q) volume
        rw [hQi]
        refine ((hDc i).congr fun X hX => ?_).locallyIntegrableOn hQ.measurableSet
        exact (hline i X hX).lineDeriv)
      (fun X hX => (hline i X (hQi ▸ hX)).lineDifferentiableAt)
    have h2 : (fun X => lineDeriv ℝ u X (EuclideanSpace.single i 1, 0)) =ᵐ[volume.restrict
        (interior Q)] D i := by
      refine (ae_restrict_mem isOpen_interior.measurableSet).mono fun X hX => ?_
      exact (hline i X (hQi ▸ hX)).lineDeriv
    have h3 := (ae_restrict_iff' isOpen_interior.measurableSet).1 (h1.trans h2)
    filter_upwards [h3] with X hX
    by_cases hXQ : X ∈ interior Q
    · rw [indicator_of_mem hXQ, indicator_of_mem hXQ]; exact hX hXQ
    · rw [indicator_of_notMem hXQ, indicator_of_notMem hXQ]
  -- room for the mollifier
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open hQ hKQ
  have hgood : ∀ᶠ k : ℕ in atTop, ∀ X ∈ K, closedBall X (2 / ((k : ℝ) + 1)) ⊆ interior Q := by
    filter_upwards [eventually_ge_atTop ⌈2 / δ⌉₊] with k hk X hX
    rw [hQi]
    refine (closedBall_subset_closedBall ?_).trans
      ((closedBall_subset_cthickening hX δ).trans hthick)
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 / δ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  have hε' : 0 < ε / ((n : ℝ) + 1) := by positivity
  have hconv : ∀ i, ∀ᶠ k : ℕ in atTop, ∀ X ∈ K,
      |mollify volume k (Q.indicator (D i)) X - D i X| ≤ ε / ((n : ℝ) + 1) := by
    intro i
    refine eventually_abs_mollify_sub_le hQ hK hKQ (hDc i) ?_ hε'
    exact (aestronglyMeasurable_indicator_iff hQ.measurableSet).2
      ((hDc i).aestronglyMeasurable hQ.measurableSet)
  have hall : ∀ᶠ k : ℕ in atTop, ∀ i, ∀ X ∈ K,
      |mollify volume k (Q.indicator (D i)) X - D i X| ≤ ε / ((n : ℝ) + 1) :=
    eventually_all.2 hconv
  filter_upwards [hall, hgood] with k hk hkg X hX
  obtain ⟨-, hmc⟩ := mollify_classical hp hW k
  obtain ⟨-, h2, -⟩ := hmc X.1 X.2 (hkg X hX)
  refine (opNorm_le_sum_abs _).trans ?_
  have hterm : ∀ i, |(fderiv ℝ (fun y => mollify volume k ((interior Q).indicator u) (y, X.2))
      X.1 - Du X) (EuclideanSpace.single i 1)| ≤ ε / ((n : ℝ) + 1) := by
    intro i
    rw [sub_apply, h2 i, mollify_congr_ae (hae i) k, hQi]
    exact hk i X hX
  calc ∑ i, |(fderiv ℝ (fun y => mollify volume k ((interior Q).indicator u) (y, X.2))
        X.1 - Du X) (EuclideanSpace.single i 1)|
      ≤ ∑ _i : Fin n, ε / ((n : ℝ) + 1) := Finset.sum_le_sum fun i _ => hterm i
    _ = n * (ε / ((n : ℝ) + 1)) := by simp
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
