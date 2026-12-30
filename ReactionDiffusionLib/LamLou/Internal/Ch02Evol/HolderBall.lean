/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hölder balls in `C(X)` are compact (internal)

For a compact metric space `X`, `R, K ≥ 0` and `α > 0`, the set of continuous `f : X → ℝ` with
`|f| ≤ R` and `|f x − f y| ≤ K d(x, y)^α` is compact (`isCompact_holderBall`, Arzelà–Ascoli,
`ArzelaAscoli.isCompact_of_equicontinuous`).
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open Set Filter Topology

variable {X : Type*} [MetricSpace X]

/-- The Hölder ball `{f : |f| ≤ R, |f x − f y| ≤ K d(x, y)^α}` in `C(X, ℝ)`. -/
def holderBall (X : Type*) [MetricSpace X] (R K α : ℝ) : Set C(X, ℝ) :=
  {f | (∀ x, |f x| ≤ R) ∧ ∀ x y, |f x - f y| ≤ K * dist x y ^ α}

/-- The pointwise version of the Hölder ball. -/
def holderSet (X : Type*) [MetricSpace X] (R K α : ℝ) : Set (X → ℝ) :=
  {g | (∀ x, |g x| ≤ R) ∧ ∀ x y, |g x - g y| ≤ K * dist x y ^ α}

theorem tendsto_mul_rpow {K α : ℝ} (hα : 0 < α) :
    Tendsto (fun r : ℝ => K * r ^ α) (𝓝 0) (𝓝 0) := by
  have : Continuous fun r : ℝ => K * r ^ α :=
    continuous_const.mul (Real.continuous_rpow_const hα.le)
  simpa [Real.zero_rpow hα.ne'] using this.tendsto 0

/-- A Hölder function is continuous. -/
theorem continuous_of_holder {K α : ℝ} (hα : 0 < α) {g : X → ℝ}
    (hg : ∀ x y, |g x - g y| ≤ K * dist x y ^ α) : Continuous g := by
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (tendsto_mul_rpow (K := K) hα) ε hε)
  refine ⟨η, hη, fun y hy => ?_⟩
  have h1 := h (y := dist y x) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg])
  rw [Real.dist_eq, sub_zero] at h1
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hg y x) (lt_of_le_of_lt (le_abs_self _) h1)

theorem isClosed_holderSet (R K α : ℝ) : IsClosed (holderSet X R K α) := by
  have h1 : IsClosed {g : X → ℝ | ∀ x, |g x| ≤ R} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (continuous_apply x).abs continuous_const
  have h2 : IsClosed {g : X → ℝ | ∀ x y, |g x - g y| ≤ K * dist x y ^ α} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const
  change IsClosed ({g : X → ℝ | ∀ x, |g x| ≤ R} ∩
    {g : X → ℝ | ∀ x y, |g x - g y| ≤ K * dist x y ^ α})
  exact h1.inter h2

theorem isCompact_holderSet (R K α : ℝ) : IsCompact (holderSet X R K α) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    (isClosed_holderSet R K α) fun g hg => ?_
  exact fun x _ => abs_le.1 (hg.1 x)

/-- **Hölder balls are compact** (Arzelà–Ascoli). -/
theorem isCompact_holderBall [CompactSpace X] {R K α : ℝ} (hα : 0 < α) :
    IsCompact (holderBall X R K α) := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have e : ContinuousMap.toFun '' holderBall X R K α = holderSet X R K α := by
      ext g
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact hf
      · intro hg
        exact ⟨⟨g, continuous_of_holder hα hg.2⟩, hg, rfl⟩
    rw [e]
    exact isCompact_holderSet R K α
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
      (Metric.tendsto_nhds.1 (tendsto_mul_rpow (K := K) hα) ε hε)
    filter_upwards [Metric.ball_mem_nhds x₀ hη] with y hy
    intro f
    have h1 := h (y := dist x₀ y)
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]; exact hy)
    rw [Real.dist_eq, sub_zero] at h1
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (f.2.2 x₀ y) (lt_of_le_of_lt (le_abs_self _) h1)

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol
