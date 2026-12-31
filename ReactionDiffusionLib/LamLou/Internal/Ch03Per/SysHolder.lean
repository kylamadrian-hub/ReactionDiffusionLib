/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.HolderBall

/-!
# Componentwise Hölder balls on `X × ι` (internal)

A `K`-tuple of functions on `Ω̄` is a function on `Ω̄ × Fin K` (`Fin K` discrete). The set
`sysHolderBall X ι R K α` of `f ∈ C(X × ι, ℝ)` with `|f| ≤ R` and
`|f(x, i) − f(y, i)| ≤ K d(x, y)^α` for every `i` is compact for `X` compact metric and `ι`
finite discrete (`isCompact_sysHolderBall`, Arzelà–Ascoli as in `Ch02Evol.isCompact_holderBall`;
`Fin K` carries no metric, so the ball is stated componentwise).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.isCompact_sysHolderBall`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open Set Filter Topology ReactionDiffusionLib.LamLou.Internal.Ch02Evol

variable {X : Type*} [MetricSpace X] {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]

/-- The componentwise Hölder ball in `C(X × ι, ℝ)`. -/
def sysHolderBall (X : Type*) [MetricSpace X] (ι : Type*) [TopologicalSpace ι] (R K α : ℝ) :
    Set C(X × ι, ℝ) :=
  {f | (∀ z, |f z| ≤ R) ∧ ∀ i x y, |f (x, i) - f (y, i)| ≤ K * dist x y ^ α}

/-- The pointwise version. -/
def sysHolderSet (X : Type*) [MetricSpace X] (ι : Type*) (R K α : ℝ) : Set (X × ι → ℝ) :=
  {g | (∀ z, |g z| ≤ R) ∧ ∀ i x y, |g (x, i) - g (y, i)| ≤ K * dist x y ^ α}

omit [TopologicalSpace ι] [DiscreteTopology ι] in
theorem isClosed_sysHolderSet (R K α : ℝ) : IsClosed (sysHolderSet X ι R K α) := by
  have h1 : IsClosed {g : X × ι → ℝ | ∀ z, |g z| ≤ R} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_le (continuous_apply z).abs continuous_const
  have h2 : IsClosed {g : X × ι → ℝ | ∀ i x y, |g (x, i) - g (y, i)| ≤ K * dist x y ^ α} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply (x, i)).sub (continuous_apply (y, i))).abs continuous_const
  change IsClosed ({g : X × ι → ℝ | ∀ z, |g z| ≤ R} ∩
    {g : X × ι → ℝ | ∀ i x y, |g (x, i) - g (y, i)| ≤ K * dist x y ^ α})
  exact h1.inter h2

omit [TopologicalSpace ι] [DiscreteTopology ι] in
theorem isCompact_sysHolderSet (R K α : ℝ) : IsCompact (sysHolderSet X ι R K α) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    (isClosed_sysHolderSet R K α) fun g hg => ?_
  exact fun z _ => abs_le.1 (hg.1 z)

/-- **Componentwise Hölder balls are compact** (Arzelà–Ascoli). -/
theorem isCompact_sysHolderBall [CompactSpace X] [CompactSpace ι] {R K α : ℝ} (hα : 0 < α) :
    IsCompact (sysHolderBall X ι R K α) := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have e : ContinuousMap.toFun '' sysHolderBall X ι R K α = sysHolderSet X ι R K α := by
      ext g
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact hf
      · intro hg
        refine ⟨⟨g, continuous_prod_of_discrete_right.2 fun i =>
          continuous_of_holder hα (g := fun x => g (x, i)) (hg.2 i)⟩, hg, rfl⟩
    rw [e]
    exact isCompact_sysHolderSet R K α
  · rintro ⟨x₀, i₀⟩
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
      (Metric.tendsto_nhds.1 (tendsto_mul_rpow (K := K) hα) ε hε)
    have hN : Metric.ball x₀ η ×ˢ ({i₀} : Set ι) ∈ 𝓝 (x₀, i₀) :=
      prod_mem_nhds (Metric.ball_mem_nhds x₀ hη) (isOpen_discrete _ |>.mem_nhds rfl)
    filter_upwards [hN] with z hz
    obtain ⟨y, i⟩ := z
    obtain ⟨hy, hi⟩ := hz
    simp only [mem_singleton_iff] at hi
    subst hi
    intro f
    have h1 := h (y := dist x₀ y)
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]; exact hy)
    rw [Real.dist_eq, sub_zero] at h1
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (f.2.2 i x₀ y) (lt_of_le_of_lt (le_abs_self _) h1)

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
