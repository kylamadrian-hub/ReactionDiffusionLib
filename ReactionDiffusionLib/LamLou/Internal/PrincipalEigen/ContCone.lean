/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone

/-!
# The cone of nonnegative continuous functions on a compact space

Lam–Lou, proof of Theorem 1.3.6 (p. 16): the Krein–Rutman theorem is applied in the space
`C(Ω̄)` of continuous functions on `Ω̄`, ordered by the cone of nonnegative functions. For a
compact space `S` this file shows that `K = {f ∈ C(S, ℝ) | f ≥ 0}` is a solid cone
(Definition 1.3.1(3)) and that its interior consists of the strictly positive functions.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.mem_interior_nonnegCone`
* `ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.isSolidCone_nonnegCone`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.3.1 and the proof of Theorem 1.3.6.
-/

public section

open Set

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- The cone of nonnegative functions in `C(S, ℝ)`. -/
@[expose] def nonnegCone (S : Type*) [TopologicalSpace S] : Set C(S, ℝ) := {f | ∀ x, 0 ≤ f x}

omit [CompactSpace S] in
theorem mem_nonnegCone {f : C(S, ℝ)} : f ∈ nonnegCone S ↔ ∀ x, 0 ≤ f x := Iff.rfl

/-- `{f ≥ 0}` is a cone in `C(S, ℝ)` (Lam–Lou, Definition 1.3.1(1)). -/
theorem isCone_nonnegCone : IsCone (nonnegCone S) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have : nonnegCone S = ⋂ x : S, (fun f : C(S, ℝ) => f x) ⁻¹' Ici 0 := by
      ext f; simp [nonnegCone]
    rw [this]
    exact isClosed_iInter fun x => isClosed_Ici.preimage (continuous_eval_const x)
  · intro f hf g hg s t hs ht _ x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hf x)) (mul_nonneg ht (hg x))
  · rintro μ hμ _ ⟨f, hf, rfl⟩ x
    simpa using mul_nonneg hμ (hf x)
  · ext f
    simp only [mem_inter_iff, mem_neg, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      have := h2 x
      simp only [ContinuousMap.neg_apply] at this
      simpa using le_antisymm (by linarith) (h1 x)
    · rintro rfl
      exact ⟨fun _ => le_rfl, fun _ => by simp⟩

/-- A function in the interior of `{f ≥ 0}` is strictly positive. -/
theorem pos_of_mem_interior_nonnegCone {f : C(S, ℝ)} (hf : f ∈ interior (nonnegCone S))
    (x : S) : 0 < f x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  have hmem : f - ContinuousMap.const S (ε / 2) ∈ nonnegCone S := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have hle : ‖ContinuousMap.const S (ε / 2)‖ ≤ ε / 2 :=
      (ContinuousMap.norm_le _ (by positivity)).2 fun y => by
        simp [abs_of_pos hε]
    linarith
  have := hmem x
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply] at this
  linarith

/-- A strictly positive function lies in the interior of `{f ≥ 0}` (compactness of `S`). -/
theorem mem_interior_nonnegCone_of_pos {f : C(S, ℝ)} (hf : ∀ x, 0 < f x) :
    f ∈ interior (nonnegCone S) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have : nonnegCone S = univ := eq_univ_of_forall fun g x => isEmptyElim x
    rw [this, interior_univ]
    exact mem_univ f
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨f x₀, hf x₀, fun g hg x => ?_⟩)
  rw [Metric.mem_ball] at hg
  have h1 := ContinuousMap.dist_apply_le_dist (f := g) (g := f) x
  have h2 : f x₀ ≤ f x := hmin (mem_univ x)
  rw [Real.dist_eq] at h1
  have := neg_abs_le (g x - f x)
  linarith

/-- The interior of `{f ≥ 0}` in `C(S, ℝ)` is the set of strictly positive functions. -/
theorem mem_interior_nonnegCone {f : C(S, ℝ)} :
    f ∈ interior (nonnegCone S) ↔ ∀ x, 0 < f x :=
  ⟨pos_of_mem_interior_nonnegCone, mem_interior_nonnegCone_of_pos⟩

/-- `{f ≥ 0}` is a solid cone in `C(S, ℝ)` (Lam–Lou, Definition 1.3.1(3)): the constant `1` is an
interior point. -/
theorem isSolidCone_nonnegCone : IsSolidCone (nonnegCone S) :=
  ⟨isCone_nonnegCone, ⟨1, mem_interior_nonnegCone_of_pos fun _ => one_pos⟩⟩

/-- Strong positivity in `C(S, ℝ)`: if `T` maps every nonnegative `f ≠ 0` to a strictly positive
function, then `T (K \ {0}) ⊆ interior K` (the hypothesis of Lam–Lou, Theorem 1.3.4). -/
theorem image_diff_subset_interior_nonnegCone {T : C(S, ℝ) → C(S, ℝ)}
    (hT : ∀ f : C(S, ℝ), (∀ x, 0 ≤ f x) → f ≠ 0 → ∀ x, 0 < T f x) :
    T '' (nonnegCone S \ {0}) ⊆ interior (nonnegCone S) := by
  rintro _ ⟨f, ⟨hf, hf0⟩, rfl⟩
  exact mem_interior_nonnegCone_of_pos (hT f hf hf0)

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
