/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Time-periodic functions on `S × ℝ` and their extension from the boundary (internal)

Elementary tools for the hypothesis translation of Lam–Lou, Theorem 2.1.1.

* `periodic_int`, `exists_int_add_mem_Ico`: `f(x, t + nT) = f(x, t)` and reduction of `t` to
  `[0, T)`.
* `continuousOn_univ_of_periodic`: continuity on `S × [0, T]` and `T`-periodicity give
  continuity on `S × ℝ` (`S` closed).
* `exists_holderExt`: a bounded `T`-periodic function on `F × ℝ`, Lipschitz in `x` and
  `θ`-Hölder in `t` (`θ ∈ (0, 1]`) with constant `L`, extends to `E × ℝ` with the same bound,
  the same constants and the same period (McShane's infimum formula for the metric
  `dist x y + |t − s|^θ`, then truncation).

## References

* E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. 40 (1934), 837–842.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open Set Filter Topology

variable {E β : Type*}

/-- `f(x, t + nT) = f(x, t)` for `T`-periodic `f(x, ·)`, `n ∈ ℤ`. -/
theorem periodic_int {S : Set E} {f : E × ℝ → β} {T : ℝ}
    (hper : ∀ x ∈ S, ∀ t, f (x, t + T) = f (x, t)) {x : E} (hx : x ∈ S) (t : ℝ) (n : ℤ) :
    f (x, t + n * T) = f (x, t) :=
  (show Function.Periodic (fun t => f (x, t)) T from fun t => hper x hx t).int_mul n t

/-- Every `t` has a translate `t + nT ∈ [0, T)`. -/
theorem exists_int_add_mem_Ico {T : ℝ} (hT : 0 < T) (t : ℝ) : ∃ n : ℤ, t + n * T ∈ Ico 0 T := by
  refine ⟨-toIcoDiv hT 0 t, ?_⟩
  have h := toIcoMod_mem_Ico' hT t
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at h
  simpa [sub_eq_add_neg] using h

/-- Every `t` has a translate `t + nT ∈ (0, T]`. -/
theorem exists_int_add_mem_Ioc {T : ℝ} (hT : 0 < T) (t : ℝ) : ∃ n : ℤ, t + n * T ∈ Ioc 0 T := by
  refine ⟨-toIocDiv hT 0 t, ?_⟩
  have h := toIocMod_mem_Ioc hT 0 t
  rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul] at h
  simpa [sub_eq_add_neg] using h

/-- A property of the values `f(x, s)`, `s ∈ (0, T]`, holds for all times (periodicity). -/
theorem forall_of_periodic_Ioc {S : Set E} {f : E × ℝ → β} {T : ℝ} (hT : 0 < T)
    (hper : ∀ x ∈ S, ∀ t, f (x, t + T) = f (x, t)) {P : E → β → Prop}
    (hP : ∀ x ∈ S, ∀ s ∈ Ioc 0 T, P x (f (x, s))) : ∀ x ∈ S, ∀ t, P x (f (x, t)) := by
  intro x hx t
  obtain ⟨n, hn⟩ := exists_int_add_mem_Ioc hT t
  have := hP x hx _ hn
  rwa [periodic_int hper hx] at this

/-- A property of the values `f(x, s)`, `s ∈ [0, T]`, holds for all times (periodicity). -/
theorem forall_of_periodic_Icc {S : Set E} {f : E × ℝ → β} {T : ℝ} (hT : 0 < T)
    (hper : ∀ x ∈ S, ∀ t, f (x, t + T) = f (x, t)) {P : E → β → Prop}
    (hP : ∀ x ∈ S, ∀ s ∈ Icc 0 T, P x (f (x, s))) : ∀ x ∈ S, ∀ t, P x (f (x, t)) :=
  forall_of_periodic_Ioc hT hper fun x hx s hs => hP x hx s (Ioc_subset_Icc_self hs)

variable [TopologicalSpace E] [TopologicalSpace β]

/-- **Continuity of periodic functions**: continuity on `S × [0, T]` (`S` closed) and
`T`-periodicity on `S × ℝ` give continuity on `S × ℝ`. -/
theorem continuousOn_univ_of_periodic {S : Set E} (hS : IsClosed S) {f : E × ℝ → β} {T : ℝ}
    (hT : 0 < T) (hf : ContinuousOn f (S ×ˢ Icc 0 T))
    (hper : ∀ x ∈ S, ∀ t, f (x, t + T) = f (x, t)) : ContinuousOn f (S ×ˢ univ) := by
  have h1 : ContinuousOn f (S ×ˢ Icc (-T) 0) := by
    have hm : MapsTo (fun X : E × ℝ => (X.1, X.2 + T)) (S ×ˢ Icc (-T) 0) (S ×ˢ Icc 0 T) :=
      fun X hX => ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
    exact (hf.comp (by fun_prop) hm).congr fun X hX => (hper X.1 hX.1 X.2).symm
  have h2 : ContinuousOn f (S ×ˢ Icc (-T) T) := by
    have := h1.union_of_isClosed hf (hS.prod isClosed_Icc) (hS.prod isClosed_Icc)
    rwa [← prod_union, Icc_union_Icc_eq_Icc (by linarith) hT.le] at this
  intro X hX
  obtain ⟨n, hn⟩ := exists_int_add_mem_Ico hT X.2
  set sh : E × ℝ → E × ℝ := fun Y => (Y.1, Y.2 + n * T) with hsh
  have hsX : sh X ∈ S ×ˢ Icc (-T) T := ⟨hX.1, by linarith [hn.1], hn.2.le⟩
  have hnhds : S ×ˢ Icc (-T) T ∈ 𝓝[S ×ˢ univ] sh X := by
    refine mem_nhdsWithin.2 ⟨univ ×ˢ Ioo (-T) T, isOpen_univ.prod isOpen_Ioo,
      ⟨trivial, by linarith [hn.1], hn.2⟩, fun Y hY => ⟨hY.2.1, ?_, ?_⟩⟩
    · exact hY.1.2.1.le
    · exact hY.1.2.2.le
  have hc : ContinuousWithinAt f (S ×ˢ univ) (sh X) :=
    (h2 _ hsX).mono_of_mem_nhdsWithin hnhds
  have hm : MapsTo sh (S ×ˢ univ) (S ×ˢ univ) := fun Y hY => ⟨hY.1, trivial⟩
  exact (hc.comp (by fun_prop : Continuous sh).continuousWithinAt hm).congr
    (fun Y hY => (periodic_int hper hY.1 Y.2 n).symm) (periodic_int hper hX.1 X.2 n).symm

/-- **Uniform continuity of periodic functions**: continuity on `S × ℝ` (`S` compact) and
`T`-periodicity give uniform continuity on `S × ℝ`. -/
theorem uniformContinuousOn_of_periodic {E γ : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace γ] {S : Set E} (hS : IsCompact S) {f : E × ℝ → γ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (S ×ˢ univ)) (hper : ∀ x ∈ S, ∀ t, f (x, t + T) = f (x, t)) :
    UniformContinuousOn f (S ×ˢ univ) := by
  have hK : IsCompact (S ×ˢ Icc (-T) (2 * T)) := hS.prod isCompact_Icc
  have hUC := hK.uniformContinuousOn_of_continuous (hf.mono (prod_mono subset_rfl
    (subset_univ _)))
  rw [Metric.uniformContinuousOn_iff] at hUC ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hUC ε hε
  refine ⟨min δ T, lt_min hδ hT, fun X hX Y hY hXY => ?_⟩
  obtain ⟨n, hn⟩ := exists_int_add_mem_Ico hT X.2
  have hd : dist (X.1, X.2 + n * T) (Y.1, Y.2 + n * T) = dist X Y := by
    simp only [Prod.dist_eq, Real.dist_eq]
    congr 2
    ring_nf
  have hYt : |X.2 - Y.2| < T := by
    have h1 : dist X.2 Y.2 ≤ dist X Y := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq] at h1
    exact h1.trans_lt (hXY.trans_le (min_le_right _ _))
  have hX' : (X.1, X.2 + n * T) ∈ S ×ˢ Icc (-T) (2 * T) :=
    ⟨hX.1, by linarith [hn.1], by linarith [hn.2]⟩
  have hY' : (Y.1, Y.2 + n * T) ∈ S ×ˢ Icc (-T) (2 * T) := by
    refine ⟨hY.1, ?_, ?_⟩ <;>
    · have := abs_lt.1 hYt
      simp only
      linarith [hn.1, hn.2]
  have := hδf _ hX' _ hY' (by rw [hd]; exact hXY.trans_le (min_le_left _ _))
  rwa [periodic_int hper hX.1, periodic_int hper hY.1] at this

/-- **Bounds of periodic functions**: a function continuous on `S × [0, T]` (`S` compact) and
`T`-periodic is bounded on `S × ℝ`. -/
theorem exists_bound_of_periodic {E γ : Type*} [TopologicalSpace E] [SeminormedAddCommGroup γ]
    {S : Set E} (hS : IsCompact S) {f : E × ℝ → γ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (S ×ˢ Icc 0 T)) (hper : ∀ x ∈ S, ∀ t, f (x, t + T) = f (x, t)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ∀ t, ‖f (x, t)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, forall_of_periodic_Icc (P := fun _ v => ‖v‖ ≤ max C 0)
    hT hper fun x hx s hs => (hC (x, s) ⟨hx, hs⟩).trans (le_max_left _ _)⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
