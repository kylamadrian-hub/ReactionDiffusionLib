/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Mollify

/-!
# Weak `W^{2,1}_p(ℝ^{n+1})` functions are in Krylov's strong class (internal)

Chen's `W^{2,1}_p` (Definition 1.1, weak derivatives; `IsW21pSobolev`) and Krylov's
`W^{1,2}_p` (Definition 2.2.1, limits of `C^{1,2}` functions; `Krylov.IsW12pSobolev`) agree on the
whole space. This file proves the inclusion needed to apply results stated for Krylov's class:

* `toSpaceFirst`: `(t, x) ↦ (x, t)`, from Krylov's time-first coordinates `ℝ × ℝ^n` to Chen's
  space-first `ℝ^n × ℝ` (Euclidean norm), measure preserving (`measurePreserving_toSpaceFirst`);
* `IsW21pSobolev.isW12pSobolev_univ`: for `1 ≤ p < ∞`, `u ∈ W^{2,1}_p(ℝ^{n+1})` in Chen's sense
  is in `W^{1,2}_p(ℝ^{n+1})` in Krylov's sense (after the change of coordinates), with the same
  derivatives; the defining sequence is the sequence of mollifications (`Mollify.lean`).

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Definition 2.2.1.
* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Filter Set TauCeti
open scoped ENNReal Topology

variable {n : ℕ}

/-- `(t, x) ↦ (x, t)`: Krylov's time-first coordinates to Chen's space-first ones. -/
def toSpaceFirst (z : ℝ × (Fin n → ℝ)) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (WithLp.toLp 2 z.2, z.1)

/-- `toSpaceFirst` is continuous. -/
theorem continuous_toSpaceFirst : Continuous (toSpaceFirst (n := n)) :=
  (PiLp.continuous_toLp 2 _ |>.comp continuous_snd).prodMk continuous_fst

/-- `toSpaceFirst` preserves Lebesgue measure. -/
theorem measurePreserving_toSpaceFirst :
    MeasurePreserving (toSpaceFirst (n := n)) volume volume := by
  have h1 : MeasurePreserving (Prod.swap : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have h2 : MeasurePreserving
      (Prod.map (WithLp.toLp 2) id : (Fin n → ℝ) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ)
      volume volume :=
    (PiLp.volume_preserving_toLp (Fin n)).prod (MeasurePreserving.id volume)
  exact h2.comp h1

/-- Lebesgue measure on `ℝ^n × ℝ` (Euclidean space-first coordinates) is an additive Haar
measure. Mathlib does not find this instance for the product with `EuclideanSpace` by itself;
it is a `Prop`-valued class, so the global instance creates no diamond. -/
instance isAddHaarMeasure_volume_euclideanSpace_prod :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem hasDerivAt_time_of_hasLineDerivAt {g : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} {g' : ℂ}
    {z : ℝ × (Fin n → ℝ)} (h : HasLineDerivAt ℝ g g' (toSpaceFirst z) (0, 1)) :
    HasDerivAt (fun s : ℝ => (g ∘ toSpaceFirst) (s, z.2)) g' z.1 := by
  have h' : HasDerivAt
      (fun r : ℝ => g (toSpaceFirst z + r • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))) g'
      (z.1 - z.1) := by
    rw [sub_self]; exact h
  convert h'.comp_sub_const z.1 z.1 using 1
  ext s
  simp [toSpaceFirst]

theorem hasDerivAt_space_of_hasLineDerivAt {g : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} {g' : ℂ}
    {z : ℝ × (Fin n → ℝ)} (i : Fin n)
    (h : HasLineDerivAt ℝ g g' (toSpaceFirst z) (EuclideanSpace.single i 1, 0)) :
    HasDerivAt (fun s : ℝ => (g ∘ toSpaceFirst) (z.1, Function.update z.2 i s)) g' (z.2 i) := by
  have h' : HasDerivAt
      (fun r : ℝ => g (toSpaceFirst z + r • (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))) g'
      (z.2 i - z.2 i) := by
    rw [sub_self]; exact h
  convert h'.comp_sub_const (z.2 i) (z.2 i) using 1
  ext s
  simp only [Function.comp_apply, toSpaceFirst, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  congr 2
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]


section Transport

variable {p : ℝ}

theorem memLp_comp_toSpaceFirst {f : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (f ∘ toSpaceFirst) (ENNReal.ofReal p) (volume.restrict univ) := by
  rw [Measure.restrict_univ]; exact hf.comp_measurePreserving measurePreserving_toSpaceFirst

theorem tendsto_eLpNorm_mollify_comp_sub (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun k => eLpNorm (mollify volume k f ∘ toSpaceFirst - f ∘ toSpaceFirst)
      (ENNReal.ofReal p) (volume.restrict univ)) atTop (𝓝 0) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  refine (tendsto_eLpNorm_mollify_sub volume ENNReal.ofReal_ne_top hf).congr fun k => ?_
  rw [Measure.restrict_univ]
  exact (eLpNorm_comp_measurePreserving
    ((memLp_mollify volume ENNReal.ofReal_ne_top k hf).sub hf).aestronglyMeasurable
    measurePreserving_toSpaceFirst).symm

theorem memLp_mollify_comp (hp : 1 ≤ p) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (mollify volume k f ∘ toSpaceFirst) (ENNReal.ofReal p) (volume.restrict univ) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  exact memLp_comp_toSpaceFirst (memLp_mollify volume ENNReal.ofReal_ne_top k hf)

theorem isBddContExtendsToClosure_mollify_comp (hp : 1 ≤ p) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    Krylov.IsBddContExtendsToClosure univ (mollify volume k f ∘ toSpaceFirst) := by
  have hc : Continuous (mollify volume k f ∘ toSpaceFirst) :=
    (continuous_mollify volume k (hf.locallyIntegrable (ENNReal.one_le_ofReal.2 hp))).comp
      continuous_toSpaceFirst
  obtain ⟨C, hC⟩ := exists_bound_mollify volume (ENNReal.one_le_ofReal.2 hp) k hf
  exact ⟨⟨C, fun z _ => hC _⟩, hc.continuousOn, _, by rw [closure_univ]; exact hc.continuousOn,
    fun _ _ => rfl⟩

end Transport

/-- **Weak `W^{2,1}_p(ℝ^{n+1})` is Krylov's strong `W^{1,2}_p(ℝ^{n+1})`.** If `u` has weak
derivatives `ut`, `ux i`, `uxx i j` in `L_p(ℝ^{n+1})`, `1 ≤ p < ∞` (Chen, Definition 1.1, on the
whole space), then in Krylov's time-first coordinates `u` is in `W^{1,2}_p(ℝ^{n+1})` (Krylov,
Definition 2.2.1), the defining sequence being the mollifications. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.isW12pSobolev_univ
    {p : ℝ} (hp : 1 ≤ p)
    {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (h : IsW21pSobolev p univ u ut ux uxx) :
    Krylov.IsW12pSobolev (ENNReal.ofReal p) univ (u ∘ toSpaceFirst) (ut ∘ toSpaceFirst)
      (fun i => ux i ∘ toSpaceFirst) (fun i j => uxx i j ∘ toSpaceFirst) := by
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  rw [Measure.restrict_univ] at hu hut
  simp only [Measure.restrict_univ] at hux huxx
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hΩ : ((⟨interior (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ)), isOpen_interior⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n) × ℝ)) :
        Set (EuclideanSpace ℝ (Fin n) × ℝ)) = univ :=
    interior_univ
  have hli := fun {f : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) => hf.locallyIntegrable hp1
  refine ⟨memLp_comp_toSpaceFirst hu, memLp_comp_toSpaceFirst hut,
    fun i => memLp_comp_toSpaceFirst (hux i), fun i j => memLp_comp_toSpaceFirst (huxx i j),
    fun k => mollify volume k u ∘ toSpaceFirst, fun k => mollify volume k ut ∘ toSpaceFirst,
    fun k i => mollify volume k (ux i) ∘ toSpaceFirst,
    fun k i j => mollify volume k (uxx i j) ∘ toSpaceFirst, fun k => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun k => ⟨memLp_mollify_comp hp k hu, memLp_mollify_comp hp k hut,
      fun i => memLp_mollify_comp hp k (hux i), fun i j => memLp_mollify_comp hp k (huxx i j)⟩,
    tendsto_eLpNorm_mollify_comp_sub hp hu, tendsto_eLpNorm_mollify_comp_sub hp hut,
    fun i => tendsto_eLpNorm_mollify_comp_sub hp (hux i),
    fun i j => tendsto_eLpNorm_mollify_comp_sub hp (huxx i j)⟩
  · exact fun z _ => hasDerivAt_time_of_hasLineDerivAt
      (hasLineDerivAt_mollify volume k hΩ hdt (hli hu) _)
  · exact fun i z _ => hasDerivAt_space_of_hasLineDerivAt i
      (hasLineDerivAt_mollify volume k hΩ (hdu i) (hli hu) _)
  · exact fun i j z _ => hasDerivAt_space_of_hasLineDerivAt j
      (hasLineDerivAt_mollify volume k hΩ (hdux i j) (hli (hux i)) _)
  · exact isBddContExtendsToClosure_mollify_comp hp k hu
  · exact isBddContExtendsToClosure_mollify_comp hp k hut
  · exact fun i => isBddContExtendsToClosure_mollify_comp hp k (hux i)
  · exact fun i j => isBddContExtendsToClosure_mollify_comp hp k (huxx i j)

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
