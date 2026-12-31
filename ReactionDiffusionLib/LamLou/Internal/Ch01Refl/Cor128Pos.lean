/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.BoundaryLocal

/-!
# Lam–Lou, Corollary 1.2.8, in positive dimension (internal)

The statement of `ReactionDiffusionLib.LamLou.lamlou_cor_1_2_8` for `N > 0`: cover the compact
set `Ω̄` by finitely many neighbourhoods on which `interior_local` (points of `Ω`) or
`boundary_local` (points of `∂Ω`) holds, and take the sum of the constants. The top time `T` is
reached almost everywhere (the slice `{t = T}` is a null set).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.lamlou_cor_1_2_8_pos`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Corollary 1.2.8, p. 13.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace Metric TauCeti.PDE
open scoped ENNReal NNReal Topology

/-- **Lam–Lou, Corollary 1.2.8, for `N > 0`.** -/
theorem lamlou_cor_1_2_8_pos {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {T : ℝ} (_hT : 0 < T) (p : ℝ) (hp : 0 < p) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo 0 T) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ContinuousOn b (closure Ω ×ˢ Icc 0 T) → ContinuousOn c (closure Ω ×ˢ Icc 0 T) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) (Ω ×ˢ Ioc 0 T) (fun _ => 1)
        (fun X => -b X) (fun X => -c X) f u →
      LamLou.IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      LamLou.IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc t₀ T)),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
          (eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p)
              (volume.restrict (Ω ×ˢ Ioc 0 T)) +
            eLpNorm f (ENNReal.ofReal ((N : ℝ) + 1)) (volume.restrict (Ω ×ˢ Ioc 0 T))) := by
  have hΩo : IsOpen Ω := hΩ.isSmoothBoundedDomain.isOpen
  have hcpt : IsCompact (closure Ω) := hΩ.isSmoothBoundedDomain.isCompact_closure
  have hloc : ∀ x ∈ closure Ω, ∃ W : Set (EuclideanSpace ℝ (Fin N)), IsOpen W ∧ x ∈ W ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
        (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        ContinuousOn b (closure Ω ×ˢ Icc 0 T) → ContinuousOn c (closure Ω ×ˢ Icc 0 T) →
        (∀ X ∈ Ω ×ˢ Ioc 0 T, ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
        LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) (Ω ×ˢ Ioc 0 T) (fun _ => 1)
          (fun X => -b X) (fun X => -c X) f u →
        LamLou.IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
          (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
        LamLou.IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
          (fun X => -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u →
        ∀ᵐ X ∂(volume.restrict ((W ∩ Ω) ×ˢ Ioo t₀ T)),
          ENNReal.ofReal (u X) ≤ ENNReal.ofReal C * rhs128 N Ω T p f u := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨W, hW, hxW, C, hC, h⟩ := interior_local hN hΩo hxΩ hp ht₀ Λ
      exact ⟨W, hW, hxW, C, hC, fun b c f u hb hc hbd hsub _ _ => h b c f u hb hc hbd hsub⟩
    · have hfr : x ∈ frontier Ω := by rw [hΩo.frontier_eq]; exact ⟨hx, hxΩ⟩
      exact boundary_local hN hΩ hfr hp ht₀ Λ
  choose! W hWo hxW C hC hest using hloc
  obtain ⟨t, htc⟩ := hcpt.elim_finite_subcover (fun i : closure Ω => W i.1) (fun i => hWo i.1 i.2)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxW x hx⟩)
  set Ct : ℝ := ∑ i ∈ t, C i.1 + 1 with hCt
  have hCnn : ∀ i ∈ t, 0 ≤ C i.1 := fun i _ => (hC i.1 i.2).le
  have hCt0 : 0 < Ct := by
    rw [hCt]; linarith [Finset.sum_nonneg hCnn]
  refine ⟨Ct, hCt0, fun b c f u hb hc hbd hsub h1 h2 => ?_⟩
  have hall : ∀ i ∈ t, ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc t₀ T)),
      X ∈ (W i.1 ∩ Ω) ×ˢ Ioo t₀ T → ENNReal.ofReal (u X) ≤
        ENNReal.ofReal (C i.1) * rhs128 N Ω T p f u := by
    intro i _
    have h := hest i.1 i.2 b c f u hb hc hbd hsub h1 h2
    rw [ae_restrict_iff' (((hWo i.1 i.2).inter hΩo).measurableSet.prod measurableSet_Ioo)] at h
    exact ae_restrict_of_ae h
  have hT0 : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc t₀ T)), X.2 ≠ T := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have : {X : EuclideanSpace ℝ (Fin N) × ℝ | X.2 = T} = univ ×ˢ {T} := by ext X; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  filter_upwards [(eventually_all_finset t).2 hall, hT0,
    ae_restrict_mem (hΩo.measurableSet.prod measurableSet_Ioc)] with X hX hXT hXm
  obtain ⟨i, hi, hXi⟩ := mem_iUnion₂.1 (htc (subset_closure hXm.1))
  have h := hX i hi ⟨⟨hXi, hXm.1⟩, hXm.2.1, lt_of_le_of_ne hXm.2.2 hXT⟩
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [hCt]
  linarith [Finset.single_le_sum hCnn hi]

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
