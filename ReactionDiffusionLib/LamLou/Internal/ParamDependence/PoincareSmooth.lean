/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.Poincare
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.NeumannBounds
import ReactionDiffusionLib.Proof.LamLou_1_3_16
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# The Poincaré–Wirtinger inequality on smooth bounded connected domains, and (1.49)–(1.51)

The Poincaré–Wirtinger inequality `∫_Ω (u − ū)² ≤ C ∫_Ω |∇u|²` holds on every bounded connected
domain `Ω ⊆ ℝ^N` with smooth boundary. For `N ≥ 2`, the isometry `euclidSplitEquiv` of PaperLib
turns `Ω` into a bounded Lipschitz domain in `ℝ × ℝ^{N−1}`
(`isLipschitzDomainWith_euclidSplit`), on which Tau Ceti proves the inequality in `W^{1,2}`
(`W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith`); it is transported back
by the rigid change of variables `W1p.compAffineIsometryEquivL`. For `N ≤ 1`, `Ω` is convex.

With it, the first two assertions of Lam–Lou, Proposition 1.3.19 (p. 26), (1.49), (1.50) and
(1.51), hold outright; (1.50) is the limit `d → 0+` of Proposition 1.3.16 at `p^0 = 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.exists_w1pPoincare_of_two_le`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.exists_poincareWirtinger`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.tendsto_atTop_1_51`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.prop_1_3_19_first_two`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TopologicalSpace TauCeti TauCeti.PDE
  ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

variable {N : ℕ}

/-- **Poincaré–Wirtinger on a smooth bounded connected domain of dimension `N ≥ 2`**, in Tau
Ceti's `W^{1,2}` form. -/
theorem exists_w1pPoincare_of_two_le (hN : 2 ≤ N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ W1pPoincare Ω (isSmoothConnectedDomain_iff.1 hΩ).1.isOpen C := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  set e := euclidSplitEquiv hN
  set S := e '' Ω
  have hSo : IsOpen S := e.toHomeomorph.isOpenMap Ω hΩs.isOpen
  have hSL : S.IsLipschitzDomainWith 1 := isLipschitzDomainWith_euclidSplit hN hΩs
  have hSb : Bornology.IsBounded S := e.lipschitzWith.isBounded_image hΩs.isBounded
  have hSc : IsPreconnected S := hΩc.isPreconnected.image _ e.continuous.continuousOn
  have hSne : S.Nonempty := hΩc.nonempty.image _
  have hS0 : volume S ≠ 0 := (hSo.measure_pos volume hSne).ne'
  obtain ⟨C, hC, hP⟩ := W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith
    (Ω := ⟨S, hSo⟩) (p := 2) hSL hSb hSc subset_rfl hS0
  refine ⟨C, hC, fun u => ?_⟩
  -- the rigid change of variables `g = e⁻¹ : S → Ω`
  set g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin N) :=
    e.symm.toAffineIsometryEquiv
  have hgfun : ⇑g = ⇑e.symm := rfl
  have hUV : ((⟨S, hSo⟩ : Opens _) : Set _) = g ⁻¹' Ω := by
    change e '' Ω = g ⁻¹' Ω
    rw [hgfun, e.image_eq_preimage_symm]
  have hUV' : S = g ⁻¹' Ω := hUV
  set v := W1p.compAffineIsometryEquivL (p := 2) g hUV u
  have hgmp : MeasurePreserving g volume volume := by
    rw [hgfun]; exact e.symm.measurePreserving
  have hmp : MeasurePreserving g (volume.restrict S) (volume.restrict Ω) := by
    have h := hgmp.restrict_preimage hΩs.isOpen.measurableSet
    rwa [← hUV'] at h
  have hemb : MeasurableEmbedding g := g.toHomeomorph.measurableEmbedding
  -- averages agree
  have havg : ⨍ y in S, W1p.value u (g y) = ⨍ x in Ω, W1p.value u x := by
    have hmeas : volume.real S = volume.real Ω := by
      rw [hUV', measureReal_def, measureReal_def,
        hgmp.measure_preimage hΩs.isOpen.measurableSet.nullMeasurableSet]
    have hint : ∫ y in S, W1p.value u (g y) = ∫ x in Ω, W1p.value u x := by
      rw [hUV']
      exact hgmp.setIntegral_preimage_emb hemb _ _
    rw [setAverage_eq, setAverage_eq, hmeas, hint]
  have hval : (W1p.value v : _ → ℝ) =ᵐ[volume.restrict S] fun y => W1p.value u (g y) :=
    W1p.value_compAffineIsometryEquivL_ae g hUV u
  have havg' : ⨍ y in S, W1p.value v y = ⨍ x in Ω, W1p.value u x := by
    rw [← havg, setAverage_eq, setAverage_eq, integral_congr_ae hval]
  have hm : AEStronglyMeasurable (fun x => W1p.value u x - ⨍ y in Ω, W1p.value u y)
      (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const
  have e1 : eLpNorm (fun x => W1p.value u x - ⨍ y in Ω, W1p.value u y) 2 (volume.restrict Ω) =
      eLpNorm (fun y => W1p.value v y - ⨍ z in S, W1p.value v z) 2 (volume.restrict S) := by
    rw [← eLpNorm_comp_measurePreserving hm hmp, havg']
    exact eLpNorm_congr_ae (hval.mono fun y hy => by simp only [Function.comp_apply, hy])
  have e2 : ‖W1p.gradient v‖ₑ = ‖W1p.gradient u‖ₑ := by
    have h := W1p.norm_gradient_compAffineIsometryEquivL (p := 2) g hUV u
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
    exact congrArg _ (NNReal.eq h)
  rw [e1, ← e2]
  exact hP v

/-- **Poincaré–Wirtinger on a smooth bounded connected domain**, in Tau Ceti's `W^{1,2}` form,
in every dimension. -/
theorem exists_w1pPoincare_of_isSmoothConnectedDomain {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ W1pPoincare Ω (isSmoothConnectedDomain_iff.1 hΩ).1.isOpen C := by
  rcases le_or_gt 2 N with hN | hN
  · exact exists_w1pPoincare_of_two_le hN hΩ
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  refine exists_w1pPoincare_of_convex hΩs.isOpen hΩs.isBounded ?_ hΩc.nonempty
  interval_cases N
  · exact (Set.subsingleton_of_subsingleton).convex
  · obtain ⟨a, b, -, rfl⟩ := eq_interval_of_isConnected hΩs.isOpen hΩs.isBounded hΩc
    have h1 : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | a < x 0} :=
      convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).isLinear a
    have h2 : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 < b} :=
      convex_halfSpace_lt (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).isLinear b
    exact h1.inter h2

/-- **The Poincaré–Wirtinger inequality on a smooth bounded connected domain**, for the
functions of the strong theory: `∫_Ω (u − ū)² ≤ C ∫_Ω |∇u|²`. -/
theorem exists_poincareWirtinger {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) : ∃ C : ℝ, 0 ≤ C ∧ PoincareWirtinger Ω C := by
  obtain ⟨C, hC, h⟩ := exists_w1pPoincare_of_isSmoothConnectedDomain hΩ
  exact ⟨C ^ 2, sq_nonneg _, poincareWirtinger_of_w1pPoincare _
    (isSmoothConnectedDomain_iff.1 hΩ).1.isBounded hC h⟩

/-- **Lam–Lou, (1.51)** (Proposition 1.3.19, p. 26): if `p^0 ≡ 0` and `μ_1(d)` is the principal
eigenvalue of (1.37) for every `d > 0`, then `lim_{d→∞} μ_1 = −(1/|Ω|) ∫_Ω c`. -/
theorem tendsto_atTop_1_51 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω) (μ1 : ℝ → ℝ)
    (hμ1 : ∀ d : ℝ, 0 < d → LamLou.IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (μ1 d)) :
    Tendsto μ1 atTop (𝓝 (-⨍ x in Ω, c x)) := by
  obtain ⟨C, hC, hPW⟩ := exists_poincareWirtinger hΩ
  exact tendsto_atTop_1_51_of_poincare hΩ hα hc hC hPW μ1 hμ1

/-- **The first two assertions of Lam–Lou, Proposition 1.3.19** (p. 26), exactly the first two
conjuncts of `lamlou_prop_1_3_19`: if `p^0 ≡ 0`, then (1.49)
`− max_{Ω̄} c ≤ μ_1 ≤ −(1/|Ω|) ∫_Ω c`, (1.50) `lim_{d→0+} μ_1 = − max_{Ω̄} c`, and (1.51)
`lim_{d→∞} μ_1 = −(1/|Ω|) ∫_Ω c`. -/
theorem prop_1_3_19_first_two {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω) :
    (∀ d : ℝ, 0 < d → ∀ μ : ℝ, LamLou.IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0 μ →
        -sSup (c '' Ω) ≤ μ ∧ μ ≤ -⨍ x in Ω, c x) ∧
    (∀ μ1 : ℝ → ℝ, (∀ d : ℝ, 0 < d → LamLou.IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (μ1 d)) →
        Tendsto μ1 (𝓝[>] 0) (𝓝 (-sSup (c '' Ω))) ∧
          Tendsto μ1 atTop (𝓝 (-⨍ x in Ω, c x))) := by
  obtain ⟨C, hC, hPW⟩ := exists_poincareWirtinger hΩ
  exact prop_1_3_19_first_two_of hΩ hα hc
    (Proof.lamlou_prop_1_3_16 hΩ hα hα1 hc (fun _ _ => le_rfl) (zero_p0_regular Ω α)).2 hC hPW

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
