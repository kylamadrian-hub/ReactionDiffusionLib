/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
public import ReactionDiffusionLib.LamLou.Internal.AppC.BonsallRadius
public import ReactionDiffusionLib.LamLou.Internal.AppC.LimitMap

/-!
# Lam–Lou, Lemma C.1.2 (proof)

Assembly of assertions 1–5 of Lam–Lou, Lemma C.1.2, with assertion 3 in the form
`f(x) >_K S(x)` on `C ∩ Int K`, `f(x) ≥_K S(x)` on `C`, and (S4) with `f` continuous.
Assertion 5 combines the eigenvector of
`ReactionDiffusionLib.LamLou.AppC.exists_eigenvector_of_strongly_positive` with the
identification `r̃_C(f) = μ` of
`ReactionDiffusionLib.LamLou.AppC.bonsallConeSpectralRadius_eq_of_eigenvector`.

## Main results

* `ReactionDiffusionLib.LamLou.AppC.exists_eigenvector_bonsall`
* `ReactionDiffusionLib.LamLou.AppC.lem_C_1_2`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix C, Lemma C.1.2.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A cone different from `{0}` has a nonzero element. -/
theorem exists_ne_zero_of_ne_singleton {C : Set X} (hC : IsCone C) (hne : C ≠ {0}) :
    ∃ e ∈ C, e ≠ 0 := by
  by_contra h
  push Not at h
  exact hne (Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem hC, h⟩)

/-- Lemma C.1.2(5) in the form used later: an eigenvector `x̃ ∈ C ∩ Int K`, `x̃ ≠ 0`, with
eigenvalue `μ > 0`, and `r̃_C(f) = μ`. -/
theorem exists_eigenvector_bonsall
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {S : X → X} (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    {f : X → X} (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f) (hfcont : ContinuousOn f C)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x)))
    (hne : C ≠ {0}) :
    ∃ xt ∈ C ∩ interior K, xt ≠ 0 ∧ ∃ μ : ℝ, 0 < μ ∧ f xt = μ • xt ∧
      bonsallConeSpectralRadius C f = ENNReal.ofReal μ := by
  have hhom := limitMap_smul hC hS1.1 hS4
  have hmono := limitMap_monotone hK.1 hC hS1.2 hS4
  have hpos := limitMap_mem_interior hK.1 hC hCK hSC hScont hS1 hS3 hfcont hS4
  obtain ⟨e, he, he0⟩ := exists_ne_zero_of_ne_singleton hC hne
  obtain ⟨xt, hxt, hxt0, μ, hμ, heig⟩ :=
    exists_eigenvector_of_strongly_positive hK.1 hC hCK hfC hfc hfcont hhom hmono hpos he he0
  exact ⟨xt, hxt, hxt0, μ, hμ, heig,
    bonsallConeSpectralRadius_eq_of_eigenvector hK.1 hC hCK hfC hfc hhom hmono hxt hxt0 hμ
      heig⟩

/-- **Lam–Lou, Lemma C.1.2** (statement of `lamlou_lem_C_1_2`). -/
theorem lem_C_1_2
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {S : X → X} (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    {f : X → X} (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f) (hfcont : ContinuousOn f C)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    (∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x) ∧
    (∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K) ∧
    ((∀ x ∈ C ∩ interior K, f x - S x ∈ K \ {0}) ∧ ∀ x ∈ C, f x - S x ∈ K) ∧
    (∀ x ∈ C \ {0}, f x ∈ interior K) ∧
    (C ≠ {0} → 0 < bonsallConeSpectralRadius C f ∧
      ∃ xt ∈ C ∩ interior K, f xt = (bonsallConeSpectralRadius C f).toReal • xt) := by
  refine ⟨limitMap_smul hC hS1.1 hS4, limitMap_monotone hK.1 hC hS1.2 hS4,
    ⟨limitMap_sub_mem_of_mem_interior hK.1 hC hS3 hS4,
      limitMap_sub_mem hK.1 hC hCK hSC hScont hS1 hS3 hfcont hS4⟩,
    limitMap_mem_interior hK.1 hC hCK hSC hScont hS1 hS3 hfcont hS4, fun hne => ?_⟩
  obtain ⟨xt, hxt, -, μ, hμ, heig, hr⟩ :=
    exists_eigenvector_bonsall hK hC hCK hSC hScont hS1 hS3 hfC hfc hfcont hS4 hne
  rw [hr, ENNReal.toReal_ofReal hμ.le]
  exact ⟨ENNReal.ofReal_pos.mpr hμ, xt, hxt, heig⟩

end ReactionDiffusionLib.LamLou.AppC

end
