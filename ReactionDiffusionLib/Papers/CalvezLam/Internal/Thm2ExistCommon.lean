/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueBasic
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Theorem 2, existence: common lemmas

Lemmas shared by the proofs that the variational solution is a time-measurable viscosity
subsolution (Lions–Perthame (9)) and supersolution (Calvez–Lam, Definition 13):

* `exists_abs_sub_le_of_locallyLipschitzOn`: a function locally Lipschitz on `[0, T) × ℝᵈ` is
  uniformly Lipschitz in `t` on `[c₁, c₂] × B̄(0, R)`;
* `continuousAt_of_locallyLipschitzOn`;
* `intervalIntegrable_comp_of_continuous`, `hasDerivAt_integral_comp`: integrals of
  `s ↦ G(I(s), γ(s))` for `G` continuous and `I` of bounded variation, and their derivative at a
  point of continuity of `I`;
* `abs_le_of_isGLB`, `abs_le_of_isLUB`: bounds on an infimum/supremum of a bounded image.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric
open scoped NNReal

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {I : ℝ → ℝ} {T : ℝ}

/-- A function locally Lipschitz on `[0, T) × ℝᵈ` is uniformly Lipschitz in `t` on
`[c₁, c₂] × B̄(0, R)` for `0 ≤ c₁`, `c₂ < T`. -/
theorem exists_abs_sub_le_of_locallyLipschitzOn {u : ℝ → 𝔼 → ℝ}
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2)) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ < T) (R : ℝ) :
    ∃ Λ : ℝ≥0, ∀ t ∈ Icc c₁ c₂, ∀ s ∈ Icc c₁ c₂, ∀ y ∈ closedBall (0 : 𝔼) R,
      |u t y - u s y| ≤ Λ * |t - s| := by
  have hsub : Icc c₁ c₂ ×ˢ closedBall (0 : 𝔼) R ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun z hz ↦ ⟨⟨hc₁.trans hz.1.1, hz.1.2.trans_lt hc₂⟩, mem_univ _⟩
  obtain ⟨Λ, hΛ⟩ := (hu.mono hsub).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨Λ, fun t ht s hs y hy ↦ ?_⟩
  have h1 := hΛ.dist_le_mul (t, y) ⟨ht, hy⟩ (s, y) ⟨hs, hy⟩
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h1
  exact h1

/-- A function locally Lipschitz on `[0, T) × ℝᵈ` is continuous at the points of
`(0, T) × ℝᵈ`. -/
theorem continuousAt_of_locallyLipschitzOn {u : ℝ → 𝔼 → ℝ}
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (y : 𝔼) : ContinuousAt (fun z : ℝ × 𝔼 ↦ u z.1 z.2) (t, y) :=
  (hu.continuousOn.continuousWithinAt ⟨⟨ht.1.le, ht.2⟩, mem_univ _⟩).continuousAt
    (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) univ_mem)

/-- For `G` continuous, `I` of bounded variation on `(0, T)` and `γ` continuous,
`s ↦ G(I(s), γ(s))` is integrable on `[r, t] ⊆ [0, T)`. -/
theorem intervalIntegrable_comp_of_continuous {G : ℝ → 𝔼 → ℝ}
    (hG : Continuous fun z : ℝ × 𝔼 ↦ G z.1 z.2) (hI : BoundedVariationOn I (Ioo 0 T))
    {γ : ℝ → 𝔼} (hγ : Continuous γ) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t < T) :
    IntervalIntegrable (fun s ↦ G (I s) (γ s)) volume r t := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hγ.continuousOn
  have hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ (fun i x (_ : 𝔼) ↦ G i x) z.1 z.2.1 z.2.2) :=
    hG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h0 := intervalIntegrable_comp_of_bounded (L := fun i x (_ : 𝔼) ↦ G i x) hL
    hI ⟨hr.trans hrt, ht⟩
    hγ.aestronglyMeasurable (aestronglyMeasurable_const (b := (0 : 𝔼))) (K := K) (R := 0)
    (fun s hs ↦ hK s ⟨hs.1.le, hs.2⟩) (fun _ _ ↦ by simp)
  exact h0.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (hr.trans hrt)]; exact ⟨hr, hrt⟩)
    right_mem_uIcc)

/-- **Derivative of `r ↦ ∫_{t₀}^r G(I(s), γ(s)) ds`** at a point `t₀ ∈ (0, T)` of continuity
of `I`. -/
theorem hasDerivAt_integral_comp {G : ℝ → 𝔼 → ℝ}
    (hG : Continuous fun z : ℝ × 𝔼 ↦ G z.1 z.2) (hI : BoundedVariationOn I (Ioo 0 T))
    {γ : ℝ → 𝔼} (hγ : Continuous γ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hIc : ContinuousAt I t₀) :
    HasDerivAt (fun r ↦ ∫ s in t₀..r, G (I s) (γ s)) (G (I t₀) (γ t₀)) t₀ := by
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ G (I s) (γ s)) (𝓝 t₀) volume :=
    ⟨Ioo 0 T, Ioo_mem_nhds ht₀.1 ht₀.2, hG.comp_aestronglyMeasurable
      ((aemeasurable_of_boundedVariationOn hI).aestronglyMeasurable.prodMk
        hγ.aestronglyMeasurable)⟩
  have hcont : ContinuousAt (fun s ↦ G (I s) (γ s)) t₀ :=
    ContinuousAt.comp (g := fun z : ℝ × 𝔼 ↦ G z.1 z.2) (f := fun s ↦ (I s, γ s))
      hG.continuousAt (hIc.prodMk hγ.continuousAt)
  exact intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hmeas hcont

/-- A greatest lower bound of a nonempty image bounded by `B` in absolute value is bounded by
`B`. -/
theorem abs_le_of_isGLB {X : Type*} {A : Set X} {f : X → ℝ} {s B : ℝ} (hA : A.Nonempty)
    (hB : ∀ y ∈ A, |f y| ≤ B) (hs : IsGLB (f '' A) s) : |s| ≤ B := by
  obtain ⟨y₀, hy₀⟩ := hA
  have h1 : s ≤ f y₀ := hs.1 ⟨y₀, hy₀, rfl⟩
  have h2 : -B ≤ s := (le_isGLB_iff hs).mpr (by
    rintro _ ⟨y, hy, rfl⟩
    exact (abs_le.mp (hB y hy)).1)
  exact abs_le.mpr ⟨h2, h1.trans (abs_le.mp (hB y₀ hy₀)).2⟩

/-- A least upper bound of a nonempty image bounded by `B` in absolute value is bounded by
`B`. -/
theorem abs_le_of_isLUB {X : Type*} {A : Set X} {f : X → ℝ} {s B : ℝ} (hA : A.Nonempty)
    (hB : ∀ y ∈ A, |f y| ≤ B) (hs : IsLUB (f '' A) s) : |s| ≤ B := by
  obtain ⟨y₀, hy₀⟩ := hA
  have h1 : f y₀ ≤ s := hs.1 ⟨y₀, hy₀, rfl⟩
  have h2 : s ≤ B := (isLUB_le_iff hs).mpr (by
    rintro _ ⟨y, hy, rfl⟩
    exact (abs_le.mp (hB y hy)).2)
  exact abs_le.mpr ⟨(abs_le.mp (hB y₀ hy₀)).1.trans h1, h2⟩

/-- A function a.e. strongly measurable and bounded on `(a, b)` is integrable there. -/
theorem integrableOn_Ioo_of_abs_le {S : ℝ → ℝ} {a b B : ℝ}
    (hS : AEStronglyMeasurable S (volume.restrict (Ioo a b))) (hB : ∀ t ∈ Ioo a b, |S t| ≤ B) :
    IntegrableOn S (Ioo a b) :=
  ⟨hS, HasFiniteIntegral.restrict_of_bounded (C := B) measure_Ioo_lt_top
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact hB t ht))⟩

end CalvezLam.Internal
