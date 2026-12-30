/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Theorem 2, existence: real-variable lemmas

Lemmas on functions of one real variable used to show that the variational solution satisfies
the time-measurable viscosity inequalities (Lions–Perthame (9), Calvez–Lam Definition 13):

* `aestronglyMeasurable_of_eventually_lt`, `aestronglyMeasurable_of_eventually_gt`: a function
  that is lower (upper) semicontinuous at all but countably many points of `(a, b)` is a.e.
  strongly measurable on `(a, b)`;
* `eventually_lt_of_isGLB`, `eventually_gt_of_isLUB`: the infimum (supremum) of a continuous
  function over the maximum (minimum) points of a continuous family is lower (upper)
  semicontinuous;
* `lipschitzOnWith_of_isGreatest`, `lipschitzOnWith_of_isLeast`: the maximum (minimum) of a
  family that is uniformly Lipschitz in `t` is Lipschitz;
* `nonpos_of_hasDerivAt_of_eventually_le`, `nonneg_of_hasDerivAt_of_eventually_le`: sign of a
  derivative at a one-sided extremum from the left;
* `integral_mul_le_integral_mul_deriv`, `integral_mul_deriv_le_integral_mul`: from the a.e.
  inequality `m′ + S ≤ 0` (`≥ 0`) for a Lipschitz `m` to its distributional form;
* `countable_not_continuousAt_of_boundedVariationOn`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology
open scoped NNReal

/-- A function of bounded variation on `(0, T)` is continuous at all but countably many points
of `(0, T)`. -/
theorem countable_not_continuousAt_of_boundedVariationOn {I : ℝ → ℝ} {T : ℝ}
    (hI : BoundedVariationOn I (Ioo 0 T)) : {s ∈ Ioo 0 T | ¬ContinuousAt I s}.Countable := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hI.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  refine (hp.countable_not_continuousWithinAt.union
    hq.countable_not_continuousWithinAt).mono ?_
  rintro s ⟨hs, hns⟩
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hcon
  refine hns ?_
  rw [hpq]
  exact ((hcon.1 hs).sub (hcon.2 hs)).continuousAt (isOpen_Ioo.mem_nhds hs)

/-- A function that is lower semicontinuous at all points of `(a, b)` outside a countable set
is a.e. strongly measurable on `(a, b)`. -/
theorem aestronglyMeasurable_of_eventually_lt {f : ℝ → ℝ} {a b : ℝ} {D : Set ℝ}
    (hD : D.Countable) (hf : ∀ t ∈ Ioo a b, t ∉ D → ∀ c < f t, ∀ᶠ r in 𝓝 t, c < f r) :
    AEStronglyMeasurable f (volume.restrict (Ioo a b)) := by
  classical
  set g : ℝ → ℝ := (Ioo a b).piecewise f 0 with hg
  have hA : ∀ c : ℝ, MeasurableSet (Ioo a b ∩ {t | c < f t}) := fun c ↦ by
    have e : Ioo a b ∩ {t | c < f t} =
        (interior {t | c < f t} ∩ Ioo a b) ∪ (D ∩ (Ioo a b ∩ {t | c < f t})) := by
      ext t
      refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · by_cases htD : t ∈ D
        · exact Or.inr ⟨htD, ht⟩
        · exact Or.inl ⟨mem_interior_iff_mem_nhds.mpr (hf t ht.1 htD c ht.2), ht.1⟩
      · rcases ht with ht | ht
        · exact ⟨ht.2, interior_subset ht.1⟩
        · exact ht.2
    rw [e]
    exact (isOpen_interior.measurableSet.inter measurableSet_Ioo).union
      (hD.mono inter_subset_left).measurableSet
  have hgm : Measurable g := by
    refine measurable_of_Ioi fun c ↦ ?_
    have e : g ⁻¹' Ioi c = (Ioo a b ∩ {t | c < f t}) ∪ ((Ioo a b)ᶜ ∩ {_t | c < (0 : ℝ)}) := by
      ext t
      by_cases ht : t ∈ Ioo a b <;> simp [hg, ht]
    rw [e]
    exact (hA c).union (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  refine hgm.aestronglyMeasurable.congr ?_
  exact piecewise_ae_eq_restrict measurableSet_Ioo.nullMeasurableSet

/-- A function that is upper semicontinuous at all points of `(a, b)` outside a countable set
is a.e. strongly measurable on `(a, b)`. -/
theorem aestronglyMeasurable_of_eventually_gt {f : ℝ → ℝ} {a b : ℝ} {D : Set ℝ}
    (hD : D.Countable) (hf : ∀ t ∈ Ioo a b, t ∉ D → ∀ c > f t, ∀ᶠ r in 𝓝 t, f r < c) :
    AEStronglyMeasurable f (volume.restrict (Ioo a b)) := by
  have h := aestronglyMeasurable_of_eventually_lt (f := fun t ↦ -f t) hD fun t ht htD c hc ↦ by
    filter_upwards [hf t ht htD (-c) (by linarith)] with r hr
    linarith
  exact h.neg.congr (Eventually.of_forall fun t ↦ by simp)

/-- **Lower semicontinuity of the infimum over the maximum points.** If `F(t, ·) ≤ m(t)` with
maximum points (near `t`) in a compact set `B`, `F`, `h` continuous at `{t} × B` and `m`
continuous at `t`, then `S(t) = inf {h(t, y) | F(t, y) = m(t)}` is lower semicontinuous at `t`. -/
theorem eventually_lt_of_isGLB {X : Type*} [TopologicalSpace X] {B : Set X} (hB : IsCompact B)
    {F h : ℝ → X → ℝ} {m S : ℝ → ℝ} {t : ℝ}
    (hF : ∀ y ∈ B, ContinuousAt (fun z : ℝ × X ↦ F z.1 z.2) (t, y))
    (hh : ∀ y ∈ B, ContinuousAt (fun z : ℝ × X ↦ h z.1 z.2) (t, y))
    (hm : ContinuousAt m t) (hle : ∀ y, F t y ≤ m t)
    (hS : IsGLB (h t '' {y | F t y = m t}) (S t))
    (hev : ∀ᶠ r in 𝓝 t, (∀ y, F r y = m r → y ∈ B) ∧ IsGLB (h r '' {y | F r y = m r}) (S r)) :
    ∀ c < S t, ∀ᶠ r in 𝓝 t, c < S r := by
  intro c hc
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  have key : ∀ᶠ r in 𝓝 t, ∀ y ∈ B, F r y = m r → c' < h r y := by
    refine hB.eventually_forall_of_forall_eventually fun y hy ↦ ?_
    rcases (hle y).lt_or_eq with hlt | heq
    · have hc : ContinuousAt (fun z : ℝ × X ↦ F z.1 z.2 - m z.1) (t, y) :=
        (hF y hy).sub (ContinuousAt.comp (g := m) (f := Prod.fst) hm continuousAt_fst)
      filter_upwards [hc.eventually (gt_mem_nhds (sub_neg.mpr hlt))] with z hz hzeq
      exact absurd hz (by simp [hzeq])
    · have h1 : S t ≤ h t y := hS.1 ⟨y, heq, rfl⟩
      filter_upwards [(hh y hy).eventually (lt_mem_nhds (hc'.trans_le h1))] with z hz _
      exact hz
  filter_upwards [key, hev] with r hr hr'
  refine hcc'.trans_le ((le_isGLB_iff hr'.2).mpr ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact (hr y (hr'.1 y hy) hy).le

/-- **Upper semicontinuity of the supremum over the minimum points.** -/
theorem eventually_gt_of_isLUB {X : Type*} [TopologicalSpace X] {B : Set X} (hB : IsCompact B)
    {F h : ℝ → X → ℝ} {m S : ℝ → ℝ} {t : ℝ}
    (hF : ∀ y ∈ B, ContinuousAt (fun z : ℝ × X ↦ F z.1 z.2) (t, y))
    (hh : ∀ y ∈ B, ContinuousAt (fun z : ℝ × X ↦ h z.1 z.2) (t, y))
    (hm : ContinuousAt m t) (hle : ∀ y, m t ≤ F t y)
    (hS : IsLUB (h t '' {y | F t y = m t}) (S t))
    (hev : ∀ᶠ r in 𝓝 t, (∀ y, F r y = m r → y ∈ B) ∧ IsLUB (h r '' {y | F r y = m r}) (S r)) :
    ∀ c > S t, ∀ᶠ r in 𝓝 t, S r < c := by
  intro c hc
  obtain ⟨c', hc', hcc'⟩ := exists_between hc
  have key : ∀ᶠ r in 𝓝 t, ∀ y ∈ B, F r y = m r → h r y < c' := by
    refine hB.eventually_forall_of_forall_eventually fun y hy ↦ ?_
    rcases (hle y).lt_or_eq with hlt | heq
    · have hc : ContinuousAt (fun z : ℝ × X ↦ F z.1 z.2 - m z.1) (t, y) :=
        (hF y hy).sub (ContinuousAt.comp (g := m) (f := Prod.fst) hm continuousAt_fst)
      filter_upwards [hc.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with z hz hzeq
      exact absurd hz (by simp [hzeq])
    · have h1 : h t y ≤ S t := hS.1 ⟨y, heq.symm, rfl⟩
      filter_upwards [(hh y hy).eventually (gt_mem_nhds (h1.trans_lt hc'))] with z hz _
      exact hz
  filter_upwards [key, hev] with r hr hr'
  refine ((isLUB_le_iff hr'.2).mpr ?_).trans_lt hcc'
  rintro _ ⟨y, hy, rfl⟩
  exact (hr y (hr'.1 y hy) hy).le

/-- The maximum of a family `F(·, y)`, `y ∈ B`, that is uniformly `Λ`-Lipschitz in `t`, with
maximum points in `B`, is `Λ`-Lipschitz. -/
theorem lipschitzOnWith_of_isGreatest {X : Type*} {A : Set ℝ} {B : Set X} {F : ℝ → X → ℝ}
    {m : ℝ → ℝ} {Λ : ℝ≥0} (hle : ∀ t ∈ A, ∀ y, F t y ≤ m t)
    (hatt : ∀ t ∈ A, ∃ y ∈ B, F t y = m t)
    (hF : ∀ t ∈ A, ∀ s ∈ A, ∀ y ∈ B, |F t y - F s y| ≤ Λ * |t - s|) :
    LipschitzOnWith Λ m A := by
  have key : ∀ t ∈ A, ∀ s ∈ A, m s - m t ≤ Λ * |t - s| := fun t ht s hs ↦ by
    obtain ⟨y, hy, hys⟩ := hatt s hs
    have h1 := hle t ht y
    have h2 := (abs_le.mp (hF t ht s hs y hy)).1
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  have h1 := key s hs t ht
  rw [abs_sub_comm] at h1
  exact ⟨h1, key t ht s hs⟩

/-- The minimum of a family `F(·, y)`, `y ∈ B`, that is uniformly `Λ`-Lipschitz in `t`, with
minimum points in `B`, is `Λ`-Lipschitz. -/
theorem lipschitzOnWith_of_isLeast {X : Type*} {A : Set ℝ} {B : Set X} {F : ℝ → X → ℝ}
    {m : ℝ → ℝ} {Λ : ℝ≥0} (hle : ∀ t ∈ A, ∀ y, m t ≤ F t y)
    (hatt : ∀ t ∈ A, ∃ y ∈ B, F t y = m t)
    (hF : ∀ t ∈ A, ∀ s ∈ A, ∀ y ∈ B, |F t y - F s y| ≤ Λ * |t - s|) :
    LipschitzOnWith Λ m A := by
  have key : ∀ t ∈ A, ∀ s ∈ A, m t - m s ≤ Λ * |t - s| := fun t ht s hs ↦ by
    obtain ⟨y, hy, hys⟩ := hatt s hs
    have h1 := hle t ht y
    have h2 := (abs_le.mp (hF t ht s hs y hy)).2
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  have h1 := key s hs t ht
  rw [abs_sub_comm] at h1
  exact ⟨key t ht s hs, h1⟩

/-- If `P(t₀) ≤ P(r)` for `r < t₀` close to `t₀`, then `P′(t₀) ≤ 0`. -/
theorem nonpos_of_hasDerivAt_of_eventually_le {P : ℝ → ℝ} {P' t₀ : ℝ} (hP : HasDerivAt P P' t₀)
    (h : ∀ᶠ r in 𝓝[<] t₀, P t₀ ≤ P r) : P' ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hP).mono_left (nhdsLT_le_nhdsNE t₀)
  refine le_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with r hr hrlt
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) (sub_nonpos.mpr (le_of_lt hrlt))

/-- If `P(r) ≤ P(t₀)` for `r < t₀` close to `t₀`, then `0 ≤ P′(t₀)`. -/
theorem nonneg_of_hasDerivAt_of_eventually_le {P : ℝ → ℝ} {P' t₀ : ℝ} (hP : HasDerivAt P P' t₀)
    (h : ∀ᶠ r in 𝓝[<] t₀, P r ≤ P t₀) : 0 ≤ P' := by
  have h1 := nonpos_of_hasDerivAt_of_eventually_le (P := fun r ↦ -P r) hP.neg (by
    filter_upwards [h] with r hr
    linarith)
  linarith

/-- **From `m′ + S ≤ 0` a.e. to `𝒟′`.** For `m` Lipschitz on `[α, β]`, `S` integrable there and
`S ≤ −m′` a.e. on `(α, β)`: `∫ S ψ ≤ ∫ m ψ′` for every `C¹` function `ψ ≥ 0` supported in
`(α, β)`. -/
theorem integral_mul_le_integral_mul_deriv {m S ψ : ℝ → ℝ} {α β : ℝ} {Λ : ℝ≥0} (hαβ : α ≤ β)
    (hm : LipschitzOnWith Λ m (Icc α β)) (hS : IntegrableOn S (Icc α β))
    (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ Ioo α β) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo α β)), S t ≤ -deriv m t) :
    ∫ t, S t * ψ t ≤ ∫ t, m t * deriv ψ t := by
  have hψα : ψ α = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl α (hsupp hmem).1
  have hψβ : ψ β = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl β (hsupp hmem).2
  have hmac : AbsolutelyContinuousOnInterval m α β :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := Λ) (by rwa [uIcc_of_le hαβ])
  have hψac : AbsolutelyContinuousOnInterval ψ α β := hψ.contDiffOn.absolutelyContinuousOnInterval
  have hibp := hmac.integral_mul_deriv_eq_deriv_mul hψac
  rw [hψα, hψβ, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hsub : ∀ f : ℝ → ℝ, Function.support (fun t ↦ f t * ψ t) ⊆ Ioc α β := fun f t ht ↦ by
    have h2 : ψ t ≠ 0 := fun h0 ↦ ht (by simp [h0])
    have h4 := hsupp (subset_tsupport _ h2)
    exact ⟨h4.1, h4.2.le⟩
  have hsub' : Function.support (fun t ↦ m t * deriv ψ t) ⊆ Ioc α β := fun t ht ↦ by
    have h2 : deriv ψ t ≠ 0 := fun h0 ↦ ht (by simp [h0])
    have h4 := hsupp (tsupport_deriv_subset (subset_tsupport _ h2))
    exact ⟨h4.1, h4.2.le⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hsub S),
    ← intervalIntegral.integral_eq_integral_of_support_subset hsub', hibp]
  have hψc : Continuous ψ := hψ.continuous
  have hi1 : IntervalIntegrable (fun t ↦ S t * ψ t) volume α β :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).mpr
      (hS.mul_continuousOn hψc.continuousOn isCompact_Icc)
  have hi2 : IntervalIntegrable (fun t ↦ -deriv m t * ψ t) volume α β :=
    hmac.intervalIntegrable_deriv.neg.mul_continuousOn hψc.continuousOn
  have hle : ∫ t in α..β, S t * ψ t ≤ ∫ t in α..β, -deriv m t * ψ t := by
    refine intervalIntegral.integral_mono_ae_restrict hαβ hi1 hi2 ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hae] with t ht
    exact mul_le_mul_of_nonneg_right ht (hψ0 t)
  have e : ∫ t in α..β, -deriv m t * ψ t = -∫ t in α..β, deriv m t * ψ t := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith

/-- **From `m′ + S ≥ 0` a.e. to `𝒟′`.** -/
theorem integral_mul_deriv_le_integral_mul {m S ψ : ℝ → ℝ} {α β : ℝ} {Λ : ℝ≥0} (hαβ : α ≤ β)
    (hm : LipschitzOnWith Λ m (Icc α β)) (hS : IntegrableOn S (Icc α β))
    (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ Ioo α β) (hψ0 : ∀ t, 0 ≤ ψ t)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo α β)), -deriv m t ≤ S t) :
    ∫ t, m t * deriv ψ t ≤ ∫ t, S t * ψ t := by
  have h := integral_mul_le_integral_mul_deriv (m := fun t ↦ -m t) (S := fun t ↦ -S t) hαβ
    hm.neg hS.neg hψ hsupp hψ0 (by
      filter_upwards [hae] with t ht
      rw [deriv.fun_neg]
      linarith)
  simp only [neg_mul, integral_neg] at h
  linarith

end CalvezLam.Internal
