/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesG
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesL3
public import ReactionDiffusionLib.Papers.CalvezLam.VariationalSolution
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# First properties of the variational solution (1.4)

Calvez–Lam (arXiv:1809.05317v1), (1.4), Lemma 6 Step #1 (first lines) and Lemma 7 (pp. 8, 10).
For a continuous Lagrangian `L` with the lower bound of (L3), `g ≥ 0` and `I` of bounded
variation on `(0, T)`:

* `I` is bounded and a.e. measurable on `(0, T)`; `s ↦ L(I(s), γ(s), w(s))` is integrable on
  `(0, t)` for bounded measurable `γ`, `w` (`intervalIntegrable_comp_of_bounded`);
* the constant curve gives `V(t, x) ≤ ∫₀ᵗ L(I(s), x, 0) ds + g(x)`
  (`variationalSolution_le_const`), and (L3) gives `V(t, x) ≥ −C_Θ t`
  (`neg_mul_le_variationalSolution`); hence `V` is finite on `[0, T) × ℝᵈ`
  (`coe_toReal_variationalSolution`), and `V(0, ·) = g` (`variationalSolution_zero`);
* the `W^{1,1}` estimate behind (2.2): `A ∫₀ᵗ |γ̇| − C t ≤ ∫₀ᵗ L(I, γ, γ̇)` for every admissible
  curve (`mul_integral_norm_deriv_sub_le_action`);
* Lemma 7: "`V(t, x) ≥ min(|x|/2, min_{|x'| ≥ |x|/2} g(x')) − Ct`"
  (`sub_mul_le_variationalSolution`), and the resulting uniform coercivity of `V(t, ·)`
  (`exists_norm_le_of_variationalSolution_le`).

No minimising curve is used: the estimates are proved for every admissible curve.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T t : ℝ}

/-! ### `I` of bounded variation -/

/-- A function of bounded variation on `(0, T)` takes values in some `(−J, J)` there. -/
theorem exists_mem_Ioo_of_boundedVariationOn (hI : BoundedVariationOn I (Ioo 0 T)) :
    ∃ J > (0 : ℝ), ∀ s ∈ Ioo 0 T, I s ∈ Ioo (-J) J := by
  by_cases hne : (Ioo (0 : ℝ) T).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨|I s₀| + (eVariationOn I (Ioo 0 T)).toReal + 1, by positivity, fun s hs ↦ ?_⟩
    have h := hI.dist_le hs hs₀
    rw [Real.dist_eq] at h
    rw [mem_Ioo, ← abs_lt]
    have h1 : |I s| ≤ |I s - I s₀| + |I s₀| := by
      simpa using abs_add_le (I s - I s₀) (I s₀)
    linarith
  · exact ⟨1, one_pos, fun s hs ↦ absurd ⟨s, hs⟩ hne⟩

/-- A function of bounded variation on `(0, T)` is a.e. measurable there. -/
theorem aemeasurable_of_boundedVariationOn (hI : BoundedVariationOn I (Ioo 0 T)) :
    AEMeasurable I (volume.restrict (Ioo 0 T)) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hI.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  exact (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hp).sub
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hq)

/-- For `L` continuous, `I` of bounded variation on `(0, T)`, `t < T`, and bounded a.e.
measurable `γ`, `w`, the function `s ↦ L(I(s), γ(s), w(s))` is integrable on `(0, t)`. -/
theorem intervalIntegrable_comp_of_bounded
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) {γ w : ℝ → 𝔼}
    (hγ : AEStronglyMeasurable γ (volume.restrict (Ioc 0 t)))
    (hw : AEStronglyMeasurable w (volume.restrict (Ioc 0 t))) {K R : ℝ}
    (hγK : ∀ s ∈ Ioc 0 t, ‖γ s‖ ≤ K) (hwR : ∀ s ∈ Ioc 0 t, ‖w s‖ ≤ R) :
    IntervalIntegrable (fun s ↦ L (I s) (γ s) (w s)) volume 0 t := by
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hIm : AEMeasurable I (volume.restrict (Ioc 0 t)) :=
    (aemeasurable_of_boundedVariationOn hI).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hcomp : IsCompact
      (Icc (-J) J ×ˢ (Metric.closedBall (0 : 𝔼) K ×ˢ Metric.closedBall (0 : 𝔼) R)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hL.continuousOn
  refine ⟨hL.comp_aestronglyMeasurable (hIm.aestronglyMeasurable.prodMk (hγ.prodMk hw)),
    HasFiniteIntegral.restrict_of_bounded (C := C) (by simp) ?_⟩
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
  exact hC (I s, γ s, w s) ⟨⟨(hIJ s (hsub hs)).1.le, (hIJ s (hsub hs)).2.le⟩,
    by simpa using hγK s hs, by simpa using hwR s hs⟩

/-! ### Upper bounds: admissible curves -/

/-- Every admissible curve bounds the variational solution from above. -/
theorem variationalSolution_le {x : 𝔼} {γ : ℝ → 𝔼}
    (hγ : AbsolutelyContinuousOnInterval γ 0 t) (hx : γ t = x)
    (hint : IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s)) volume 0 t) :
    variationalSolution L I g t x ≤
      (((∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) : ℝ) : EReal) :=
  iInf₂_le γ ⟨hγ, hx, hint⟩

/-- The constant curve: `V(t, x) ≤ ∫₀ᵗ L(I(s), x, 0) ds + g(x)` (right-hand side of (2.2)). -/
theorem variationalSolution_le_const
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) (x : 𝔼) :
    variationalSolution L I g t x ≤ (((∫ s in (0 : ℝ)..t, L (I s) x 0) + g x : ℝ) : EReal) := by
  have hint : IntervalIntegrable (fun s ↦ L (I s) x 0) volume 0 t :=
    intervalIntegrable_comp_of_bounded hL hI ht aestronglyMeasurable_const
      aestronglyMeasurable_const (K := ‖x‖) (R := 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
  have h := variationalSolution_le (L := L) (I := I) (g := g) (γ := fun _ ↦ x) (t := t) (x := x)
    ((LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval) rfl
    (by simpa using hint)
  simpa using h

/-- `V(0, ·) = g`. -/
theorem variationalSolution_zero (L : ℝ → 𝔼 → 𝔼 → ℝ) (I : ℝ → ℝ) (g : 𝔼 → ℝ) (x : 𝔼) :
    variationalSolution L I g 0 x = (g x : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun γ hγ ↦ ?_)
  · have h := variationalSolution_le (L := L) (I := I) (g := g) (γ := fun _ ↦ x) (t := 0)
      (x := x) (.refl _ _) rfl IntervalIntegrable.refl
    simpa using h
  · rw [intervalIntegral.integral_same, zero_add, hγ.2.1]

/-! ### Lower bounds from (L3) -/

/-- A superlinear `Θ ≥ 0` dominates every linear function up to a constant. -/
theorem exists_mul_sub_le_of_superlinear {Θ : ℝ → ℝ} (hΘ : ∀ r, 0 ≤ r → 0 ≤ Θ r)
    (hΘs : Tendsto (fun r ↦ Θ r / r) atTop atTop) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 ≤ r → A * r - C ≤ Θ r := by
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (hΘs.eventually_ge_atTop A)
  refine ⟨|A| * max r₀ 1, by positivity, fun r hr ↦ ?_⟩
  by_cases hrr : max r₀ 1 ≤ r
  · have hpos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hrr
    have h1 := hr₀ r ((le_max_left _ _).trans hrr)
    rw [le_div_iff₀ hpos] at h1
    have h2 : 0 ≤ |A| * max r₀ 1 := by positivity
    linarith
  · have h1 : A * r ≤ |A| * max r₀ 1 :=
      (mul_le_mul_of_nonneg_right (le_abs_self A) hr).trans
        (mul_le_mul_of_nonneg_left (not_le.mp hrr).le (abs_nonneg A))
    linarith [hΘ r hr]

/-- `V(t, x) ≥ −C_Θ t` under the lower bound of (L3) and `g ≥ 0`. -/
theorem neg_mul_le_variationalSolution {CΘ J : ℝ} {Θ : ℝ → ℝ} (hΘ : ∀ r, 0 ≤ r → 0 ≤ Θ r)
    (hLb : ∀ i ∈ Ioo (-J) J, ∀ x v : 𝔼, Θ ‖v‖ - CΘ ≤ L i x v)
    (hIJ : ∀ s ∈ Ioo 0 T, I s ∈ Ioo (-J) J) (hg : ∀ x, 0 ≤ g x) (ht : t ∈ Ico 0 T) (x : 𝔼) :
    ((-(CΘ * t) : ℝ) : EReal) ≤ variationalSolution L I g t x := by
  refine le_iInf₂ fun γ hγ ↦ ?_
  rw [EReal.coe_le_coe_iff]
  have h1 : ∫ _ in (0 : ℝ)..t, (-CΘ) ≤ ∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s) :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht.1 intervalIntegrable_const hγ.2.2
      (fun s hs ↦ by
        have := hLb (I s) (hIJ s ⟨hs.1, hs.2.trans ht.2⟩) (γ s) (deriv γ s)
        linarith [hΘ _ (norm_nonneg (deriv γ s))])
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : (t - 0) * -CΘ = -(CΘ * t) := by ring
  linarith [hg (γ 0)]

/-- The displacement of an absolutely continuous curve is at most the length. -/
theorem norm_sub_le_integral_norm_deriv {γ : ℝ → 𝔼} (ht : 0 ≤ t)
    (hγ : AbsolutelyContinuousOnInterval γ 0 t) :
    ‖γ t - γ 0‖ ≤ ∫ s in (0 : ℝ)..t, ‖deriv γ s‖ := by
  rw [← hγ.integral_deriv_eq_sub_of_finiteDimensional]
  exact intervalIntegral.norm_integral_le_integral_norm ht

/-- The estimate behind (2.2): for every `A` there is `C` with
`A ∫₀ᵗ |γ̇| − C t ≤ ∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds` for all admissible curves, `t ∈ [0, T)`. -/
theorem mul_integral_norm_deriv_sub_le_action {CΘ J : ℝ} {Θ : ℝ → ℝ}
    (hΘ : ∀ r, 0 ≤ r → 0 ≤ Θ r) (hΘs : Tendsto (fun r ↦ Θ r / r) atTop atTop)
    (hLb : ∀ i ∈ Ioo (-J) J, ∀ x v : 𝔼, Θ ‖v‖ - CΘ ≤ L i x v)
    (hIJ : ∀ s ∈ Ioo 0 T, I s ∈ Ioo (-J) J) (A : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ γ : ℝ → 𝔼, AbsolutelyContinuousOnInterval γ 0 t →
      IntervalIntegrable (fun s ↦ L (I s) (γ s) (deriv γ s)) volume 0 t →
      A * (∫ s in (0 : ℝ)..t, ‖deriv γ s‖) - C * t ≤
        ∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s) := by
  obtain ⟨C, -, hC⟩ := exists_mul_sub_le_of_superlinear hΘ hΘs A
  refine ⟨C + CΘ, fun t ht γ hγ hint ↦ ?_⟩
  have hd : IntervalIntegrable (fun s ↦ ‖deriv γ s‖) volume 0 t :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional.norm
  have h1 : ∫ s in (0 : ℝ)..t, (A * ‖deriv γ s‖ - (C + CΘ)) ≤
      ∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s) :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      ((hd.const_mul A).sub intervalIntegrable_const) hint
      (fun s hs ↦ by
        have := hLb (I s) (hIJ s ⟨hs.1, hs.2.trans ht.2⟩) (γ s) (deriv γ s)
        linarith [hC _ (norm_nonneg (deriv γ s))])
  rw [intervalIntegral.integral_sub (hd.const_mul A) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : (t - 0) * (C + CΘ) = (C + CΘ) * t := by ring
  linarith

/-- **Calvez–Lam, Lemma 7** (for every admissible curve, hence for the infimum): there is `C`
with `V(t, x) ≥ m − Ct` whenever `m ≤ |x|/2` and `m ≤ g(x')` for all `|x'| ≥ |x|/2`. -/
theorem sub_mul_le_variationalSolution {CΘ J : ℝ} {Θ : ℝ → ℝ}
    (hΘ : ∀ r, 0 ≤ r → 0 ≤ Θ r) (hΘs : Tendsto (fun r ↦ Θ r / r) atTop atTop)
    (hLb : ∀ i ∈ Ioo (-J) J, ∀ x v : 𝔼, Θ ‖v‖ - CΘ ≤ L i x v)
    (hIJ : ∀ s ∈ Ioo 0 T, I s ∈ Ioo (-J) J) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : 𝔼 → ℝ, (∀ x, 0 ≤ g x) → ∀ t ∈ Ico 0 T, ∀ (x : 𝔼) (m : ℝ),
      m ≤ ‖x‖ / 2 → (∀ x', ‖x‖ / 2 ≤ ‖x'‖ → m ≤ g x') →
      ((m - C * t : ℝ) : EReal) ≤ variationalSolution L I g t x := by
  obtain ⟨C, hC⟩ := mul_integral_norm_deriv_sub_le_action hΘ hΘs hLb hIJ 1
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun g hg t ht x m hm hmg ↦ le_iInf₂ fun γ hγ ↦ ?_⟩
  rw [EReal.coe_le_coe_iff]
  have h1 := hC t ht γ hγ.1 hγ.2.2
  have h2 := norm_sub_le_integral_norm_deriv ht.1 hγ.1
  rw [hγ.2.1] at h2
  have h3 : C * t ≤ max C 1 * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1
  have h4 : m ≤ ‖x - γ 0‖ + g (γ 0) := by
    by_cases hc : ‖x‖ / 2 ≤ ‖γ 0‖
    · linarith [hmg _ hc, norm_nonneg (x - γ 0)]
    · have h5 : ‖x‖ - ‖γ 0‖ ≤ ‖x - γ 0‖ := norm_sub_norm_le x (γ 0)
      linarith [hg (γ 0), not_le.mp hc]
  linarith

/-! ### Consequences under (L3), (G) and bounded variation of `I` -/

/-- `V` is finite on `[0, T) × ℝᵈ`: its real part represents it. -/
theorem coe_toReal_variationalSolution
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)) (hL3 : SatisfiesL3 L)
    (hg : ∀ x, 0 ≤ g x) (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) (x : 𝔼) :
    (((variationalSolution L I g t x).toReal : ℝ) : EReal) = variationalSolution L I g t x := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨CΘ, -, Θ, hΘ, -, hLb⟩ := hL3 J hJ
  exact EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) (variationalSolution_le_const hL hI ht x))
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (neg_mul_le_variationalSolution hΘ hLb hIJ hg ht x))

/-- Lemma 7 under (L3): the constant depends only on `L`, `I`, `T`. -/
theorem exists_sub_mul_le_variationalSolution (hL3 : SatisfiesL3 L)
    (hI : BoundedVariationOn I (Ioo 0 T)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : 𝔼 → ℝ, (∀ x, 0 ≤ g x) → ∀ t ∈ Ico 0 T, ∀ (x : 𝔼) (m : ℝ),
      m ≤ ‖x‖ / 2 → (∀ x', ‖x‖ / 2 ≤ ‖x'‖ → m ≤ g x') →
      ((m - C * t : ℝ) : EReal) ≤ variationalSolution L I g t x := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨CΘ, -, Θ, hΘ, hΘs, hLb⟩ := hL3 J hJ
  exact sub_mul_le_variationalSolution hΘ hΘs hLb hIJ

/-- Uniform coercivity of `V(t, ·)` (p. 10: "By Lemma 7 and (G), we deduce that
`x ↦ Vⱼ(t, x)` attains minimum in some bounded set, say `B(0, K)`, uniformly for `t ∈ (0, T)`"):
sublevel sets of `V(t, ·)` lie in a ball independent of `t ∈ [0, T)`. -/
theorem exists_norm_le_of_variationalSolution_le (hL3 : SatisfiesL3 L) (hg : SatisfiesG g)
    (hI : BoundedVariationOn I (Ioo 0 T)) (M : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Ico 0 T, ∀ x : 𝔼, variationalSolution L I g t x ≤ (M : EReal) → ‖x‖ ≤ K := by
  obtain ⟨C, hC, hlow⟩ := exists_sub_mul_le_variationalSolution hL3 hI
  set m : ℝ := M + C * T + 1 with hm
  obtain ⟨s, hs, hsg⟩ := Filter.mem_cocompact.mp (hg.2.2.2.eventually_ge_atTop m)
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : 𝔼)
  refine ⟨max (2 * (R + 1)) (2 * m), fun t ht x hV ↦ ?_⟩
  by_contra hx
  rw [not_le, max_lt_iff] at hx
  have hmg : ∀ x' : 𝔼, ‖x‖ / 2 ≤ ‖x'‖ → m ≤ g x' := fun x' hx' ↦ by
    have hns : x' ∉ s := fun hxs ↦ by
      have h1 : ‖x'‖ ≤ R := by simpa using hR hxs
      linarith [hx.1]
    simpa using hsg hns
  have h1 := (hlow g hg.2.1 t ht x m (by linarith [hx.2]) hmg).trans hV
  rw [EReal.coe_le_coe_iff] at h1
  have h2 : C * t ≤ C * T := mul_le_mul_of_nonneg_left ht.2.le hC.le
  linarith

end CalvezLam.Internal
