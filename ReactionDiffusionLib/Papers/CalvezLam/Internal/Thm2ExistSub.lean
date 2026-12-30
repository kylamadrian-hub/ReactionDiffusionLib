/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2ExistCommon
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueLipschitz
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.LagrangianVariation
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSubsolution
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DistributionalIntegrated
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Theorem 2, existence: the variational solution is a subsolution

Calvez–Lam (arXiv:1809.05317v1), Theorem 2 (existence part): the variational solution
`V(t, x) = inf_γ {∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds + g(γ(0))}` (1.4) is a viscosity subsolution in the
sense of Lions–Perthame (9) (`isTimeMeasurableHJSubsolution_variationalSolution`).

Route: for a test function `φ` with maximum points `K(t)` of `V(t, ·) − φ` in a fixed ball,
* `m(t) = max (V(t, ·) − φ)` is Lipschitz on compact subintervals (uniform time-Lipschitz bound
  of `V` on balls);
* `S(t) = inf_{y ∈ K(t)} H(I(t), y, ∇φ(y))` is bounded and lower semicontinuous at every point of
  continuity of `I`, hence measurable;
* `deriv_le_neg_hamiltonian`: at a point `t₀` of differentiability of `m` and continuity of `I`,
  and `y₀ ∈ K(t₀)`, the dynamic programming principle along the segment
  `s ↦ y₀ + (s − t₀) q`, `q = ∇ₚH(I(t₀), y₀, ∇φ(y₀))`, gives `m′(t₀) ≤ −H(I(t₀), y₀, ∇φ(y₀))`
  (equality case of Fenchel–Young);
* integration by parts against the test function.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric InnerProductSpace ReactionDiffusionLib.Viscosity
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- **The subsolution inequality at a point.** If `m(r) ≥ V(r, ·) − φ` for `r < t₀` close to
`t₀`, with equality at `(t₀, y₀)`, `m` has derivative `m'` at `t₀` and `I` is continuous at `t₀`,
then `m' ≤ −H(I(t₀), y₀, ∇φ(y₀))`. -/
theorem deriv_le_neg_hamiltonian {H : ℝ → 𝔼 → 𝔼 → ℝ} {g : 𝔼 → ℝ} {T : ℝ} {I : ℝ → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (hg0 : ∀ x, 0 ≤ g x)
    (hI : BoundedVariationOn I (Ioo 0 T)) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) {m : ℝ → ℝ}
    {a t₀ m' : ℝ} (ha : 0 ≤ a) (hat : a < t₀) (htT : t₀ < T) (hIc : ContinuousAt I t₀)
    (hm : HasDerivAt m m' t₀) {y₀ : 𝔼}
    (hy₀ : (variationalSolution (lagrangian H) I g t₀ y₀).toReal - φ y₀ = m t₀)
    (hle : ∀ r ∈ Ioo a t₀, ∀ y,
      (variationalSolution (lagrangian H) I g r y).toReal - φ y ≤ m r) :
    m' ≤ -H (I t₀) y₀ (gradient φ y₀) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ → 𝔼 → ℝ,
      v = fun t x ↦ (variationalSolution (lagrangian H) I g t x).toReal := ⟨_, rfl⟩
  have hy₀' : v t₀ y₀ - φ y₀ = m t₀ := by rw [hv]; exact hy₀
  have hle' : ∀ r ∈ Ioo a t₀, ∀ y, v r y - φ y ≤ m r := by rw [hv]; exact hle
  have hLc := continuous_lagrangian hH hH1
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : 𝔼, p₀ = gradient φ y₀ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : 𝔼, q = gradient (H (I t₀) y₀) p₀ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → 𝔼, γ = fun s ↦ y₀ + (s - t₀) • q := ⟨_, rfl⟩
  have hγd : ∀ s, HasDerivAt γ q s := by
    intro s
    rw [hγ]
    simpa using (((hasDerivAt_id s).sub_const t₀).smul_const q).const_add y₀
  have hγc : Continuous γ := by rw [hγ]; fun_prop
  have hγt₀ : γ t₀ = y₀ := by simp [hγ]
  have hγ1 : ContDiff ℝ 1 γ := by rw [hγ]; fun_prop
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨ha.trans_lt hat, htT⟩
  have hG : Continuous fun z : ℝ × 𝔼 ↦ lagrangian H z.1 z.2 q :=
    hLc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hderiv : ∀ s, deriv γ s = q := fun s ↦ (hγd s).deriv
  -- dynamic programming along the segment
  have hdpp : ∀ r ∈ Ioo a t₀,
      v t₀ y₀ ≤ v r (γ r) + ∫ s in r..t₀, lagrangian H (I s) (γ s) q := by
    intro r hr
    have hr0 : 0 ≤ r := ha.trans hr.1.le
    have hint := intervalIntegrable_comp_of_continuous (G := fun i x ↦ lagrangian H i x q) hG
      hI hγc hr0 hr.2.le htT
    have hb : variationalSolution (lagrangian H) I g r (γ r) = ((v r (γ r) : ℝ) : EReal) := by
      rw [hv]
      exact (coe_toReal_variationalSolution hLc hL3 hg0 hI ⟨hr0, hr.2.trans htT⟩ _).symm
    have h1 := variationalSolution_le_add_integral (L := lagrangian H) (I := I) (g := g) hr0
      hr.2.le hγ1.contDiffOn.absolutelyContinuousOnInterval
      (by simpa only [hderiv] using hint) hb
    rw [hγt₀, ← coe_toReal_variationalSolution hLc hL3 hg0 hI ⟨ht₀.1.le, htT⟩ y₀,
      EReal.coe_le_coe_iff] at h1
    have e : (variationalSolution (lagrangian H) I g t₀ y₀).toReal = v t₀ y₀ := by rw [hv]
    rw [e] at h1
    simpa only [hderiv] using h1
  -- the auxiliary function `m − ∫_{t₀}^· L + φ ∘ γ` has a local minimum from the left at `t₀`
  set Q : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, lagrangian H (I s) (γ s) q with hQ
  have hQd : HasDerivAt Q (lagrangian H (I t₀) (γ t₀) q) t₀ :=
    hasDerivAt_integral_comp (G := fun i x ↦ lagrangian H i x q) hG hI hγc ht₀ hIc
  have hφd : HasDerivAt (fun r ↦ φ (γ r)) (fderiv ℝ φ y₀ q) t₀ := by
    have h := (hφ.differentiable one_ne_zero (γ t₀)).hasFDerivAt.comp_hasDerivAt t₀ (hγd t₀)
    rwa [hγt₀] at h
  have hP := (hm.sub hQd).add hφd
  have hsign := nonpos_of_hasDerivAt_of_eventually_le hP (by
    filter_upwards [Ioo_mem_nhdsLT hat] with r hr
    have h1 := hdpp r hr
    have h2 := hle' r hr (γ r)
    have h3 : Q r = -∫ s in r..t₀, lagrangian H (I s) (γ s) q :=
      intervalIntegral.integral_symm _ _
    have h4 : Q t₀ = 0 := intervalIntegral.integral_same
    change m t₀ - Q t₀ + φ (γ t₀) ≤ m r - Q r + φ (γ r)
    rw [h3, h4, hγt₀]
    linarith)
  -- equality case of Fenchel–Young
  have hFY := (inner_eq_add_lagrangian_iff hH hH1 (I t₀) y₀ p₀ q).mpr hq.symm
  have hinner : ⟪p₀, q⟫_ℝ = fderiv ℝ φ y₀ q := by
    rw [hp₀, gradient]
    exact toDual_symm_apply
  rw [hγt₀] at hsign
  rw [← hp₀]
  linarith

/-- **Calvez–Lam, Theorem 2, existence, subsolution part.** The variational solution (1.4) is a
viscosity subsolution of `∂ₜu + H(I(t), x, dₓu) = 0` on `(0, T) × ℝᵈ` in the sense of
Lions–Perthame (9). -/
theorem isTimeMeasurableHJSubsolution_variationalSolution {H : ℝ → 𝔼 → 𝔼 → ℝ} {g : 𝔼 → ℝ}
    {T : ℝ} {I : ℝ → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x) (hI : BoundedVariationOn I (Set.Ioo 0 T)) :
    IsTimeMeasurableHJSubsolution (fun t x p ↦ H (I t) x p) T
      (fun t x ↦ (variationalSolution (lagrangian H) I g t x).toReal) := by
  set v : ℝ → 𝔼 → ℝ := fun t x ↦ (variationalSolution (lagrangian H) I g t x).toReal with hv_def
  have hLc := continuous_lagrangian hH hH1
  have hv : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ v z.1 z.2) :=
    locallyLipschitzOn_toReal_variationalSolution hLc
      (fun i w ↦ differentiable_lagrangian_x hH hH1 i w) hL3 hL4 hgL hg0 hI
  intro a b ha hab hbT φ R m S hφ hmax hR hS
  have hsubT : Ioo a b ⊆ Ioo 0 T := fun t ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans_le hbT⟩
  have hK : ∀ t ∈ Ioo a b, ∀ y, v t y - φ y = m t → y ∈ closedBall (0 : 𝔼) R :=
    fun t ht y hy ↦ by
      by_contra hy'
      rw [mem_closedBall, dist_zero_right, not_le] at hy'
      exact (hR t ht y hy'.le).ne hy
  have hle : ∀ t ∈ Ioo a b, ∀ y, v t y - φ y ≤ m t := fun t ht y ↦ (hmax t ht).2 ⟨y, rfl⟩
  have hatt : ∀ t ∈ Ioo a b, ∃ y ∈ closedBall (0 : 𝔼) R, v t y - φ y = m t := fun t ht ↦ by
    obtain ⟨y, hy⟩ := (hmax t ht).1
    exact ⟨y, hK t ht y hy, hy⟩
  -- `m` is Lipschitz on compact subintervals
  have hmLip : ∀ c₁ c₂, a < c₁ → c₂ < b → ∃ Λ : ℝ≥0, LipschitzOnWith Λ m (Icc c₁ c₂) :=
    fun c₁ c₂ h1 h2 ↦ by
      obtain ⟨Λ, hΛ⟩ := exists_abs_sub_le_of_locallyLipschitzOn hv (ha.trans h1.le)
        (h2.trans_le hbT) R
      have hsub : Icc c₁ c₂ ⊆ Ioo a b := fun t ht ↦ ⟨h1.trans_le ht.1, ht.2.trans_lt h2⟩
      exact ⟨Λ, lipschitzOnWith_of_isGreatest (fun t ht ↦ hle t (hsub ht))
        (fun t ht ↦ hatt t (hsub ht)) fun t ht s hs y hy ↦ by
          rw [sub_sub_sub_cancel_right]
          exact hΛ t ht s hs y hy⟩
  have hmc : ContinuousOn m (Ioo a b) := fun t ht ↦ by
    obtain ⟨Λ, hΛ⟩ := hmLip ((a + t) / 2) ((t + b) / 2) (by linarith [ht.1]) (by linarith [ht.2])
    exact (hΛ.continuousOn.continuousAt (Icc_mem_nhds (by linarith [ht.1])
      (by linarith [ht.2]))).continuousWithinAt
  -- `S` is bounded and measurable
  have hgc : Continuous (gradient φ) :=
    (toDual ℝ 𝔼).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hHc : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2) := hH.continuous
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hcomp : IsCompact (Icc (-J) J ×ˢ closedBall (0 : 𝔼) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hhc : Continuous (fun z : ℝ × 𝔼 ↦ H z.1 z.2 (gradient φ z.2)) :=
    hHc.comp (continuous_fst.prodMk (continuous_snd.prodMk (hgc.comp continuous_snd)))
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hhc.continuousOn
  have hSB : ∀ t ∈ Ioo a b, |S t| ≤ B := fun t ht ↦ by
    obtain ⟨y, -, hy⟩ := hatt t ht
    refine abs_le_of_isGLB ⟨y, hy⟩ (fun y' hy' ↦ ?_) (hS t ht)
    have h1 := hIJ t (hsubT ht)
    have h2 := hB (I t, y') ⟨⟨h1.1.le, h1.2.le⟩, hK t ht y' hy'⟩
    rwa [Real.norm_eq_abs] at h2
  set D : Set ℝ := {s ∈ Ioo 0 T | ¬ContinuousAt I s} with hD
  have hDc : D.Countable := countable_not_continuousAt_of_boundedVariationOn hI
  have hIcont : ∀ t ∈ Ioo a b, t ∉ D → ContinuousAt I t := fun t ht htD ↦ by
    by_contra hnc
    exact htD ⟨hsubT ht, hnc⟩
  have hSm : AEStronglyMeasurable S (volume.restrict (Ioo a b)) := by
    refine aestronglyMeasurable_of_eventually_lt hDc fun t ht htD ↦ ?_
    have hIc := hIcont t ht htD
    refine eventually_lt_of_isGLB (isCompact_closedBall (0 : 𝔼) R)
      (F := fun t y ↦ v t y - φ y) (h := fun t y ↦ H (I t) y (gradient φ y))
      (fun y _ ↦ ?_) (fun y _ ↦ ?_) (hmc.continuousAt (isOpen_Ioo.mem_nhds ht)) (hle t ht)
      (hS t ht) ?_
    · exact (continuousAt_of_locallyLipschitzOn hv (hsubT ht) y).sub
        (hφ.continuous.continuousAt.comp continuousAt_snd)
    · exact ContinuousAt.comp (g := fun z : ℝ × 𝔼 ↦ H z.1 z.2 (gradient φ z.2))
        (f := fun z : ℝ × 𝔼 ↦ (I z.1, z.2)) hhc.continuousAt
        ((hIc.comp continuousAt_fst).prodMk continuousAt_snd)
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact ⟨hK r hr, hS r hr⟩
  have hSi : IntegrableOn S (Ioo a b) := integrableOn_Ioo_of_abs_le hSm hSB
  refine ⟨hmc.locallyIntegrableOn measurableSet_Ioo, hSi.locallyIntegrableOn,
    fun ψ hψ hcs hsupp hψ0 ↦ ?_⟩
  -- the distributional inequality
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨α, β, hα, hαβ, hβ, hKψ, -, -⟩ :=
    exists_Ioo_of_isCompact_subset_Ioo hcs hsupp hmid hmid
  obtain ⟨Λ, hΛ⟩ := hmLip α β hα hβ
  have hIccab : Icc α β ⊆ Ioo a b := fun t ht ↦ ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩
  refine integral_mul_le_integral_mul_deriv hαβ.le hΛ (hSi.mono_set hIccab)
    (hψ.of_le (by exact_mod_cast le_top)) hKψ hψ0 ?_
  have hdiff := hΛ.ae_differentiableWithinAt_of_mem (μ := volume)
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [hdiff, hDc.ae_notMem volume] with t ht htD htm
  have htab : t ∈ Ioo a b := hIccab (Ioo_subset_Icc_self htm)
  have hmd : HasDerivAt m (deriv m t) t :=
    ((ht (Ioo_subset_Icc_self htm)).differentiableAt (Icc_mem_nhds htm.1 htm.2)).hasDerivAt
  obtain ⟨y₀, -, hy₀⟩ := hatt t htab
  have h1 := deriv_le_neg_hamiltonian hH hH1 hL3 hg0 hI hφ ha htab.1 (htab.2.trans_le hbT)
    (hIcont t htab htD) hmd hy₀ fun r hr y ↦ hle r ⟨hr.1, hr.2.trans htab.2⟩ y
  have h2 : S t ≤ H (I t) y₀ (gradient φ y₀) := (hS t htab).1 ⟨y₀, hy₀, rfl⟩
  linarith

end CalvezLam.Internal
