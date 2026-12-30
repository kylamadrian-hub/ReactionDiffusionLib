/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.Thm2ExistCommon
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueLipschitz
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.MinimizerExistence
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.LagrangianVariation
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSupersolution
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DistributionalIntegrated
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Theorem 2, existence: the variational solution is a supersolution

Calvez–Lam (arXiv:1809.05317v1), Theorem 2 (existence part): the variational solution (1.4)
is a viscosity supersolution in the sense of Definition 13
(`isTimeMeasurableHJSupersolution_variationalSolution`).

Route: for a test function `φ` with minimum points `𝔐(t)` of `V(t, ·) − φ` in a fixed ball,
* `m(t) = min (V(t, ·) − φ)` is Lipschitz on compact subintervals;
* `S(t) = sup_{y ∈ 𝔐(t)} H(I(t), y, ∇φ(y))` is bounded and upper semicontinuous at every point
  of continuity of `I`, hence measurable;
* `neg_hamiltonian_le_deriv`: at a point `t₀` of differentiability of `m` and continuity of `I`,
  and `y₀ ∈ 𝔐(t₀)`, a Lipschitz minimising curve `γ` for `V(t₀, y₀)`, the dynamic programming
  principle along `γ` and the Fenchel–Young inequality with the fixed momentum `∇φ(y₀)` give
  `m′(t₀) ≥ −H(I(t₀), y₀, ∇φ(y₀))`;
* integration by parts against the test function.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric InnerProductSpace Asymptotics
open ReactionDiffusionLib.Viscosity
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- **The supersolution inequality at a point.** If `m(r) ≤ V(r, ·) − φ` for `r < t₀` close to
`t₀`, with equality at `(t₀, y₀)`, `m` has derivative `m'` at `t₀` and `I` is continuous at `t₀`,
then `−H(I(t₀), y₀, ∇φ(y₀)) ≤ m'`. -/
theorem neg_hamiltonian_le_deriv {H : ℝ → 𝔼 → 𝔼 → ℝ} {g : 𝔼 → ℝ} {T : ℝ} {I : ℝ → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x)
    (hI : BoundedVariationOn I (Ioo 0 T)) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) {m : ℝ → ℝ}
    {a t₀ m' : ℝ} (ha : 0 ≤ a) (hat : a < t₀) (htT : t₀ < T) (hIc : ContinuousAt I t₀)
    (hm : HasDerivAt m m' t₀) {y₀ : 𝔼}
    (hy₀ : (variationalSolution (lagrangian H) I g t₀ y₀).toReal - φ y₀ = m t₀)
    (hle : ∀ r ∈ Ioo a t₀, ∀ y,
      m r ≤ (variationalSolution (lagrangian H) I g r y).toReal - φ y) :
    -H (I t₀) y₀ (gradient φ y₀) ≤ m' := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ → 𝔼 → ℝ,
      v = fun t x ↦ (variationalSolution (lagrangian H) I g t x).toReal := ⟨_, rfl⟩
  have hy₀' : v t₀ y₀ - φ y₀ = m t₀ := by rw [hv]; exact hy₀
  have hle' : ∀ r ∈ Ioo a t₀, ∀ y, m r ≤ v r y - φ y := by rw [hv]; exact hle
  have hLc := continuous_lagrangian hH hH1
  have hpc := continuous_momentum hH hH1
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨ha.trans_lt hat, htT⟩
  obtain ⟨R₀, hR₀⟩ := exists_lipschitz_minimizer hLc hpc
    (fun i y w w' ↦ lagrangian_add_inner_momentum_le hH hH1 i y w w')
    (fun i w ↦ differentiable_lagrangian_x hH hH1 i w) hL3 hL4 hgL hg0 hI ‖y₀‖
  obtain ⟨γ, hγ, hγx, hval, -⟩ := hR₀ t₀ ⟨ht₀.1.le, htT⟩ y₀ le_rfl
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : 𝔼, p₀ = gradient φ y₀ := ⟨_, rfl⟩
  have hlin : ∀ w, fderiv ℝ φ y₀ w = ⟪p₀, w⟫_ℝ := fun w ↦ by
    rw [hp₀, gradient, toDual_symm_apply]
  -- integrability of the action along `γ`
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₀)).exists_bound_of_continuousOn
    hγ.continuous.continuousOn
  have hint0 : IntervalIntegrable (fun s ↦ lagrangian H (I s) (γ s) (deriv γ s)) volume 0 t₀ :=
    intervalIntegrable_comp_of_bounded hLc hI ⟨ht₀.1.le, htT⟩ hγ.continuous.aestronglyMeasurable
      (measurable_deriv γ).aestronglyMeasurable (K := K) (R := R₀)
      (fun s hs ↦ hK s ⟨hs.1.le, hs.2⟩) (fun _ _ ↦ norm_deriv_le_of_lipschitz hγ)
  have hγac : AbsolutelyContinuousOnInterval γ 0 t₀ :=
    hγ.lipschitzOnWith.absolutelyContinuousOnInterval
  have hG : Continuous fun z : ℝ × 𝔼 ↦ H z.1 z.2 p₀ :=
    hH.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hv0 : v t₀ y₀ = (∫ s in (0 : ℝ)..t₀, lagrangian H (I s) (γ s) (deriv γ s)) + g (γ 0) := by
    rw [hv]
    change (variationalSolution (lagrangian H) I g t₀ y₀).toReal = _
    rw [hval, EReal.toReal_coe]
  -- dynamic programming along the minimiser and Fenchel–Young with the momentum `p₀`
  have hkey : ∀ r ∈ Ioo a t₀,
      ⟪p₀, y₀ - γ r⟫_ℝ - ∫ s in r..t₀, H (I s) (γ s) p₀ ≤ v t₀ y₀ - v r (γ r) := by
    intro r hr
    have hr0 : 0 ≤ r := ha.trans hr.1.le
    have hb : variationalSolution (lagrangian H) I g r (γ r) = ((v r (γ r) : ℝ) : EReal) := by
      rw [hv]
      exact (coe_toReal_variationalSolution hLc hL3 hg0 hI ⟨hr0, hr.2.trans htT⟩ _).symm
    have h1 := add_le_action_of_eq (L := lagrangian H) (I := I) (g := g) hr0 hr.2.le hγac hint0 hb
    have hmem : uIcc r t₀ ⊆ uIcc 0 t₀ :=
      uIcc_subset_uIcc (by rw [uIcc_of_le ht₀.1.le]; exact ⟨hr0, hr.2.le⟩) right_mem_uIcc
    have hintr := hint0.mono_set hmem
    have hacr : AbsolutelyContinuousOnInterval γ r t₀ :=
      hγ.lipschitzOnWith.absolutelyContinuousOnInterval
    have hdi := hacr.intervalIntegrable_deriv_of_finiteDimensional
    have hHi := intervalIntegrable_comp_of_continuous (G := fun i x ↦ H i x p₀) hG hI
      hγ.continuous hr0 hr.2.le htT
    have hii : IntervalIntegrable (fun s ↦ ⟪p₀, deriv γ s⟫_ℝ) volume r t₀ :=
      ⟨(innerSL ℝ p₀).integrable_comp hdi.1, (innerSL ℝ p₀).integrable_comp hdi.2⟩
    have hinner_int : ∫ s in r..t₀, ⟪p₀, deriv γ s⟫_ℝ = ⟪p₀, y₀ - γ r⟫_ℝ := by
      rw [← hγx, ← hacr.integral_deriv_eq_sub_of_finiteDimensional]
      simpa using (innerSL ℝ p₀).intervalIntegral_comp_comm hdi
    have hFY : ∫ s in r..t₀, (⟪p₀, deriv γ s⟫_ℝ - H (I s) (γ s) p₀) ≤
        ∫ s in r..t₀, lagrangian H (I s) (γ s) (deriv γ s) :=
      intervalIntegral.integral_mono_on hr.2.le (hii.sub hHi) hintr fun s _ ↦ by
        have := inner_le_add_lagrangian hH hH1 (I s) (γ s) p₀ (deriv γ s)
        linarith
    rw [intervalIntegral.integral_sub hii hHi, hinner_int] at hFY
    linarith
  -- the auxiliary function `m + ∫_{t₀}^· H + (φ ∘ γ − affine part)` has a local maximum from the
  -- left at `t₀`
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun r ↦ ∫ s in t₀..r, H (I s) (γ s) p₀ := ⟨_, rfl⟩
  have hQd : HasDerivAt Q (H (I t₀) (γ t₀) p₀) t₀ := by
    rw [hQ]
    exact hasDerivAt_integral_comp (G := fun i x ↦ H i x p₀) hG hI hγ.continuous ht₀ hIc
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ,
      E = fun r ↦ φ (γ r) - φ y₀ - fderiv ℝ φ y₀ (γ r - y₀) := ⟨_, rfl⟩
  have hEt₀ : E t₀ = 0 := by simp [hE, hγx]
  have hEd : HasDerivAt E 0 t₀ := by
    refine hasDerivAt_iff_isLittleO.mpr ?_
    have hφo := (hφ.differentiable one_ne_zero y₀).hasFDerivAt.isLittleO
    have hγt : Tendsto γ (𝓝 t₀) (𝓝 y₀) := hγx ▸ hγ.continuous.tendsto t₀
    have h1 := hφo.comp_tendsto hγt
    have h2 : (fun r ↦ γ r - y₀) =O[𝓝 t₀] (fun r ↦ r - t₀) :=
      IsBigO.of_bound R₀ (Eventually.of_forall fun r ↦ by
        rw [← hγx, ← dist_eq_norm, ← dist_eq_norm]
        exact hγ.dist_le_mul r t₀)
    refine (h1.trans_isBigO h2).congr_left fun r ↦ ?_
    simp [hE, hγx]
  have hP := (hm.add hQd).add hEd
  have hsign := nonneg_of_hasDerivAt_of_eventually_le hP (by
    filter_upwards [Ioo_mem_nhdsLT hat] with r hr
    have h1 := hkey r hr
    have h2 := hle' r hr (γ r)
    have h3 : Q r = -∫ s in r..t₀, H (I s) (γ s) p₀ := by
      rw [hQ]
      exact intervalIntegral.integral_symm _ _
    have h4 : Q t₀ = 0 := by
      rw [hQ]
      exact intervalIntegral.integral_same
    have h5 : E r = φ (γ r) - φ y₀ + ⟪p₀, y₀ - γ r⟫_ℝ := by
      rw [hE]
      dsimp only
      rw [hlin, ← neg_sub y₀ (γ r), inner_neg_right, sub_neg_eq_add]
    change m r + Q r + E r ≤ m t₀ + Q t₀ + E t₀
    rw [h3, h4, h5, hEt₀]
    linarith)
  rw [hγx] at hsign
  rw [← hp₀]
  linarith

/-- **Calvez–Lam, Theorem 2, existence, supersolution part.** The variational solution (1.4) is
a viscosity supersolution of `∂ₜu + H(I(t), x, dₓu) = 0` on `(0, T) × ℝᵈ` in the sense of
Definition 13. -/
theorem isTimeMeasurableHJSupersolution_variationalSolution {H : ℝ → 𝔼 → 𝔼 → ℝ} {g : 𝔼 → ℝ}
    {T : ℝ} {I : ℝ → ℝ}
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x) (hI : BoundedVariationOn I (Set.Ioo 0 T)) :
    IsTimeMeasurableHJSupersolution (fun t x p ↦ H (I t) x p) T
      (fun t x ↦ (variationalSolution (lagrangian H) I g t x).toReal) := by
  set v : ℝ → 𝔼 → ℝ := fun t x ↦ (variationalSolution (lagrangian H) I g t x).toReal with hv_def
  have hLc := continuous_lagrangian hH hH1
  have hv : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ v z.1 z.2) :=
    locallyLipschitzOn_toReal_variationalSolution hLc
      (fun i w ↦ differentiable_lagrangian_x hH hH1 i w) hL3 hL4 hgL hg0 hI
  intro a b ha hab hbT φ R m S hφ hmin hR hS
  have hsubT : Ioo a b ⊆ Ioo 0 T := fun t ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans_le hbT⟩
  have hK : ∀ t ∈ Ioo a b, ∀ y, v t y - φ y = m t → y ∈ closedBall (0 : 𝔼) R :=
    fun t ht y hy ↦ mem_closedBall_zero_iff.mpr (hR t ht y hy)
  have hle : ∀ t ∈ Ioo a b, ∀ y, m t ≤ v t y - φ y := fun t ht y ↦ (hmin t ht).2 ⟨y, rfl⟩
  have hatt : ∀ t ∈ Ioo a b, ∃ y ∈ closedBall (0 : 𝔼) R, v t y - φ y = m t := fun t ht ↦ by
    obtain ⟨y, hy⟩ := (hmin t ht).1
    exact ⟨y, hK t ht y hy, hy⟩
  -- `m` is Lipschitz on compact subintervals
  have hmLip : ∀ c₁ c₂, a < c₁ → c₂ < b → ∃ Λ : ℝ≥0, LipschitzOnWith Λ m (Icc c₁ c₂) :=
    fun c₁ c₂ h1 h2 ↦ by
      obtain ⟨Λ, hΛ⟩ := exists_abs_sub_le_of_locallyLipschitzOn hv (ha.trans h1.le)
        (h2.trans_le hbT) R
      have hsub : Icc c₁ c₂ ⊆ Ioo a b := fun t ht ↦ ⟨h1.trans_le ht.1, ht.2.trans_lt h2⟩
      exact ⟨Λ, lipschitzOnWith_of_isLeast (fun t ht ↦ hle t (hsub ht))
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
    refine abs_le_of_isLUB ⟨y, hy⟩ (fun y' hy' ↦ ?_) (hS t ht)
    have h1 := hIJ t (hsubT ht)
    have h2 := hB (I t, y') ⟨⟨h1.1.le, h1.2.le⟩, hK t ht y' hy'⟩
    rwa [Real.norm_eq_abs] at h2
  set D : Set ℝ := {s ∈ Ioo 0 T | ¬ContinuousAt I s} with hD
  have hDc : D.Countable := countable_not_continuousAt_of_boundedVariationOn hI
  have hIcont : ∀ t ∈ Ioo a b, t ∉ D → ContinuousAt I t := fun t ht htD ↦ by
    by_contra hnc
    exact htD ⟨hsubT ht, hnc⟩
  have hSm : AEStronglyMeasurable S (volume.restrict (Ioo a b)) := by
    refine aestronglyMeasurable_of_eventually_gt hDc fun t ht htD ↦ ?_
    have hIc := hIcont t ht htD
    refine eventually_gt_of_isLUB (isCompact_closedBall (0 : 𝔼) R)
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
  refine integral_mul_deriv_le_integral_mul hαβ.le hΛ (hSi.mono_set hIccab)
    (hψ.of_le (by exact_mod_cast le_top)) hKψ hψ0 ?_
  have hdiff := hΛ.ae_differentiableWithinAt_of_mem (μ := volume)
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [hdiff, hDc.ae_notMem volume] with t ht htD htm
  have htab : t ∈ Ioo a b := hIccab (Ioo_subset_Icc_self htm)
  have hmd : HasDerivAt m (deriv m t) t :=
    ((ht (Ioo_subset_Icc_self htm)).differentiableAt (Icc_mem_nhds htm.1 htm.2)).hasDerivAt
  obtain ⟨y₀, -, hy₀⟩ := hatt t htab
  have h1 := neg_hamiltonian_le_deriv hH hH1 hL3 hL4 hgL hg0 hI hφ ha htab.1
    (htab.2.trans_le hbT) (hIcont t htab htD) hmd hy₀ fun r hr y ↦ hle r ⟨hr.1, hr.2.trans htab.2⟩ y
  have h2 : H (I t) y₀ (gradient φ y₀) ≤ S t := (hS t htab).1 ⟨y₀, hy₀, rfl⟩
  linarith

end CalvezLam.Internal
