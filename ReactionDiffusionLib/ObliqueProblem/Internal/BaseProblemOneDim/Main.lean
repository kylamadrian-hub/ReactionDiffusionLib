/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Statement
public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Components
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Line
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Encoding
import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblem.Uniqueness
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.DefiningFunction

/-!
# The base Neumann problem in dimension one

Let `Ω ⊆ ℝ¹ = EuclideanSpace ℝ (Fin 1)` be a `C^{2,α}` domain. Through the isometry
`lineIso : ℝ ≃ ℝ¹`, `O = lineIso⁻¹ Ω` is a bounded open subset of `ℝ` satisfying
`SideCondition O δ N` with `N s = ν(s)₀`, `ν = inwardUnitNormal Ω`
(`sideCondition_of_isC2AlphaDomain`; this uses the uniform defining functions of `Ω`: on
`(s - δ, s + δ)` a defining function is strictly monotone). The explicit solution of
`exists_solution_line`, composed with `lineIso⁻¹`, solves `Δu - μu = f` in `Ω`,
`Du · (-ν) = φ` on `∂Ω` with the `C^{2,α}` bounds, and with the uniqueness of
`BaseProblem.exists_eqOn_neumann` this gives `BaseProblemOn Ω α`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.sideCondition_of_isC2AlphaDomain`.
* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.exists_neumann_solution_one`.
* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.baseProblemOn_one`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim

open Set Filter Topology Metric TauCeti.PDE
open scoped NNReal ContDiff

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- The isometry `ℝ ≃ ℝ¹`, `t ↦ t e₀`. -/
@[expose] def lineIso : ℝ ≃ₗᵢ[ℝ] E₁ where
  toFun t := EuclideanSpace.single 0 t
  invFun x := x 0
  map_add' s t := by ext i; fin_cases i; simp
  map_smul' c t := by ext i; fin_cases i; simp
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp
  norm_map' t := by simp

theorem lineIso_symm_apply (x : E₁) : lineIso.symm x = x 0 := rfl

theorem abs_lineIso_symm (x : E₁) : |x 0| = ‖x‖ := by
  rw [← lineIso_symm_apply, ← Real.norm_eq_abs, LinearIsometryEquiv.norm_map]

theorem lineIso_apply_lineIso_symm (x : E₁) : lineIso (x 0) = x :=
  lineIso.apply_symm_apply x

/-- The projection `ℝ¹ → ℝ` as a continuous linear map. -/
@[expose] def proj₁ : E₁ →L[ℝ] ℝ := lineIso.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem proj₁_apply (x : E₁) : proj₁ x = x 0 := rfl

theorem norm_proj₁_le : ‖proj₁‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [proj₁_apply, Real.norm_eq_abs, abs_lineIso_symm, one_mul]

/-- Iterated derivatives of `u ∘ proj₁`. -/
theorem iteratedFDeriv_comp_proj₁ (u : ℝ → ℝ) (x : E₁) (i : ℕ) :
    iteratedFDeriv ℝ i (fun y ↦ u (y 0)) x =
      (iteratedFDeriv ℝ i u (x 0)).compContinuousLinearMap fun _ ↦ proj₁ := by
  have h := ContinuousLinearEquiv.iteratedFDerivWithin_comp_right
    lineIso.symm.toContinuousLinearEquiv u uniqueDiffOn_univ (mem_univ _) (x := x) i
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  exact h

theorem norm_iteratedFDeriv_comp_proj₁ (u : ℝ → ℝ) (x : E₁) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y ↦ u (y 0)) x‖ = |iteratedDeriv i u (x 0)| := by
  have h := LinearIsometryEquiv.norm_iteratedFDeriv_comp_right lineIso.symm u x i
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h

theorem norm_iteratedFDeriv_sub_le (u : ℝ → ℝ) (x y : E₁) :
    ‖iteratedFDeriv ℝ 2 (fun z ↦ u (z 0)) x - iteratedFDeriv ℝ 2 (fun z ↦ u (z 0)) y‖ ≤
      |iteratedDeriv 2 u (x 0) - iteratedDeriv 2 u (y 0)| := by
  rw [iteratedFDeriv_comp_proj₁, iteratedFDeriv_comp_proj₁]
  set A := iteratedFDeriv ℝ 2 u (x 0)
  set B := iteratedFDeriv ℝ 2 u (y 0)
  have hsub : A.compContinuousLinearMap (fun _ ↦ proj₁) - B.compContinuousLinearMap
      (fun _ ↦ proj₁) = (A - B).compContinuousLinearMap fun _ ↦ proj₁ := by
    ext m; simp
  rw [hsub]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin 2, ‖proj₁‖ ≤ 1 := by
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) norm_proj₁_le
  have hAB : ‖A - B‖ = |iteratedDeriv 2 u (x 0) - iteratedDeriv 2 u (y 0)| := by
    simp only [A, B, iteratedFDeriv_eq_equiv_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rw [hAB]
  exact mul_le_of_le_one_right (abs_nonneg _) hp

/-! ### The geometry of a one-dimensional `C^{2,α}` domain -/

/-- **Side condition.** A one-dimensional `C^{2,α}` domain, viewed in `ℝ`, satisfies
`SideCondition O δ N` with `N s = ν(lineIso s)₀`. -/
theorem sideCondition_of_isC2AlphaDomain {hn : 0 < 1} {Ω : Set E₁} {α : ℝ≥0} (hα1 : α ≤ 1)
    (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ δ > 0, SideCondition (lineIso ⁻¹' Ω) δ fun s ↦ inwardUnitNormal Ω (lineIso s) 0 := by
  obtain ⟨r₀, M, hdef⟩ := exists_hasCkHolderDefiningBoundary_of_isC2AlphaDomain hΩ hα1
  obtain ⟨-, -, -, hr₀, hM, -, hloc⟩ := hasCkHolderDefiningBoundary_iff.1 hdef
  set δ : ℝ := min r₀ (1 / (2 * M)) with hδ
  have hδ0 : 0 < δ := lt_min hr₀ (by positivity)
  have hδr : δ ≤ r₀ := min_le_left _ _
  have hδM : M * δ ≤ 1 / 2 := by
    calc M * δ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = 1 / 2 := by field_simp
  refine ⟨δ, hδ0, fun s hs ↦ ?_⟩
  have hz : lineIso s ∈ frontier Ω := by
    rwa [← lineIso.coe_toHomeomorph, ← Homeomorph.preimage_frontier] at hs
  obtain ⟨ρ, hρ, hρz, hg1, hbd, -, hΩeq, -⟩ := hloc _ hz
  set ρ' : ℝ → ℝ := fun t ↦ ρ (lineIso t)
  have hρ' : ContDiff ℝ 2 ρ' := hρ.comp lineIso.contDiff
  have hρ'' : ContDiff ℝ 1 (deriv ρ') := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) ρ'
    from hρ')).2.2
  have hball : ∀ t, t ∈ Ioo (s - δ) (s + δ) → lineIso t ∈ ball (lineIso s) r₀ := fun t ht ↦ by
    rw [mem_ball, LinearIsometryEquiv.dist_map, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- second derivative bound and first derivative at `s`
  have hd2 : ∀ t ∈ Ioo (s - δ) (s + δ), ‖deriv (deriv ρ') t‖ ≤ M := fun t ht ↦ by
    have h1 := LinearIsometryEquiv.norm_iteratedFDeriv_comp_right lineIso ρ t 2
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one] at h1
    rw [show ρ' = ρ ∘ lineIso from rfl, h1]
    exact hbd 2 le_rfl _ (hball t ht)
  have hd1 : 1 ≤ |deriv ρ' s| := by
    have h1 := LinearIsometryEquiv.norm_iteratedFDeriv_comp_right lineIso ρ s 1
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1
    rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv, show ρ' = ρ ∘ lineIso from rfl, h1]
    calc (1 : ℝ) ≤ ‖gradient ρ (lineIso s)‖ := hg1
      _ = ‖fderiv ℝ ρ (lineIso s)‖ := LinearIsometryEquiv.norm_map _ _
  have hmv : ∀ t ∈ Ioo (s - δ) (s + δ), |deriv ρ' t - deriv ρ' s| ≤ 1 / 2 := fun t ht ↦ by
    have h := (convex_Ioo (s - δ) (s + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv ρ') (fun y _ ↦ ((hρ''.differentiable one_ne_zero) y).hasDerivAt.hasDerivWithinAt)
      hd2 (show s ∈ Ioo (s - δ) (s + δ) from ⟨by linarith, by linarith⟩) ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have : |t - s| ≤ δ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    nlinarith [hM.le]
  have hρs : ρ' s = 0 := hρz
  -- membership through the defining function
  have hmem : ∀ t ∈ Ioo (s - δ) (s + δ), lineIso t ∈ Ω ↔ 0 < ρ' t := fun t ht ↦ by
    constructor
    · intro htΩ
      have : lineIso t ∈ Ω ∩ ball (lineIso s) r₀ := ⟨htΩ, hball t ht⟩
      rw [hΩeq] at this
      exact this.2
    · intro hpos
      have : lineIso t ∈ {x ∈ ball (lineIso s) r₀ | 0 < ρ x} := ⟨hball t ht, hpos⟩
      rw [← hΩeq] at this
      exact this.1
  -- the inward ray
  obtain ⟨-, hν1, ⟨ε, hε, hray⟩, -⟩ := hasInwardUnitNormalAt_iff.1 (hdef.hasInwardUnitNormalAt hz)
  set ν := inwardUnitNormal Ω (lineIso s)
  have hνabs : |ν 0| = 1 := by rw [abs_lineIso_symm, hν1]
  have hrayℝ : ∀ r ∈ Ioo (0 : ℝ) ε, s + r * ν 0 ∈ lineIso ⁻¹' Ω := fun r hr ↦ by
    have h := hray r hr
    have : lineIso s + r • ν = lineIso (s + r * ν 0) := by
      rw [map_add, ← smul_eq_mul, map_smul, lineIso_apply_lineIso_symm]
    rw [this] at h
    exact h
  obtain ⟨r, hr0, hrε, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ r < δ := by
    have h1 := lt_min hε hδ0
    have h2 := min_le_left ε δ
    have h3 := min_le_right ε δ
    exact ⟨min ε δ / 2, by linarith, by linarith, by linarith⟩
  have hr : r ∈ Ioo (0 : ℝ) ε := ⟨hr0, hrε⟩
  rcases le_or_gt 0 (deriv ρ' s) with hpos | hneg
  · -- `ρ'` increasing near `s`: `O` lies to the right of `s`
    have hd : ∀ t ∈ Ioo (s - δ) (s + δ), 0 < deriv ρ' t := fun t ht ↦ by
      have := hmv t ht; rw [abs_le] at this; rw [abs_of_nonneg hpos] at hd1; linarith
    have hmono : StrictMonoOn ρ' (Ioo (s - δ) (s + δ)) :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _) hρ'.continuous.continuousOn
        fun t ht ↦ hd t (interior_subset ht)
    have hsI : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    have hright : Ioo s (s + δ) ⊆ lineIso ⁻¹' Ω := fun t ht ↦ by
      have htI : t ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [ht.1], ht.2⟩
      exact (hmem t htI).2 (hρs ▸ hmono hsI htI ht.1)
    have hleft : Disjoint (Ioo (s - δ) s) (lineIso ⁻¹' Ω) := by
      refine disjoint_left.2 fun t ht htΩ ↦ ?_
      have htI : t ∈ Ioo (s - δ) (s + δ) := ⟨ht.1, by linarith [ht.2]⟩
      have h1 := (hmem t htI).1 htΩ
      have h2 := hmono htI hsI ht.2
      linarith
    refine Or.inl ⟨?_, hright, hleft⟩
    rcases abs_eq (zero_le_one) |>.1 hνabs with h | h
    · exact h
    · exfalso
      have := hrayℝ r hr
      rw [h] at this
      exact disjoint_left.1 hleft
        (show s + r * -1 ∈ Ioo (s - δ) s from ⟨by linarith, by linarith⟩) this
  · -- `ρ'` decreasing near `s`: `O` lies to the left of `s`
    have hd : ∀ t ∈ Ioo (s - δ) (s + δ), deriv ρ' t < 0 := fun t ht ↦ by
      have := hmv t ht; rw [abs_le] at this; rw [abs_of_neg hneg] at hd1; linarith
    have hanti : StrictAntiOn ρ' (Ioo (s - δ) (s + δ)) :=
      strictAntiOn_of_deriv_neg (convex_Ioo _ _) hρ'.continuous.continuousOn
        fun t ht ↦ hd t (interior_subset ht)
    have hsI : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    have hleft : Ioo (s - δ) s ⊆ lineIso ⁻¹' Ω := fun t ht ↦ by
      have htI : t ∈ Ioo (s - δ) (s + δ) := ⟨ht.1, by linarith [ht.2]⟩
      exact (hmem t htI).2 (hρs ▸ hanti htI hsI ht.2)
    have hright : Disjoint (Ioo s (s + δ)) (lineIso ⁻¹' Ω) := by
      refine disjoint_left.2 fun t ht htΩ ↦ ?_
      have htI : t ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [ht.1], ht.2⟩
      have h1 := (hmem t htI).1 htΩ
      have h2 := hanti hsI htI ht.1
      linarith
    refine Or.inr ⟨?_, hleft, hright⟩
    rcases abs_eq (zero_le_one) |>.1 hνabs with h | h
    · exfalso
      have := hrayℝ r hr
      rw [h] at this
      exact disjoint_left.1 hright
        (show s + r * 1 ∈ Ioo s (s + δ) from ⟨by linarith, by linarith⟩) this
    · exact h

/-! ### The solution -/

/-- **Existence for the base Neumann problem, `n = 1`.** -/
theorem exists_neumann_solution_one {hn : 0 < 1} {Ω : Set E₁} {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hΩ : IsC2AlphaDomain hn Ω α) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f φ : E₁ → ℝ} {Mf Mφ : ℝ}, 0 ≤ Mf → 0 ≤ Mφ →
        (∀ x ∈ Ω, |f x| ≤ Mf) → HolderOnWith Mf.toNNReal α f Ω →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ ∧ ‖fderiv ℝ φ x‖ ≤ Mφ) →
        HolderOnWith Mφ.toNNReal α (fderiv ℝ φ) Ω →
        ∃ (u : E₁ → ℝ) (Du : E₁ → E₁ →L[ℝ] ℝ),
          ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
            ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
            (∀ x ∈ Ω, |u x| ≤ C * (Mf + Mφ) ∧ ‖fderiv ℝ u x‖ ≤ C * (Mf + Mφ) ∧
              ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (Mf + Mφ)) ∧
            HolderOnWith (C * (Mf + Mφ)).toNNReal α (iteratedFDeriv ℝ 2 u) Ω ∧
            (∀ x ∈ Ω, nonDivergenceOp (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ -μ) u x = f x) ∧
            (∀ z ∈ frontier Ω, Du z (-inwardUnitNormal Ω z) = φ z) := by
  set O : Set ℝ := lineIso ⁻¹' Ω
  have hhom : ∀ A : Set E₁, closure (lineIso ⁻¹' A) = lineIso ⁻¹' closure A ∧
      frontier (lineIso ⁻¹' A) = lineIso ⁻¹' frontier A := fun A ↦ by
    rw [← lineIso.coe_toHomeomorph, Homeomorph.preimage_closure, Homeomorph.preimage_frontier]
    exact ⟨rfl, rfl⟩
  have hO : IsOpen O := hΩ.isOpen.preimage lineIso.continuous
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E₁)).1 hΩ.isBounded.closure
  have hR : ∀ y ∈ closure O, |y| ≤ R₀ := fun y hy ↦ by
    rw [(hhom Ω).1] at hy
    have := hR₀ hy
    rw [mem_closedBall, dist_zero_right] at this
    rw [← Real.norm_eq_abs, ← LinearIsometryEquiv.norm_map lineIso]
    exact this
  obtain ⟨δ, hδ, hside⟩ := sideCondition_of_isC2AlphaDomain hα1 hΩ
  have hne : O.Nonempty := by
    obtain ⟨x, hx⟩ := hΩ.nonempty
    exact ⟨x 0, by simp only [O, mem_preimage, lineIso_apply_lineIso_symm]; exact hx⟩
  obtain ⟨C, hC, hsol⟩ := exists_solution_line hO hR hδ hside hne hα1 hμ
  refine ⟨C, hC, fun {f φ Mf Mφ} hMf hMφ hfb hfH hφc _ hφb _ ↦ ?_⟩
  obtain ⟨F, hFf, hFc, hFb, -⟩ := BaseProblem.exists_holder_extension_closure (K := Mf.toNNReal)
    (Ω := Ω) (f := f) hα0 (fun x hx ↦ by rw [Real.coe_toNNReal _ hMf]; exact hfb x hx) hfH
  rw [Real.coe_toNNReal _ hMf] at hFb
  set F' : ℝ → ℝ := fun t ↦ F (lineIso t) with hF'
  set g : ℝ → ℝ := fun t ↦ φ (lineIso t) with hg
  have hcl : ∀ {t : ℝ}, t ∈ closure O → lineIso t ∈ closure Ω := fun ht ↦ by
    rw [(hhom Ω).1] at ht; exact ht
  have hfr : ∀ {t : ℝ}, t ∈ frontier O ↔ lineIso t ∈ frontier Ω := fun {t} ↦ by
    rw [(hhom Ω).2]; rfl
  have hmapcl : ∀ {x : E₁}, x ∈ closure Ω → x 0 ∈ closure O := fun {x} hx ↦ by
    rw [(hhom Ω).1]; change lineIso (x 0) ∈ closure Ω; rw [lineIso_apply_lineIso_symm]; exact hx
  have hmapO : ∀ {x : E₁}, x ∈ Ω → x 0 ∈ O := fun {x} hx ↦ by
    change lineIso (x 0) ∈ Ω; rw [lineIso_apply_lineIso_symm]; exact hx
  have hF'c : ContinuousOn F' (closure O) :=
    hFc.comp lineIso.continuous.continuousOn fun t ht ↦ hcl ht
  have hF'b : ∀ x ∈ closure O, |F' x| ≤ Mf := fun x hx ↦ hFb _ (hcl hx)
  have hF'H : ∀ x ∈ O, ∀ y ∈ O, |F' x - F' y| ≤ Mf * |x - y| ^ (α : ℝ) := fun x hx y hy ↦ by
    have h := hfH.dist_le hx hy
    rw [Real.dist_eq, LinearIsometryEquiv.dist_map, Real.dist_eq, Real.coe_toNNReal _ hMf] at h
    simpa only [F', hFf hx, hFf hy] using h
  have hφcl : ∀ z ∈ closure Ω, |φ z| ≤ Mφ := fun z hz ↦ by
    have h1 : φ z ∈ closure (φ '' Ω) := hφc.image_closure ⟨z, hz, rfl⟩
    have h2 : φ '' Ω ⊆ Icc (-Mφ) Mφ := by
      rintro _ ⟨x, hx, rfl⟩; exact abs_le.1 (hφb x hx).1
    have h3 := closure_mono h2 h1
    rw [isClosed_Icc.closure_eq] at h3
    exact abs_le.2 h3
  have hgb : ∀ s ∈ frontier O, |g s| ≤ Mφ := fun s hs ↦
    hφcl _ (frontier_subset_closure (hfr.1 hs))
  obtain ⟨u, D, huc, hDc, hu2, hderiv, hbd, hHol, hbdry⟩ := hsol hMf hMφ hF'c hF'b hF'H hgb
  have hS : 0 ≤ C * (Mf + Mφ) := by positivity
  have hfd : ∀ x ∈ Ω, HasFDerivAt (fun y : E₁ ↦ u (y 0)) (D (x 0) • proj₁) x := fun x hx ↦ by
    have hx0 := hmapO hx
    have hdiff : DifferentiableAt ℝ u (x 0) :=
      (hu2.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hx0)
    rw [← (hderiv _ hx0).1]
    exact hdiff.hasDerivAt.comp_hasFDerivAt x proj₁.hasFDerivAt
  have hdir : ∀ i : Fin 2, proj₁ (![EuclideanSpace.basisFun (Fin 1) ℝ 0,
      EuclideanSpace.basisFun (Fin 1) ℝ 0] i) = 1 := by
    intro i; fin_cases i <;> simp [proj₁_apply]
  refine ⟨fun y ↦ u (y 0), fun y ↦ D (y 0) • proj₁,
    huc.comp proj₁.continuous.continuousOn fun x hx ↦ hmapcl hx,
    (hu2.comp_continuousLinearMap proj₁).mono fun x hx ↦ hmapO hx,
    (hDc.comp proj₁.continuous.continuousOn fun x hx ↦ hmapcl hx).smul continuousOn_const,
    fun x hx ↦ (hfd x hx).fderiv.symm, fun x hx ↦ ⟨?_, ?_, ?_⟩, ?_, fun x hx ↦ ?_,
    fun z hz ↦ ?_⟩
  · exact (hbd _ (hmapO hx)).1
  · rw [(hfd x hx).fderiv, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) norm_proj₁_le).trans (hbd _ (hmapO hx)).2.1
  · rw [norm_iteratedFDeriv_comp_proj₁, (hderiv _ (hmapO hx)).2]
    exact (hbd _ (hmapO hx)).2.2
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ hS]
    refine (norm_iteratedFDeriv_sub_le u x y).trans ?_
    rw [(hderiv _ (hmapO hx)).2, (hderiv _ (hmapO hy)).2]
    refine (hHol _ (hmapO hx) _ (hmapO hy)).trans (le_of_eq ?_)
    rw [← Real.dist_eq, ← lineIso_symm_apply, ← lineIso_symm_apply, LinearIsometryEquiv.dist_map]
  · rw [BaseProblem.nonDivergenceOp_laplace,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 1) ℝ)]
    beta_reduce
    rw [Fin.sum_univ_one, iteratedFDeriv_comp_proj₁,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp only [hdir]
    rw [← iteratedDeriv_eq_iteratedFDeriv, (hderiv _ (hmapO hx)).2]
    simp only [F', lineIso_apply_lineIso_symm, hFf hx]
    ring
  · have hs : z 0 ∈ frontier O := hfr.2 (by rw [lineIso_apply_lineIso_symm]; exact hz)
    have h := hbdry _ hs
    simp only [g, lineIso_apply_lineIso_symm] at h
    rw [← h, smul_apply, map_neg, proj₁_apply, smul_eq_mul]
    ring

/-- **The base Neumann problem in dimension one.** -/
theorem baseProblemOn_one {hn : 0 < 1} {Ω : Set E₁} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hΩ : IsC2AlphaDomain hn Ω α) : BaseProblem.BaseProblemOn Ω α :=
  BaseProblem.baseProblemOn_of_exists hΩ fun _ hμ ↦ exists_neumann_solution_one hα0 hα1 hΩ hμ

end ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim
