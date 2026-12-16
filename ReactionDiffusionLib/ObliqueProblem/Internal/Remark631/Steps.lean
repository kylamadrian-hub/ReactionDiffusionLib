/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm631.Continuity
public import ReactionDiffusionLib.ObliqueProblem.Internal.Remark631.Compact
import ReactionDiffusionLib.ObliqueProblem.Internal.BoundaryNormal.SignedCoefficients
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.Uniqueness
import ReactionDiffusionLib.ObliqueProblem.Internal.Remark631.Fredholm

/-!
# The two steps of the remark after Theorem 6.31

For the map `𝔏 = (L, N)` of Gilbarg–Trudinger's proof of Theorem 6.31 (p. 129):

* `ReactionDiffusionLib.ObliqueProblem.Remark631.injective_obliquePairL`: `𝔏` is one-to-one
  under the sign conditions of the remark (p. 130: "uniqueness holds under these conditions"),
  for boundary coefficients `σ γ`, `σ β` normalised by a sign `σ ≠ 0`. This is the uniqueness
  lemma `ReactionDiffusionLib.ObliqueProblem.eqOn_zero_of_oblique_of_isC2AlphaDomain`.
* `ReactionDiffusionLib.ObliqueProblem.Remark631.surjective_of_shift`: if `(L - μ, N)` is
  onto and one-to-one and `(L, N)` is one-to-one, then `(L, N)` is onto. Indeed
  `(L, N) = (L - μ, N) + μ (u ↦ (u, 0))` and `u ↦ u` is compact from `C^{2,α}(Ω̄)` into
  `C^α(Ω̄)`; this is the Fredholm alternative ("as in Theorem 6.15", p. 130).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Remark631

open Set Filter Topology TauCeti TauCeti.PDE Thm631
open scoped NNReal InnerProductSpace BoundedContinuousFunction

variable {n : ℕ} {hn : 0 < n} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Completeness of `C^{1,α}(Ū)` (`ReactionDiffusionLib.ObliqueProblem.Thm631.C1AlphaSpace`) for
an open set `U`: the jets `(φ, Dφ)` form a closed subspace. -/
theorem completeSpace_c1AlphaSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) : CompleteSpace (C1AlphaSpace α U) := by
  unfold C1AlphaSpace
  refine IsComplete.completeSpace_coe (IsClosed.isComplete ?_)
  let proj : (closure U →ᵇ ℝ) × HolderSpace α U (E →L[ℝ] ℝ) →
      (closure U →ᵇ ℝ) × (U →ᵇ (E →L[ℝ] ℝ)) :=
    fun J ↦ (J.1, HolderSpace.toBoundedContinuousFunctionCLM J.2)
  have hcont : Continuous proj := continuous_fst.prodMk
    (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp continuous_snd)
  have heq : ((c1Submodule α U : Submodule ℝ _) : Set _) =
      proj ⁻¹' {K | ∀ x : U, HasFDerivAt (extendZero (closure U) K.1) (K.2 ⟨x.1, x.2⟩) x.1} := by
    ext J
    simp only [SetLike.mem_coe, mem_preimage, mem_ofPred_eq, proj,
      HolderSpace.toBoundedContinuousFunctionCLM_apply,
      HolderSpace.toBoundedContinuousFunction_apply]
    rfl
  rw [heq]
  exact (isClosed_setOf_hasFDerivAt hU subset_closure subset_rfl).preimage hcont

/-- **Injectivity of `𝔏`** under the sign conditions of the remark after Theorem 6.31, for
boundary coefficients `d.γ = σ γ`, `d.β = σ β` on `∂Ω` with `σ ≠ 0`. -/
theorem injective_obliquePairL (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩconn : IsPreconnected Ω) {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam) (d : Coeffs Ω α M)
    {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, d.a x i j * ξ i * ξ j)
    (hc : ∀ x ∈ Ω, d.c x ≤ 0)
    (hobl : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0)
    (hγ_sign : ∀ z ∈ frontier Ω, 0 ≤ γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hnondeg : (∃ x ∈ Ω, d.c x ≠ 0) ∨ (∃ z ∈ frontier Ω, γ z ≠ 0))
    (hσ : ∀ z ∈ frontier Ω, σ z ≠ 0) (hdγ : ∀ z ∈ frontier Ω, d.γ z = σ z * γ z)
    (hdβ : ∀ z ∈ frontier Ω, d.β z = σ z • β z) :
    Function.Injective (obliquePairL hα hα1 hΩ hM d) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ eq_zero_of_eqOn_zero u ?_
  have hL : ∀ x ∈ Ω, nonDivergenceOp d.a d.b d.c u.toFun x = 0 := fun x hx ↦ by
    have h := congrArg (fun w ↦ w.1 ⟨x, hx⟩) hu
    simp only [obliquePairL_fst] at h
    exact h
  have hN : ∀ z ∈ frontier Ω, γ z * u.toFun z + u.gradExt z (β z) = 0 := fun z hz ↦ by
    obtain ⟨ψ, hψ, hψb⟩ := obliquePairL_snd hα hα1 hΩ hM d u
    have h0 : (Submodule.Quotient.mk ψ : C1AlphaSpace α Ω ⧸ boundaryZero α Ω) = 0 := by
      rw [← hψ, hu]
      rfl
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0 z hz
    rw [hψb z (frontier_subset_closure hz), hdγ z hz, hdβ z hz] at h1
    refine (boundaryCondition_smul_iff (u.gradExt z) (hσ z hz)).1 ?_
    rw [h1, mul_zero]
  exact eqOn_zero_of_oblique_of_isC2AlphaDomain hΩ hΩconn hlam hell
    (fun x hx i j ↦ (d.ha i j).1 x hx) d.hb.1 hc (fun x hx ↦ (abs_le.1 (d.hc.1 x hx)).1) hobl
    hγ_sign hnondeg u.continuousOn_toFun u.contDiffOn_two u.continuousOn_gradExt
    u.eqOn_gradExt_fderiv hL hN

/-- **Surjectivity of `𝔏` from the shifted problem** (Fredholm alternative). Let `d₀, d₁` have
the same `a, b, β, γ` and `c₀ = c₁ - μ`. If `𝔏₀` is bijective and `𝔏₁` is one-to-one, then `𝔏₁`
is onto. -/
theorem surjective_of_shift (hα : 0 < α) (hα1 : α < 1) (hΩ : IsC2AlphaDomain hn Ω α)
    {M μ : ℝ} (hM : 0 ≤ M) (d₀ d₁ : Coeffs Ω α M) (ha : d₀.a = d₁.a) (hb : d₀.b = d₁.b)
    (hβ : d₀.β = d₁.β) (hγ : d₀.γ = d₁.γ) (hc : ∀ x, d₀.c x = d₁.c x - μ)
    (h₀ : Function.Bijective (obliquePairL hα hα1 hΩ hM d₀))
    (h₁ : Function.Injective (obliquePairL hα hα1 hΩ hM d₁)) :
    Function.Surjective (obliquePairL hα hα1 hΩ hM d₁) := by
  let V : B1 hΩ.isOpen α →L[ℝ] HolderSpace α Ω ℝ := valueCompactL hα1 hΩ
  let I : HolderSpace α Ω ℝ →L[ℝ] B2 Ω α :=
    ContinuousLinearMap.inl ℝ (HolderSpace α Ω ℝ) (C1AlphaSpace α Ω ⧸ boundaryZero α Ω)
  let J : B1 hΩ.isOpen α →L[ℝ] B2 Ω α := μ • I.comp V
  have hV : IsCompactOperator V := isCompactOperator_valueCompactL hα1 hΩ
  have hIV : IsCompactOperator (I.comp V) := hV.clm_comp I
  have hJ : IsCompactOperator J := by
    rw [show (J : B1 hΩ.isOpen α → B2 Ω α) = μ • (I.comp V : B1 hΩ.isOpen α → B2 Ω α) from
      funext fun _ ↦ rfl]
    exact hIV.smul μ
  have hdec : obliquePairL hα hα1 hΩ hM d₁ = obliquePairL hα hα1 hΩ hM d₀ + J := by
    refine ContinuousLinearMap.ext fun u ↦ Prod.ext (HolderSpace.ext fun x ↦ ?_) ?_
    · have h2 : (J u).1 x = μ * u.toFun x.1 := by
        simp only [J, I, V, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, Prod.smul_fst, HolderSpace.smul_apply,
          valueCompactL_apply, smul_eq_mul]
      rw [_root_.add_apply, Prod.fst_add, HolderSpace.add_apply, h2, obliquePairL_fst,
        obliquePairL_fst, nonDivergenceOp_apply, nonDivergenceOp_apply, ha, hb, hc]
      ring
    · have h2 : (J u).2 = 0 := by
        simp only [J, I, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, Prod.smul_snd, smul_zero]
      rw [_root_.add_apply, Prod.snd_add, h2, add_zero]
      obtain ⟨ψ₀, hψ₀, hψ₀b⟩ := obliquePairL_snd hα hα1 hΩ hM d₀ u
      obtain ⟨ψ₁, hψ₁, hψ₁b⟩ := obliquePairL_snd hα hα1 hΩ hM d₁ u
      rw [hψ₀, hψ₁, mk_eq_mk_iff]
      intro z hz
      rw [hψ₀b z (frontier_subset_closure hz), hψ₁b z (frontier_subset_closure hz), hβ, hγ]
  have := completeSpace_c1AlphaSpace (α := α) hΩ.isOpen
  rw [hdec] at h₁ ⊢
  exact surjective_add_of_injective h₀ hJ h₁

end ReactionDiffusionLib.ObliqueProblem.Remark631
