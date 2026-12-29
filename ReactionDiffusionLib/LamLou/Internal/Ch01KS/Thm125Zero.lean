/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm127Zero
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm125Pos
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lam–Lou, Theorem 1.2.5, (1.17), for `N = 0` (internal)

For `N = 0` the domain is the point space and a strong solution of `u_t − c u = 0` is a
`W^{1,1}` function of time. Reversing time, `ψ(τ) = u(−τ)` satisfies `ψ' + c(−τ) ψ = 0`, and
`ode_core` gives `u(s) ≤ e^{Λ T} u(t')` for `s < t' < T`; the case `t = T` follows by continuity.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.lamlou_thm_1_2_5_i_zero`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.5, (1.17), p. 11.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

/-- `t ↦ (0, −t) : ℝ ≃L ℝ⁰ × ℝ`. -/
@[expose] def eEn : ℝ ≃L[ℝ] E₀ × ℝ := (ContinuousLinearEquiv.neg ℝ).trans eE

theorem eEn_apply (t : ℝ) : eEn t = ((0 : E₀), -t) := rfl

theorem mp_eEn : MeasurePreserving eEn volume volume :=
  mp_eE.comp (Measure.measurePreserving_neg (volume : Measure ℝ))

/-- **Transfer of a time derivative, reversing time.** -/
theorem hasWeakLineDerivOn_comp_eEn {Ω : TopologicalSpace.Opens (E₀ × ℝ)}
    {U : TopologicalSpace.Opens ℝ} (hU : (U : Set ℝ) = eEn ⁻¹' Ω) {u u' : E₀ × ℝ → ℝ}
    (h : HasWeakLineDerivOn volume Ω u u' ((0 : E₀), (1 : ℝ))) :
    HasWeakLineDerivOn volume U (u ∘ eEn) (fun t => -u' (eEn t)) 1 := by
  set D : E₀ × ℝ → E₀ × ℝ →L[ℝ] ℝ := fun X =>
    (ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (u' X) with hD
  have hF : HasWeakFDerivOn volume Ω u D := by
    rw [hasWeakFDerivOn_iff]
    intro v
    have hv : v = v.2 • ((0 : E₀), (1 : ℝ)) := by
      ext1
      · exact Subsingleton.elim _ _
      · simp
    have h2 := h.smul_direction v.2
    rw [← hv] at h2
    refine h2.congr_ae_deriv (Eventually.of_forall fun X => ?_)
    simp [hD]
  have h3 := (eEn.hasWeakFDerivOn_comp_iff (D := D) (U := U) (V := Ω) mp_eEn hU).2 hF
  have h4 := (hasWeakFDerivOn_iff.1 h3) 1
  refine h4.congr_ae_deriv (Eventually.of_forall fun t => ?_)
  simp [hD, eEn_apply]

/-- **Lam–Lou, Theorem 1.2.5, (1.17)**, for `N = 0`. -/
theorem lamlou_thm_1_2_5_i_zero {N : ℕ} (hN : N = 0) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : LamLou.IsParabolicSetting Ω T a b c) (K : Set (EuclideanSpace ℝ (Fin N)))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T → δ ≤ s → δ ≤ t - s →
        ∀ x ∈ K, ∀ y ∈ K, u (x, s) ≤ C₁ * u (y, t) := by
  subst hN
  obtain ⟨hΩd, hT, ha, hb, hc, -, -, -⟩ := hset
  obtain ⟨hΩsb, -⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.mp hΩd
  obtain ⟨Λ, hΛ, hbd⟩ := exists_coeff_bound hΩsb.isBounded ha hb hc
  refine ⟨Real.exp (Λ * T), Real.exp_pos _, ?_⟩
  intro u hu hW hpos s t hs ht hδs hδts x hx y hy
  have hΩ : Ω = univ := eq_univ_of_forall fun z => by
    rw [Subsingleton.elim z x]; exact hKΩ hx
  have hyx : y = (0 : E₀) := Subsingleton.elim _ _
  have hxx : x = (0 : E₀) := Subsingleton.elim _ _
  subst hyx hxx
  -- the claim for `s < t' < T`
  have hclaim : ∀ t', s < t' → t' < T → u (0, s) ≤ Real.exp (Λ * T) * u (0, t') := by
    intro t' hst' ht'T
    set α : ℝ := s / 2 with hα
    set β : ℝ := (t' + T) / 2 with hβ
    have hs0 : 0 < s := by linarith
    have hαβ : α < β := by rw [hα, hβ]; linarith
    set Q : Set (E₀ × ℝ) := univ ×ˢ Ioo α β with hQ
    have hQo : IsOpen Q := isOpen_univ.prod isOpen_Ioo
    have hQcl : closure Q = univ ×ˢ Icc α β := by
      rw [hQ, closure_prod_eq, closure_univ, closure_Ioo hαβ.ne]
    have hQc : IsCompact (closure Q) := by
      rw [hQcl]; exact (Set.subsingleton_of_subsingleton.isCompact).prod isCompact_Icc
    have hQsub : closure Q ⊆ Ω ×ˢ Ioo 0 T := by
      rw [hQcl, hΩ]
      exact Set.prod_mono subset_rfl fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨ut, ux, uxx, hWQ, heq⟩ := hW Q hQo hQc hQsub
    obtain ⟨hu1, -, -, hut, -, -, hdt⟩ := isW21pSobolev_re hWQ
    have h1 : (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) = 1 := by simp
    rw [h1] at hu1 hut
    have hpre : eEn ⁻¹' Q = Ioo (-β) (-α) := by
      ext τ
      simp only [hQ, mem_preimage, eEn_apply, mem_prod, mem_univ, true_and, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hQi : interior Q = Q := hQo.interior_eq
    have mpQ : MeasurePreserving eEn (volume.restrict (Ioo (-β) (-α))) (volume.restrict Q) := by
      have := mp_eEn.restrict_preimage hQo.measurableSet; rwa [hpre] at this
    have hψw : HasWeakLineDerivOn volume ⟨Ioo (-β) (-α), isOpen_Ioo⟩ (u ∘ eEn)
        (fun τ => -ut (eEn τ)) 1 :=
      hasWeakLineDerivOn_comp_eEn (Ω := ⟨interior Q, isOpen_interior⟩)
        (by simp only [TopologicalSpace.Opens.coe_mk, hQi, hpre]) hdt
    have hψi : IntegrableOn (u ∘ eEn) (Ioo (-β) (-α)) :=
      memLp_one_iff_integrable.mp (hu1.comp_measurePreserving mpQ)
    have hψ'i : IntegrableOn (fun τ => -ut (eEn τ)) (Ioo (-β) (-α)) :=
      (memLp_one_iff_integrable.mp (hut.comp_measurePreserving mpQ)).neg
    have hcb : ∀ τ ∈ Ioo (-β) (-α), (fun τ => -c (eEn τ)) τ ≤ Λ := fun τ hτ => by
      have hmem : eEn τ ∈ closure Ω ×ˢ Icc 0 T := by
        have : eEn τ ∈ Q := by rw [← mem_preimage, hpre]; exact hτ
        exact ⟨subset_closure (hΩ ▸ mem_univ _), by linarith [this.2.1],
          by linarith [this.2.2]⟩
      have := (hbd _ hmem).2.2
      rw [abs_le] at this
      simp only; linarith
    have hineq : ∀ᵐ τ ∂(volume.restrict (Ioo (-β) (-α))),
        (fun τ => -ut (eEn τ)) τ - (fun τ => -c (eEn τ)) τ * (u ∘ eEn) τ ≤ (fun _ => 0) τ := by
      have := mpQ.quasiMeasurePreserving.ae heq
      filter_upwards [this] with τ hτ
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Function.comp] at hτ ⊢
      linarith
    obtain ⟨v, hvc, hae, hvb⟩ := ode_core (by linarith : -β ≤ -α) hΛ hψw hψ'i hψi hcb hineq
      (integrableOn_zero)
    have hψc : ContinuousOn (u ∘ eEn) (Ioo (-β) (-α)) := by
      refine hu.comp eEn.continuous.continuousOn fun τ hτ => ?_
      rw [eEn_apply]
      exact ⟨subset_closure (hΩ ▸ mem_univ _), by linarith [hτ.2], by linarith [hτ.1]⟩
    have hEq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hψc (hvc.mono Ioo_subset_Icc_self)
    have hs_in : -s ∈ Ioo (-β) (-α) := ⟨by linarith, by linarith⟩
    have ht_in : -t' ∈ Ioo (-β) (-α) := ⟨by linarith, by linarith⟩
    have key := hvb (-t') (-s) (by linarith) (by linarith) (by linarith)
    rw [← hEq hs_in, ← hEq ht_in] at key
    simp only [Function.comp, eEn_apply, neg_neg, intervalIntegral.integral_zero, abs_zero,
      add_zero] at key
    have hu0 : 0 ≤ u (0, t') := hpos _ ⟨hΩ ▸ mem_univ _, by linarith, ht'T.le⟩
    rw [max_eq_left hu0] at key
    refine key.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hu0)
    refine mul_le_mul_of_nonneg_left ?_ hΛ
    linarith
  have hsT : s < T := by linarith [ht.2]
  rcases ht.2.lt_or_eq with htT | htT
  · exact hclaim t (by linarith) htT
  · subst htT
    set S : Set (E₀ × ℝ) := {(0 : E₀)} ×ˢ Ioo s t with hS
    have hcl : ((0 : E₀), t) ∈ closure S := by
      rw [hS, closure_prod_eq, closure_singleton, closure_Ioo (by linarith)]
      exact ⟨rfl, by linarith, le_rfl⟩
    have hSsub : S ⊆ closure Ω ×ˢ Icc 0 t := by
      rintro ⟨z, τ⟩ ⟨-, hτ⟩
      exact ⟨subset_closure (hΩ ▸ mem_univ _), by linarith [hτ.1], hτ.2.le⟩
    have hmem : ((0 : E₀), t) ∈ closure Ω ×ˢ Icc 0 t :=
      ⟨subset_closure (hΩ ▸ mem_univ _), by linarith, le_rfl⟩
    refine ContinuousWithinAt.closure_le hcl continuousWithinAt_const
      (continuousWithinAt_const.mul ((hu _ hmem).mono hSsub)) ?_
    rintro ⟨z, τ⟩ ⟨hz, hτ⟩
    obtain rfl : z = 0 := hz
    exact hclaim τ hτ.1 hτ.2

end ReactionDiffusionLib.LamLou.Internal.Ch01KS
