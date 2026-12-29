/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm125Zero
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ExpTransform
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# The case `N = 0` of the oblique maximum principles (internal)

For `N = 0` the domain is the point space and the boundary is empty; a strong solution is a
`W^{1,1}` solution of `u' = c u` on compact subintervals of `(0, T)`. With `c ≤ k`,
`w = e^{−k t} u` satisfies `w(t) ≤ max (w(s)) 0` for `s ≤ t` (`zero_forward`, from
`Ch01KS.ode_core`), which gives `u ≤ e^{k t} M` (`zero_upper`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.zero_upper`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti ReactionDiffusionLib.LamLou.Internal.Ch01KS

/-- **Forward ODE estimate for `N = 0`.** -/
theorem zero_forward {T k : ℝ}
    {a : EuclideanSpace ℝ (Fin 0) × ℝ → Matrix (Fin 0) (Fin 0) ℝ}
    {b : EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0)}
    {c u : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ}
    (hck : ∀ X ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T, c X ≤ k)
    (hu : ContinuousOn u ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin 0) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution (((0 : ℕ) : ℝ) + 1) Q' a b c (fun _ => 0) u)
    {s t' : ℝ} (hs : 0 < s) (hst : s < t') (htT : t' < T) :
    Real.exp (-k * t') * u (0, t') ≤ max (Real.exp (-k * s) * u (0, s)) 0 := by
  set α : ℝ := s / 2 with hα
  set β : ℝ := (t' + T) / 2 with hβ
  have hαβ : α < β := by rw [hα, hβ]; linarith
  set Q : Set (EuclideanSpace ℝ (Fin 0) × ℝ) := univ ×ˢ Ioo α β with hQ
  have hQo : IsOpen Q := isOpen_univ.prod isOpen_Ioo
  have hQcl : closure Q = univ ×ˢ Icc α β := by
    rw [hQ, closure_prod_eq, closure_univ, closure_Ioo hαβ.ne]
  have hQc : IsCompact (closure Q) := by
    rw [hQcl]; exact (Set.subsingleton_of_subsingleton.isCompact).prod isCompact_Icc
  have hQsub : closure Q ⊆ univ ×ˢ Ioo 0 T := by
    rw [hQcl]
    exact Set.prod_mono subset_rfl fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hQT : Q ⊆ univ ×ˢ Icc α β := fun X hX => ⟨mem_univ _, hX.2.1.le, hX.2.2.le⟩
  obtain ⟨wt, wx, wxx, hWQ, heq⟩ :=
    Ch01KS.IsParabolicStrongSolution.exp_mul hQT k (hsol Q hQo hQc hQsub)
  obtain ⟨hu1, -, -, hut, -, -, hdt⟩ := isW21pSobolev_re hWQ
  have h1 : (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) = 1 := by simp
  rw [h1] at hu1 hut
  have hpre : eE ⁻¹' Q = Ioo α β := by
    ext τ; simp [hQ, eE_apply]
  have hQi : interior Q = Q := hQo.interior_eq
  have mpQ : MeasurePreserving eE (volume.restrict (Ioo α β)) (volume.restrict Q) := by
    have := mp_eE.restrict_preimage hQo.measurableSet; rwa [hpre] at this
  set w : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ := fun X => Real.exp (-k * X.2) * u X with hw
  have hψw : HasWeakLineDerivOn volume ⟨Ioo α β, isOpen_Ioo⟩ (w ∘ eE) (wt ∘ eE) 1 :=
    hasWeakLineDerivOn_comp_eE (Ω := ⟨interior Q, isOpen_interior⟩)
      (by simp only [TopologicalSpace.Opens.coe_mk, hQi, hpre]) hdt
  have hψi : IntegrableOn (w ∘ eE) (Ioo α β) :=
    memLp_one_iff_integrable.mp (hu1.comp_measurePreserving mpQ)
  have hψ'i : IntegrableOn (wt ∘ eE) (Ioo α β) :=
    memLp_one_iff_integrable.mp (hut.comp_measurePreserving mpQ)
  have hcb : ∀ τ ∈ Ioo α β, (fun τ => c (eE τ) - k) τ ≤ 0 := fun τ hτ => by
    have : eE τ ∈ Q := by rw [← mem_preimage, hpre]; exact hτ
    have := hck _ ⟨mem_univ _, by linarith [this.2.1], by linarith [this.2.2]⟩
    simp only; linarith
  have hineq : ∀ᵐ τ ∂(volume.restrict (Ioo α β)),
      (wt ∘ eE) τ - (fun τ => c (eE τ) - k) τ * (w ∘ eE) τ ≤ (fun _ => 0) τ := by
    have := mpQ.quasiMeasurePreserving.ae heq
    filter_upwards [this] with τ hτ
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Function.comp, mul_zero]
      at hτ ⊢
    linarith
  obtain ⟨v, hvc, hae, hvb⟩ := ode_core hαβ.le le_rfl hψw hψ'i hψi hcb hineq integrableOn_zero
  have hψc : ContinuousOn (w ∘ eE) (Ioo α β) := by
    refine ContinuousOn.mul (by fun_prop) (hu.comp eE.continuous.continuousOn fun τ hτ => ?_)
    rw [eE_apply]
    exact ⟨mem_univ _, by linarith [hτ.1], by linarith [hτ.2]⟩
  have hEq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hψc (hvc.mono Ioo_subset_Icc_self)
  have hs_in : s ∈ Ioo α β := ⟨by rw [hα]; linarith, by rw [hβ]; linarith⟩
  have ht_in : t' ∈ Ioo α β := ⟨by rw [hα]; linarith, by rw [hβ]; linarith⟩
  have key := hvb s t' hs_in.1.le hst.le ht_in.2.le
  rw [← hEq hs_in, ← hEq ht_in] at key
  simp only [Function.comp, eE_apply, intervalIntegral.integral_zero, abs_zero, add_zero,
    zero_mul, Real.exp_zero, one_mul, hw] at key
  exact key

/-- **Exponential sup bound for `N = 0`.** -/
theorem zero_upper {N : ℕ} (hN : N = 0) {Ω : Set (EuclideanSpace ℝ (Fin N))} {T k M : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ k) (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hM : 0 ≤ M) (h0 : ∀ x ∈ Ω, u (x, 0) ≤ M) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, u (x, t) ≤ Real.exp (k * t) * M := by
  subst hN
  intro x hx t ht
  have hΩ : Ω = univ := by
    obtain ⟨y, hy⟩ := (closure_nonempty_iff.mp ⟨x, hx⟩)
    exact eq_univ_of_forall fun z => by rw [Subsingleton.elim z y]; exact hy
  subst hΩ
  rw [closure_univ] at hu
  have hx0 : x = 0 := Subsingleton.elim _ _
  subst hx0
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  set w : ℝ → ℝ := fun τ => Real.exp (-k * τ) * u (0, τ) with hw
  have hwc : ContinuousOn w (Icc 0 T) := ContinuousOn.mul (by fun_prop)
    (hu.comp (Continuous.prodMk_right 0).continuousOn fun τ hτ => ⟨mem_univ _, hτ⟩)
  have hw0 : w 0 ≤ M := by simp only [hw, mul_zero, Real.exp_zero, one_mul]; exact h0 0 trivial
  -- `w ≤ M` on `(0, T)`
  have hmid : ∀ t' ∈ Ioo 0 T, w t' ≤ M := by
    intro t' ht'
    have hle : ∀ s ∈ Ioo 0 t', w t' ≤ max (w s) 0 := fun s hs =>
      zero_forward hck hu hsol hs.1 hs.2 ht'.2
    have hcl : (0 : ℝ) ∈ closure (Ioo 0 t') := by
      rw [closure_Ioo ht'.1.ne]; exact ⟨le_rfl, ht'.1.le⟩
    have hsub : Ioo 0 t' ⊆ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.le.trans ht'.2.le⟩
    have h := ContinuousWithinAt.closure_le hcl continuousWithinAt_const
      (((hwc 0 ⟨le_rfl, hT0⟩).mono hsub).max continuousWithinAt_const) hle
    exact h.trans (max_le hw0 hM)
  have hwt : w t ≤ M := by
    rcases ht.1.lt_or_eq with h0t | h0t
    · rcases ht.2.lt_or_eq with htT | htT
      · exact hmid t ⟨h0t, htT⟩
      · subst htT
        have hcl : t ∈ closure (Ioo 0 t) := by
          rw [closure_Ioo h0t.ne]; exact ⟨h0t.le, le_rfl⟩
        exact ContinuousWithinAt.closure_le hcl ((hwc t ⟨h0t.le, le_rfl⟩).mono
          Ioo_subset_Icc_self) continuousWithinAt_const hmid
    · subst h0t; exact hw0
  have e1 : u (0, t) = Real.exp (k * t) * w t := by
    simp only [hw, ← mul_assoc, ← Real.exp_add]; ring_nf; simp
  rw [e1]
  exact mul_le_mul_of_nonneg_left hwt (Real.exp_pos _).le

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska
