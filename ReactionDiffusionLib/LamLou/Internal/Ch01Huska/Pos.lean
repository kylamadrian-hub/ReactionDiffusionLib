/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Upper
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Harnack
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm125Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Strict positivity up to the boundary (internal)

For a nonnegative solution with `u(·, 0) ≢ 0` (Húska 2006, Lemma 3.2, second sentence):
* `N ≥ 1` (`pos_pos`): in `Ω × (0, T]` by the interior Harnack inequality `harnack_meas` from
  a point `(x₀, s)` with `u(x₀, s) > 0`; at `∂Ω × (0, T]` by the boundary point lemma
  (`hopf_barrier_le`, `fderiv_neg_of_barrier`): a zero there would give `D u · p < 0`, against
  `p · D u + p⁰ u ≥ 0`;
* `N = 0` (`zero_pos`): the backward ODE estimate `u(s) ≤ e^{Λ T} u(t)` (as in
  `Ch01KS.lamlou_thm_1_2_5_i_zero`, with time reversed).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.pos_pos`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.zero_pos`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

/-- A continuous function positive at `0` is positive at some small `s ∈ (0, t/2]`. -/
theorem exists_small_pos {f : ℝ → ℝ} {T t : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hf : ContinuousWithinAt f (Icc 0 T) 0) (hpos : 0 < f 0) :
    ∃ s, 0 < s ∧ s ≤ t / 2 ∧ 0 < f s := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhdsWithin_iff.1 (hf.eventually (lt_mem_nhds hpos))
  refine ⟨min (t / 2) (δ / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
    hδf ⟨?_, ?_, ?_⟩⟩
  · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by linarith))]
    exact (min_le_right _ _).trans_lt (by linarith)
  · exact (lt_min (by linarith) (by linarith)).le
  · exact (min_le_left _ _).trans (by linarith)

/-- **Strict positivity for `N ≥ 1`.** -/
theorem pos_pos {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {T lam Λ : ℝ} (hlam : 0 < lam)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hco : CoeffBd Ω T lam Λ a b c)
    (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hB : LamLou.IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) p p0
      (fun _ => 0) u)
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, 0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1))
    (hnn : ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u X) (h0ne : ∃ x ∈ Ω, u (x, 0) ≠ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < u (x, t) := by
  obtain ⟨hΩb, hΩc⟩ := isSmoothConnectedDomain_iff.mp hΩ
  obtain ⟨x₀, hx₀, hne⟩ := h0ne
  have hT0 : ∀ t ∈ Ioc 0 T, 0 ≤ T := fun t ht => ht.1.le.trans ht.2
  -- interior positivity
  have hint : ∀ x ∈ Ω, ∀ t ∈ Ioc 0 T, 0 < u (x, t) := by
    intro x hx t ht
    have hpos0 : 0 < u (x₀, 0) :=
      lt_of_le_of_ne (hnn _ ⟨subset_closure hx₀, le_rfl, hT0 t ht⟩) hne.symm
    have hf : ContinuousWithinAt (fun τ => u (x₀, τ)) (Icc 0 T) 0 :=
      (hu _ ⟨subset_closure hx₀, le_rfl, hT0 t ht⟩).comp
        (Continuous.prodMk_right x₀).continuousWithinAt fun τ hτ => ⟨subset_closure hx₀, hτ⟩
    obtain ⟨s, hs0, hst, hus⟩ := exists_small_pos ht.1 ht.2 hf hpos0
    have hK : IsCompact ({x₀, x} : Set (EuclideanSpace ℝ (Fin N))) :=
      (Set.toFinite _).isCompact
    have hKΩ : ({x₀, x} : Set (EuclideanSpace ℝ (Fin N))) ⊆ Ω := by
      intro z hz; rcases hz with rfl | rfl <;> assumption
    obtain ⟨C, hC, hH⟩ := harnack_meas hN hΩb.isOpen hΩc.isPreconnected _ hK hKΩ s hs0 T lam Λ
      hlam
    have h := hH a b c hco.hell hco.hbd hco.ham hco.hbm hco.hcm u hu hsol
      (fun X hX => hnn X ⟨subset_closure hX.1, hX.2.1.le, hX.2.2⟩) s t le_rfl (by linarith)
      ht.2 x₀ (by simp) x (by simp)
    have : 0 < C * u (x, t) := lt_of_lt_of_le hus h
    exact pos_of_mul_pos_right this hC.le
  intro x hx t ht
  by_cases hxΩ : x ∈ Ω
  · exact hint x hxΩ t ht
  have hxf : x ∈ frontier Ω := by rw [frontier, hΩb.isOpen.interior_eq]; exact ⟨hx, hxΩ⟩
  by_contra hle
  have hu0 : u (x, t) = 0 :=
    le_antisymm (not_lt.mp hle) (hnn _ ⟨hx, ht.1.le, ht.2⟩)
  set Λ' := max Λ 0 with hΛ'
  have hΛ'0 : 0 ≤ Λ' := le_max_right _ _
  set ν := inwardUnitNormal Ω x with hν
  obtain ⟨R, hR, hRle, hballΩ, hνn⟩ :=
    Ch01Hopf.exists_small_ball_at_frontier hΩb hxf (r := √t / 2) (by positivity [ht.1])
  have hRt : R ^ 2 < t := by
    have h1 : R ^ 2 ≤ (√t / 2) ^ 2 := pow_le_pow_left₀ hR.le hRle 2
    rw [div_pow, Real.sq_sqrt ht.1.le] at h1
    linarith [ht.1]
  set y := x + R • ν with hy
  have hxy : x - y = -(R • ν) := by rw [hy]; abel
  have hxyn : ‖x - y‖ = R := by
    rw [hxy, norm_neg, norm_smul, hνn, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hcbΩ : closedBall y R ⊆ closure Ω := by
    rw [← closure_ball y hR.ne']; exact closure_mono hballΩ
  have hsubT : Ω ×ˢ Ioo 0 t ⊆ Ω ×ˢ Ioo 0 T :=
    prod_mono le_rfl (Ioo_subset_Ioo le_rfl ht.2)
  have hrs : volume.restrict (Ω ×ˢ Ioo 0 t) ≤ volume.restrict (Ω ×ˢ Ioo 0 T) :=
    Measure.restrict_mono hsubT le_rfl
  have hcyl : closedBall y R ×ˢ Icc (t - R ^ 2) t ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono hcbΩ (Icc_subset_Icc (by linarith) ht.2)
  obtain ⟨ε, α, hε, hα, hbar⟩ := hopf_barrier_le hN hlam hΛ'0 (K := Λ') hΛ'0 hR hballΩ hRt
    (a := a) (b := b) (fun X hX => hco.hell X (hsubT hX))
    (fun X hX => ⟨fun i j => ((hco.hbd X (hsubT hX)).1 i j).trans (le_max_left _ _),
      (hco.hbd X (hsubT hX)).2.1.trans (le_max_left _ _)⟩)
    (fun i j => (hco.ham i j).mono_measure hrs) (fun i => (hco.hbm i).mono_measure hrs)
    (v := u) (hu.mono hcyl) (fun X hX => hnn X (hcyl hX))
    (fun X hX => hint X.1 (hballΩ hX.1) X.2 ⟨by linarith [hX.2.1], hX.2.2.trans ht.2⟩)
    (fun Q' hQ'o hQ'c hQ'sub => by
      obtain ⟨ut, ux, uxx, hW, heq⟩ := hsol Q' hQ'o hQ'c (hQ'sub.trans hsubT)
      refine ⟨ut, ux, uxx, hW, ?_⟩
      filter_upwards [heq, ae_restrict_mem hQ'o.measurableSet] with X hX hXQ
      have hXΩ := hsubT (subset_closure.trans hQ'sub hXQ)
      have hcb := (hco.hbd X hXΩ).2.2
      have huX := hnn X ⟨subset_closure hXΩ.1, hXΩ.2.1.le, hXΩ.2.2.le⟩
      have h1 : 0 ≤ (c X + Λ') * u X :=
        mul_nonneg (by have := neg_abs_le (c X); have := le_max_left Λ 0; linarith) huX
      linarith)
  obtain ⟨_, Du, hDc, hDd, hBi⟩ := hB
  have hp : 0 < ⟪p (x, t), x - y⟫ := by
    rw [hxy, inner_neg_right, inner_smul_right]
    have := hobl (x, t) ⟨hxf, ht⟩
    rw [inner_neg_right] at this
    nlinarith
  have hlt := fderiv_neg_of_barrier (Ω := Ω) (I := Ioc 0 T) (f := u) (Df := Du)
    (x₁ := x) (y := y) (p := p (x, t)) (s := t) hR hε hα hxyn hp hballΩ ht
    (hDc _ ⟨hx, ht⟩) ((hu _ ⟨hx, ht.1.le, ht.2⟩).mono (prod_mono le_rfl Ioc_subset_Icc_self))
    hDd (fun x' h1 h2 => by have := hbar x' h1 h2; rw [hu0]; linarith)
  have hBX := hBi (x, t) ⟨hxf, ht⟩
  rw [hu0, mul_zero, add_zero] at hBX
  linarith

/-- Backward ODE estimate for `N = 0` (proof of `Ch01KS.lamlou_thm_1_2_5_i_zero`, with bounds
on `(0, T)` only). -/
theorem zero_backward {T Λ : ℝ} (hΛ : 0 ≤ Λ)
    {a : EuclideanSpace ℝ (Fin 0) × ℝ → Matrix (Fin 0) (Fin 0) ℝ}
    {b : EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0)}
    {c u : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ}
    (hcb : ∀ X ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T, |c X| ≤ Λ)
    (hu : ContinuousOn u ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin 0) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution (((0 : ℕ) : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ u (0, t))
    {s t' : ℝ} (hs : 0 < s) (hst : s < t') (htT : t' < T) :
    u (0, s) ≤ Real.exp (Λ * T) * u (0, t') := by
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
  obtain ⟨ut, ux, uxx, hWQ, heq⟩ := hsol Q hQo hQc hQsub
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
  have hcb' : ∀ τ ∈ Ioo (-β) (-α), (fun τ => -c (eEn τ)) τ ≤ Λ := fun τ hτ => by
    have hmem : eEn τ ∈ Q := by rw [← mem_preimage, hpre]; exact hτ
    have := hcb _ ⟨mem_univ _, by linarith [hmem.2.1], by linarith [hmem.2.2]⟩
    rw [abs_le] at this
    simp only; linarith
  have hineq : ∀ᵐ τ ∂(volume.restrict (Ioo (-β) (-α))),
      (fun τ => -ut (eEn τ)) τ - (fun τ => -c (eEn τ)) τ * (u ∘ eEn) τ ≤ (fun _ => 0) τ := by
    have := mpQ.quasiMeasurePreserving.ae heq
    filter_upwards [this] with τ hτ
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Function.comp] at hτ ⊢
    linarith
  obtain ⟨v, hvc, hae, hvb⟩ := ode_core (by linarith : -β ≤ -α) hΛ hψw hψ'i hψi hcb' hineq
    integrableOn_zero
  have hψc : ContinuousOn (u ∘ eEn) (Ioo (-β) (-α)) := by
    refine hu.comp eEn.continuous.continuousOn fun τ hτ => ?_
    rw [eEn_apply]
    exact ⟨mem_univ _, by linarith [hτ.2], by linarith [hτ.1]⟩
  have hEq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hψc (hvc.mono Ioo_subset_Icc_self)
  have hs_in : -s ∈ Ioo (-β) (-α) := ⟨by linarith, by linarith⟩
  have ht_in : -t' ∈ Ioo (-β) (-α) := ⟨by linarith, by linarith⟩
  have key := hvb (-t') (-s) (by linarith) (by linarith) (by linarith)
  rw [← hEq hs_in, ← hEq ht_in] at key
  simp only [Function.comp, eEn_apply, neg_neg, intervalIntegral.integral_zero, abs_zero,
    add_zero] at key
  have hu0 : 0 ≤ u (0, t') := hnn t' ⟨by linarith, htT.le⟩
  rw [max_eq_left hu0] at key
  refine key.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hu0)
  refine mul_le_mul_of_nonneg_left ?_ hΛ
  linarith

/-- **Strict positivity for `N = 0`.** -/
theorem zero_pos {T Λ : ℝ}
    {a : EuclideanSpace ℝ (Fin 0) × ℝ → Matrix (Fin 0) (Fin 0) ℝ}
    {b : EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0)}
    {c u : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ}
    (hcb : ∀ X ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T, |c X| ≤ Λ)
    (hu : ContinuousOn u ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin 0) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSolution (((0 : ℕ) : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ u (0, t)) (hpos0 : 0 < u (0, 0)) :
    ∀ t ∈ Ioc 0 T, 0 < u (0, t) := by
  set Λ' := max Λ 0 with hΛ'
  have hcb' : ∀ X ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T, |c X| ≤ Λ' :=
    fun X hX => (hcb X hX).trans (le_max_left _ _)
  have hE := Real.exp_pos (Λ' * T)
  have hwc : ContinuousOn (fun τ => u (0, τ)) (Icc 0 T) :=
    hu.comp (Continuous.prodMk_right 0).continuousOn fun τ hτ => ⟨mem_univ _, hτ⟩
  -- `u(0, 0) ≤ e^{Λ' T} u(0, t)` for `t ∈ (0, T)`
  have hmid : ∀ t ∈ Ioo 0 T, u (0, 0) ≤ Real.exp (Λ' * T) * u (0, t) := by
    intro t ht
    have hcl : (0 : ℝ) ∈ closure (Ioo 0 t) := by
      rw [closure_Ioo ht.1.ne]; exact ⟨le_rfl, ht.1.le⟩
    exact ContinuousWithinAt.closure_le hcl ((hwc 0 ⟨le_rfl, (ht.1.trans ht.2).le⟩).mono
      fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2.le⟩) continuousWithinAt_const
      fun s hs => zero_backward (le_max_right _ _) hcb' hu hsol hnn hs.1 hs.2 ht.2
  intro t ht
  have key : u (0, 0) ≤ Real.exp (Λ' * T) * u (0, t) := by
    rcases ht.2.lt_or_eq with htT | htT
    · exact hmid t ⟨ht.1, htT⟩
    · subst htT
      have hcl : t ∈ closure (Ioo 0 t) := by
        rw [closure_Ioo ht.1.ne]; exact ⟨ht.1.le, le_rfl⟩
      exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const
        (continuousWithinAt_const.mul ((hwc t ⟨ht.1.le, le_rfl⟩).mono Ioo_subset_Icc_self))
        hmid
  have : 0 < Real.exp (Λ' * T) * u (0, t) := lt_of_lt_of_le hpos0 key
  exact pos_of_mul_pos_right this hE.le

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska
