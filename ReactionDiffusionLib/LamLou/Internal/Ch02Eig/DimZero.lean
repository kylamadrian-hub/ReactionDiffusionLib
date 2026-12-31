/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolClass
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Gap
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Zero

/-!
# Lam–Lou, Theorem 2.1.1, for `N = 0` (internal)

For `N = 0` the domain is the point `Ω = ℝ⁰` (empty boundary) and (2.1) is the ODE
`φ' = (c(0, t) + λ) φ`. With `I(t) = ∫₀ᵗ c(0, s) ds`, `λ₁ = −I(T)/T` and
`φ₁(t) = e^{I(t) + λ₁ t} > 0` (`strongSol_dim_zero`). Uniqueness of class solutions
(`IsEvolSol.eqOn_dim_zero`, from `Ch01Huska.zero_upper`) and the class solutions of
`Items.lean` (`isEvolSol_exp`, `isEvolSol_gen`, `isEvolSol_timeComb`, valid for every `N`) give
items 1 and 4; every eigenvalue lies in `λ₁ + (2π i/T) ℤ`, so item 2 holds (vacuously).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ContDiff

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Uniqueness of class solutions for `N = 0`.** -/
theorem IsEvolSol.eqOn_dim_zero (hN : N = 0) {k : ℝ} (hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ k)
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsEvolSol Ω a b p c p0 0 T u)
    (hv : IsEvolSol Ω a b p c p0 0 T v) (h0 : ∀ x ∈ closure Ω, u (x, 0) = v (x, 0)) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, u (x, t) = v (x, t) := by
  intro x hx t ht
  have h1 := Ch01Huska.zero_upper hN hck (hu.sub hv).cont (hu.sub hv).strong le_rfl
    (fun y hy => by simp [h0 y (subset_closure hy)]) x hx t ht
  have h2 := Ch01Huska.zero_upper hN hck (hv.sub hu).cont (hv.sub hu).strong le_rfl
    (fun y hy => by simp [h0 y (subset_closure hy)]) x hx t ht
  simp only [mul_zero] at h1 h2
  linarith

/-- **A function of time is a strong solution for `N = 0`.** If `g' = g'` is continuous and
`f = g' − c g` on `Q`, then `g(t)` solves `u_t + L u = f` in `Q` (bounded time, finite measure). -/
theorem strongSol_dim_zero {Q : Set (EuclideanSpace ℝ (Fin 0) × ℝ)} (hQ : MeasurableSet Q)
    (hQf : volume Q ≠ ⊤) {s₀ s₁ : ℝ} (hQt : Q ⊆ univ ×ˢ Icc s₀ s₁) {q : ℝ}
    {a : EuclideanSpace ℝ (Fin 0) × ℝ → Matrix (Fin 0) (Fin 0) ℝ}
    {b : EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0)}
    {c f : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ} {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hf : ∀ X ∈ Q, f X = g' X.2 - c X * g X.2) :
    LamLou.IsParabolicStrongSolution q Q a b c f (fun X => g X.2) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQf
  have hb : ∀ {h : ℝ → ℝ}, Continuous h → MemLp (fun X : EuclideanSpace ℝ (Fin 0) × ℝ =>
      ((h X.2 : ℝ) : ℂ)) (ENNReal.ofReal q) (volume.restrict Q) := fun {h} hh => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s₀ s₁)
      hh.continuousOn
    refine MemLp.of_bound ((Complex.continuous_ofReal.comp (hh.comp
      continuous_snd)).aestronglyMeasurable) M ?_
    filter_upwards [ae_restrict_mem hQ] with X hX
    rw [Complex.norm_real]
    exact hM _ (hQt hX).2
  refine ⟨fun X => g' X.2, fun i => i.elim0, fun i => i.elim0, ⟨hb hgc, fun i => i.elim0,
    fun i => i.elim0, hb hg', fun i => i.elim0, fun i => i.elim0, ?_⟩, ?_⟩
  · refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((Complex.continuous_ofReal.comp (hgc.comp continuous_snd)).locallyIntegrable
        |>.locallyIntegrableOn _)
      ((Complex.continuous_ofReal.comp (hg'.comp continuous_snd)).locallyIntegrable
        |>.locallyIntegrableOn _) fun X _ => ?_
    unfold HasLineDerivAt
    have h1 := (HasDerivAt.comp_const_add X.2 0
      (by simpa using hg X.2 : HasDerivAt g (g' X.2) (X.2 + 0))).ofReal_comp
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [add_comm]
  · filter_upwards [ae_restrict_mem hQ] with X hX
    rw [hf X hX]
    simp

/-- A function on `ℝ⁰ × ℝ` constant in space satisfies any boundary condition on `∂ℝ⁰ = ∅`. -/
theorem bc_dim_zero {T : ℝ} {p : EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0)}
    {p0 u : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ}
    (hu : ContinuousOn u ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T)) :
    LamLou.IsParabolicClassicalBoundarySubsolution univ (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u ∧
      LamLou.IsParabolicClassicalBoundarySupersolution univ (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u := by
  have hd : ∀ X ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T,
      HasFDerivAt (fun y => u (y, X.2)) (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] ℝ) X.1 :=
    fun X _ => (hasFDerivAt_const (u (X.1, X.2)) X.1).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by rw [Subsingleton.elim y X.1])
  have hc : ContinuousOn u (closure (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T) := by
    rw [closure_univ]; exact hu
  refine ⟨⟨hc, 0, continuousOn_const, hd, fun X hX => ?_⟩, ⟨hc, 0, continuousOn_const, hd,
    fun X hX => ?_⟩⟩ <;> simp at hX

/-- **Lam–Lou, Theorem 2.1.1, for `N = 0`** (see the module docstring). -/
theorem exists_principal_dim_zero (hN : N = 0) (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t)) :
    ∃ lam1 : ℝ, IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 lam1 := by
  subst hN
  have hT : 0 < T := hset.1.2.1
  have hΩs := hset.1.1
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩs).1.isBounded
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩs).2.nonempty
  have hΩu : Ω = univ := eq_univ_of_forall fun z => Subsingleton.elim x₀ z ▸ hx₀
  subst hΩu
  have hcc : ContinuousOn c ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ univ) :=
    continuousOn_univ_of_periodic isClosed_univ hT (by
      have := hset.1.2.2.2.2.1; rwa [closure_univ] at this)
      fun x _ t => (hper x (by simp) t).2.2
  set C : ℝ → ℝ := fun t => c (0, t) with hC
  have hCc : Continuous C := continuousOn_univ.1 <|
    hcc.comp (continuous_const.prodMk continuous_id).continuousOn fun t _ =>
      ⟨mem_univ _, mem_univ _⟩
  have hcC : ∀ X : EuclideanSpace ℝ (Fin 0) × ℝ, c X = C X.2 := fun X => by
    simp only [hC]
    congr 1
    exact Prod.ext (Subsingleton.elim _ _) rfl
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, C s with hI
  have hId : ∀ t, HasDerivAt I (C t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hCc.intervalIntegrable _ _)
      (hCc.stronglyMeasurableAtFilter _ _) hCc.continuousAt
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun t => (hId t).continuousAt
  have hI0 : I 0 = 0 := by simp [hI]
  set lam1 : ℝ := -I T / T with hlam1
  set g : ℝ → ℝ := fun t => Real.exp (I t + lam1 * t) with hg
  have hgd : ∀ t, HasDerivAt g ((C t + lam1) * g t) t := fun t => by
    have h2 : HasDerivAt (fun t => lam1 * t) lam1 t := by
      simpa using (hasDerivAt_id t).const_mul lam1
    have h1 := (hId t).add h2
    exact h1.exp.congr_deriv (by simp only [hg, Pi.add_apply]; ring)
  have hg'c : Continuous fun t => (C t + lam1) * g t := by
    simp only [hg]; fun_prop
  set φ1 : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ := fun X => g X.2 with hφ1d
  have hφ0 : ∀ x, φ1 (x, 0) = 1 := fun x => by simp [hφ1d, hg, hI0]
  have hφT : ∀ x, φ1 (x, T) = 1 := fun x => by
    simp only [hφ1d, hg, hlam1]
    rw [div_mul_cancel₀ _ hT.ne', add_neg_cancel, Real.exp_zero]
  have hvol : volume ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioc (0 : ℝ) T) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hφc : ContinuousOn φ1 ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T) := by
    simp only [hφ1d, hg]; fun_prop
  have hφ1 : LamLou.IsPeriodicParabolicStrongSolution univ T a b c p p0 φ1
      (fun X => lam1 * φ1 X) :=
    ⟨fun q _ => strongSol_dim_zero (MeasurableSet.univ.prod measurableSet_Ioc) hvol
      (fun X hX => ⟨mem_univ _, Ioc_subset_Icc_self hX.2⟩) hgd hg'c
      (fun X _ => by rw [hcC]; simp only [hφ1d]; ring),
      (bc_dim_zero hφc).1, (bc_dim_zero hφc).2, fun x _ => by rw [hφ0, hφT]⟩
  -- the class and its uniqueness
  have hpt : ∀ X ∈ frontier (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ (univ : Set ℝ),
      p X = p X ∧ p0 X = p0 X := fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨k, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hCc.continuousOn
  have hck : ∀ X ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T, c X ≤ k := fun X hX => by
    rw [hcC]
    have := hk X.2 (Ioo_subset_Icc_self hX.2)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have uniq := fun {u v : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ}
      (hu : IsEvolSol univ (symmT a) b p c p0 0 T u)
      (hv : IsEvolSol univ (symmT a) b p c p0 0 T v)
      (h0 : ∀ x ∈ closure (univ : Set (EuclideanSpace ℝ (Fin 0))), u (x, 0) = v (x, 0)) =>
    IsEvolSol.eqOn_dim_zero rfl hck hu hv h0
  have hv := isEvolSol_exp hpt (pt := p) (p0t := p0) hφ1
  have h00 : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x => Subsingleton.elim x 0
  refine ⟨lam1, φ1, hφ1, fun X _ => Real.exp_pos _, fun φ hφ => ?_, ?_, ?_,
    fun μ φ hφ hnn hnt => ?_⟩
  · -- geometric simplicity
    refine ⟨φ (0, 0), fun X hX => ?_⟩
    have hw := isEvolSol_exp hpt (pt := p) (p0t := p0) hφ
    have h1 := uniq hw (hv.smul (φ (0, 0))) (fun x _ => by
      simp only [mul_zero, Real.exp_zero, one_mul, hφ0, mul_one, h00 x]) X.1 hX.1 X.2 hX.2
    simp only at h1
    have he := Real.exp_pos (-lam1 * X.2)
    have : Real.exp (-lam1 * X.2) * (φ X - φ (0, 0) * φ1 X) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h he.ne'
    · linarith
  · -- algebraic simplicity
    rintro ⟨ψ, hψ⟩
    have hW := isEvolSol_gen hpt (pt := p) (p0t := p0) hφ1 hψ
    have h1 := uniq hW (hv.smul (ψ (0, 0))) (fun x _ => by
      simp only [mul_zero, Real.exp_zero, one_mul, hφ0, mul_one, neg_zero,
        add_zero, h00 x]) 0 (by simp) T ⟨hT.le, le_rfl⟩
    simp only [hφT, mul_one] at h1
    rw [← hψ.2.2.2 0 (mem_univ _)] at h1
    have he := Real.exp_pos (-lam1 * T)
    nlinarith
  · -- item 2 holds vacuously: every eigenvalue is in `λ₁ + (2π i/T) ℤ`
    refine ⟨1, one_pos, fun μ hμ hne => ?_⟩
    exfalso
    obtain ⟨u, w, hX, hu, hw⟩ := hμ
    set α' := μ.re
    set β' := μ.im
    set m₁ : ℝ → ℝ := fun t => Real.exp (-α' * t) * Real.cos (β' * t) with hm₁
    set m₂ : ℝ → ℝ := fun t => Real.exp (-α' * t) * Real.sin (β' * t) with hm₂
    have hm₁c : ContDiff ℝ ∞ m₁ :=
      (contDiff_exp_neg_mul α').mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hm₂c : ContDiff ℝ ∞ m₂ :=
      (contDiff_exp_neg_mul α').mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hd₁ : ∀ t, deriv m₁ t = -α' * m₁ t - β' * m₂ t := fun t =>
      (hasDerivAt_expCos α' β' t).deriv
    have hd₂ : ∀ t, deriv m₂ t = -α' * m₂ t + β' * m₁ t := fun t =>
      (hasDerivAt_expSin α' β' t).deriv
    have hd₂n : ∀ t, deriv (fun t => -m₂ t) t = -(-α' * m₂ t + β' * m₁ t) := fun t => by
      rw [deriv.fun_neg, hd₂]
    have hW₁ := isEvolSol_timeComb hpt (pt := p) (p0t := p0) hu hw hm₁c hm₂c fun X _ => by
      rw [hd₁, hd₂]; ring
    have hW₂ := isEvolSol_timeComb hpt (pt := p) (p0t := p0) hw hu hm₁c hm₂c.neg fun X _ => by
      rw [hd₁, hd₂n]; ring
    have hm₁0 : m₁ 0 = 1 := by simp [hm₁]
    have hm₂0 : m₂ 0 = 0 := by simp [hm₂]
    set u₀ := u (0, 0)
    set w₀ := w (0, 0)
    have e₁ := fun t (ht : t ∈ Icc 0 T) => uniq hW₁ (hv.smul u₀) (fun x _ => by
      simp only [hm₁0, hm₂0, mul_zero, Real.exp_zero, one_mul, hφ0, mul_one, zero_mul,
        add_zero, h00 x, u₀]) 0 (by simp) t ht
    have e₂ := fun t (ht : t ∈ Icc 0 T) => uniq hW₂ (hv.smul w₀) (fun x _ => by
      simp only [hm₁0, hm₂0, mul_zero, Real.exp_zero, one_mul, hφ0, mul_one, neg_zero,
        zero_mul, add_zero, h00 x, w₀]) 0 (by simp) t ht
    have hT' : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have f₁ := e₁ T hT'
    have f₂ := e₂ T hT'
    simp only [hφT, mul_one] at f₁ f₂
    rw [← hu.2.2.2 0 (mem_univ _), ← hw.2.2.2 0 (mem_univ _)] at f₁ f₂
    set ρ := Real.exp (-lam1 * T) with hρ
    have hρ0 : 0 < ρ := Real.exp_pos _
    -- `(u₀, w₀) ≠ 0`
    have hne0 : u₀ ≠ 0 ∨ w₀ ≠ 0 := by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨⟨x, t⟩, ⟨-, ht⟩, hXne⟩ := hX
      have g₁ := e₁ t (Ioc_subset_Icc_self ht)
      have g₂ := e₂ t (Ioc_subset_Icc_self ht)
      simp only [hcon.1, hcon.2, zero_mul] at g₁ g₂
      rw [h00 x] at hXne
      have hsq : m₁ t ^ 2 + m₂ t ^ 2 = Real.exp (-α' * t) ^ 2 := by
        simp only [hm₁, hm₂]
        linear_combination (Real.exp (-α' * t)) ^ 2 * Real.cos_sq_add_sin_sq (β' * t)
      have hpos : 0 < m₁ t ^ 2 + m₂ t ^ 2 := by rw [hsq]; positivity
      have hu' : u (0, t) = 0 := by
        have : (m₁ t ^ 2 + m₂ t ^ 2) * u (0, t) = 0 := by
          linear_combination m₁ t * g₁ - m₂ t * g₂
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      have hw' : w (0, t) = 0 := by
        have : (m₁ t ^ 2 + m₂ t ^ 2) * w (0, t) = 0 := by
          linear_combination m₂ t * g₁ + m₁ t * g₂
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      rcases hXne with h | h
      · exact h hu'
      · exact h hw'
    -- the rotation has the real eigenvalue `ρ`
    have hdet : (m₁ T - ρ) ^ 2 + m₂ T ^ 2 = 0 := by
      rcases hne0 with h | h
      · have : ((m₁ T - ρ) ^ 2 + m₂ T ^ 2) * u₀ = 0 := by
          linear_combination (m₁ T - ρ) * f₁ - m₂ T * f₂
        exact (mul_eq_zero.1 this).resolve_right h
      · have : ((m₁ T - ρ) ^ 2 + m₂ T ^ 2) * w₀ = 0 := by
          linear_combination m₂ T * f₁ + (m₁ T - ρ) * f₂
        exact (mul_eq_zero.1 this).resolve_right h
    have hB : m₂ T = 0 := by nlinarith [sq_nonneg (m₁ T - ρ), sq_nonneg (m₂ T)]
    have hA : m₁ T = ρ := by nlinarith [sq_nonneg (m₁ T - ρ), sq_nonneg (m₂ T)]
    simp only [hm₂, mul_eq_zero, (Real.exp_pos _).ne', false_or] at hB
    rcases Real.sin_eq_zero_iff_cos_eq.1 hB with hc | hc
    · simp only [hm₁, hc, mul_one, hρ, Real.exp_eq_exp] at hA
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
      refine hne n (Complex.ext ?_ ?_)
      · change α' = lam1
        have := mul_right_cancel₀ hT.ne' (by linarith : -α' * T = -lam1 * T)
        linarith
      · change β' = 2 * Real.pi * n / T
        field_simp
        linarith
    · simp only [hm₁, hc] at hA
      have : Real.exp (-α' * T) * -1 < 0 := by
        have := Real.exp_pos (-α' * T); linarith
      linarith
  · -- item 4
    have hw := isEvolSol_exp hpt (pt := p) (p0t := p0) hφ
    have e := fun t (ht : t ∈ Icc 0 T) => uniq hw (hv.smul (φ (0, 0))) (fun x _ => by
      simp only [mul_zero, Real.exp_zero, one_mul, hφ0, mul_one, h00 x]) 0 (by simp) t ht
    by_cases h0 : φ (0, 0) = 0
    · exfalso
      obtain ⟨⟨x, t⟩, ⟨-, ht⟩, hXne⟩ := hnt
      have h1 := e t (Ioc_subset_Icc_self ht)
      simp only [h0, zero_mul] at h1
      rw [h00 x] at hXne
      rcases mul_eq_zero.1 h1 with h | h
      · exact (Real.exp_pos _).ne' h
      · exact hXne h
    · have h1 := e T ⟨hT.le, le_rfl⟩
      simp only [hφT, mul_one] at h1
      rw [← hφ.2.2.2 0 (mem_univ _)] at h1
      have h2 : Real.exp (-μ * T) = Real.exp (-lam1 * T) := by
        have := mul_right_cancel₀ h0 (by linarith : Real.exp (-μ * T) * φ (0, 0) =
          Real.exp (-lam1 * T) * φ (0, 0))
        exact this
      rw [Real.exp_eq_exp] at h2
      have := mul_right_cancel₀ hT.ne' (by linarith : -μ * T = -lam1 * T)
      linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
