/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.DimZeroSys
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysGap
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysOp
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.FinEigen
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.DimZero
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Gap
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lam–Lou, Theorem 3.2.1 for `N = 0` (internal)

For `N = 0` the domain is the point `ℝ⁰` (empty boundary) and (3.9) is the cooperative linear
ODE system `φ' = A(t) φ + λ φ`, `A(t) = (c_{kℓ}(0, t))`. The solutions `G y` of `g' = A g`,
`g(0) = y` (`exists_ode_cooperative`) are solutions of the system in the class `IsSysSol`, unique
by `IsSysSol.eqOn_dim_zero`; the monodromy `y ↦ G y (T)` is linear, positive, compact (finite
dimension) with `G 1 (T) ≥ e^{−M T} 1`, so the weak Krein–Rutman theorem (`exists_nonneg_eigen`)
gives `r > 0` and `y ≥ 0`, `y ≠ 0`, `G y (T) = r y`; then `λ₁ = −(log r)/T`,
`φ(t) = e^{λ₁ t} G y (t)`, and `λ₁ ≤ Re μ` for every eigenvalue `μ` as for `N ≥ 1`
(`exists_weak_principal_dim_zero`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_weak_principal_dim_zero`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti.PDE Matrix
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ContDiff

/-- **Lam–Lou, Theorem 3.2.1, for `N = 0`.** See the module docstring. -/
theorem exists_weak_principal_dim_zero {N K : ℕ} (hN : N = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, LamLou.IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l) :
    ∃ lam1 : ℝ,
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        (∃ k, ∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ k X ≠ 0) ∧
        (∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, 0 ≤ φ k X) ∧
        ∀ k, LamLou.IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k)
          (φ k) (fun X => ∑ l, C X k l * φ l X + lam1 * φ k X)) ∧
      ∀ μ : ℂ, LamLou.IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ → lam1 ≤ μ.re := by
  subst hN
  set k₀ : Fin K := ⟨0, hK⟩
  have hT : 0 < T := (hset k₀).1.2.1
  have hT2 : 0 < 2 * T := by linarith
  have hΩs := (hset k₀).1.1
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩs).2.nonempty
  have hΩu : Ω = univ := eq_univ_of_forall fun z => Subsingleton.elim x₀ z ▸ hx₀
  subst hΩu
  have h00 : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x => Subsingleton.elim x 0
  -- the coefficient matrix `A(t) = C(0, t)`
  have hCc : ContinuousOn C ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ univ) :=
    continuousOn_univ_of_periodic isClosed_univ hT (by rwa [closure_univ] at hC)
      fun x _ t => (hper x (by simp) t).2
  set A : ℝ → Matrix (Fin K) (Fin K) ℝ := fun t => C (0, t) with hAdef
  have hA : Continuous A := continuousOn_univ.1 <|
    hCc.comp (continuous_const.prodMk continuous_id).continuousOn fun t _ =>
      ⟨mem_univ _, mem_univ _⟩
  have hCX : ∀ X : EuclideanSpace ℝ (Fin 0) × ℝ, C X = A X.2 := fun X => by
    simp only [hAdef]
    congr 1
    exact Prod.ext (h00 _) rfl
  have hcpt : IsCompact ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc (0 : ℝ) T) :=
    Set.subsingleton_of_subsingleton.isCompact.prod isCompact_Icc
  obtain ⟨M, hM0, hMb⟩ := exists_coupling_bound hcpt (by rwa [closure_univ] at hC)
  have hAb : ∀ s, ∀ k l, |A s k l| ≤ M := fun s => forall_of_periodic_Icc
    (S := (univ : Set (EuclideanSpace ℝ (Fin 0)))) (P := fun _ v => ∀ k l, |v k l| ≤ M) hT
    (fun x _ t => (hper x (by simp) t).2) (fun x _ s hs => hMb (x, s) ⟨mem_univ _, hs⟩) 0
    (mem_univ _) s
  have hAc : ∀ s, ∀ k l, k ≠ l → 0 ≤ A s k l := fun s k l hkl => forall_of_periodic_Ioc
    (S := (univ : Set (EuclideanSpace ℝ (Fin 0)))) (P := fun _ v => 0 ≤ v k l) hT
    (fun x _ t => (hper x (by simp) t).2) (fun x _ s hs => hcoop k l hkl (x, s) ⟨mem_univ _, hs⟩)
    0 (mem_univ _) s
  -- the ODE solutions on `[0, 2T]`
  choose G hGc hG0 hGd hGpos using fun y => exists_ode_cooperative hA hT2.le
    (fun s _ => hAb s) (fun s _ => hAc s) y
  have hGk : ∀ y k, ContinuousOn (fun t => G y t k) (Icc 0 (2 * T)) := fun y k =>
    (continuous_apply k).comp_continuousOn (hGc y)
  have hAG : ∀ y k, ContinuousOn (fun t => (A t *ᵥ G y t) k) (Icc 0 (2 * T)) := fun y k => by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun l _ =>
      ((continuous_apply l).comp ((continuous_apply k).comp hA)).continuousOn.mul (hGk y l)
  -- the ODE solutions are solutions of the system
  have hclass : ∀ y, IsSysSol (univ : Set (EuclideanSpace ℝ (Fin 0))) (fun k => symmT (a k)) b
      p p0 C 0 T (fun k X => G y X.2 k) := by
    intro y k
    have hcont : ContinuousOn (fun X : EuclideanSpace ℝ (Fin 0) × ℝ => G y X.2 k)
        (closure univ ×ˢ Icc 0 T) :=
      (hGk y k).comp continuous_snd.continuousOn fun X hX => ⟨hX.2.1, by linarith [hX.2.2]⟩
    refine ⟨hcont, fun Q' h1 h2 h3 => ?_, ⟨0, continuousOn_const, fun X _ => ?_,
      fun X hX => by simp at hX⟩⟩
    · have hQ' : Q' ⊆ univ ×ˢ Ioo 0 T := subset_closure.trans h3
      refine strongSol_dim_zero' h1.measurableSet
        ((h2.measure_lt_top.trans_le' (measure_mono subset_closure)).ne)
        (s₀ := 0) (s₁ := 2 * T) (fun X hX => ⟨mem_univ _, (hQ' hX).2.1.le, by
          linarith [(hQ' hX).2.2]⟩)
        (fun X hX => ⟨mem_univ _, (hQ' (interior_subset hX)).2.1, by
          linarith [(hQ' (interior_subset hX)).2.2]⟩)
        (g' := fun t => (A t *ᵥ G y t) k) (fun t ht => hasDerivAt_pi.1 (hGd y t ht) k)
        (hGk y k) (hAG y k) fun X _ => ?_
      rw [hCX]
      simp [Matrix.mulVec, dotProduct]
    · exact (hasFDerivAt_const (G y X.2 k) X.1).congr_of_eventuallyEq
        (Eventually.of_forall fun y' => rfl)
  have huniq : ∀ {u v : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ},
      IsSysSol univ (fun k => symmT (a k)) b p p0 C 0 T u →
      IsSysSol univ (fun k => symmT (a k)) b p p0 C 0 T v →
      (∀ k, u k (0, 0) = v k (0, 0)) → ∀ k, ∀ t ∈ Icc 0 T, u k (0, t) = v k (0, t) :=
    fun hu hv h0 => IsSysSol.eqOn_dim_zero hT hM0 (by rwa [closure_univ] at hC) hMb hu hv h0
  -- linearity of the monodromy
  have hlin : ∀ (c : ℝ) (y y' : Fin K → ℝ), G (c • y + y') T = c • G y T + G y' T := by
    intro c y y'
    funext k
    have h1 := huniq (hclass (c • y + y')) (((hclass y).smul c).add (hclass y'))
      (fun k => by simp [hG0]) k T ⟨hT.le, le_rfl⟩
    simpa using h1
  have h0G : G 0 T = 0 := by
    funext k
    have h := congrFun (hlin 1 0 0) k
    simp only [one_smul, add_zero, Pi.add_apply, Pi.zero_apply] at h ⊢
    linarith
  have hGT : ∀ y, (∀ k, 0 ≤ y k) → ∀ k, Real.exp (-M * T) * y k ≤ G y T k := fun y hy k =>
    hGpos y hy T ⟨hT.le, by linarith⟩ k
  obtain ⟨r, hr, ⟨y, hy0, hyne, hyGT⟩, hgap⟩ := exists_fin_eigen k₀ (fun y => G y T) hlin hGT
  have hΩb : Bornology.IsBounded (univ : Set (EuclideanSpace ℝ (Fin 0))) :=
    (isSmoothConnectedDomain_iff.mp hΩs).1.isBounded
  set lam1 : ℝ := -Real.log r / T with hlam1
  have hexpT : Real.exp (lam1 * T) = r⁻¹ := by
    rw [hlam1, div_mul_cancel₀ _ hT.ne', Real.exp_neg, Real.exp_log hr]
  set φ : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ :=
    fun k X => Real.exp (lam1 * X.2) * G y X.2 k with hφ
  have hvol : volume ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioc (0 : ℝ) T) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  refine ⟨lam1, ⟨φ, ?_, fun k X hX => ?_, fun k => ?_⟩, fun μ hμ => ?_⟩
  · obtain ⟨k, hk⟩ := hyne
    refine ⟨k, (0, T), ⟨mem_univ _, hT, le_rfl⟩, ?_⟩
    simp only [hφ]
    rw [hyGT, hexpT, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    exact hk
  · exact mul_nonneg (Real.exp_pos _).le (le_trans (mul_nonneg (Real.exp_pos _).le (hy0 k))
      (hGpos y hy0 X.2 ⟨hX.2.1, by linarith [hX.2.2]⟩ k))
  · -- the strong periodic solution
    have hφc : ContinuousOn (φ k) ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T) :=
      (Continuous.continuousOn (by fun_prop)).mul
        ((hGk y k).comp continuous_snd.continuousOn fun X hX => ⟨hX.2.1, by linarith [hX.2.2]⟩)
    have hder : ∀ t ∈ Ioo 0 (2 * T), HasDerivAt (fun t => Real.exp (lam1 * t) * G y t k)
        (lam1 * Real.exp (lam1 * t) * G y t k + Real.exp (lam1 * t) * (A t *ᵥ G y t) k) t := by
      intro t ht
      have he : HasDerivAt (fun t => Real.exp (lam1 * t)) (lam1 * Real.exp (lam1 * t)) t := by
        have := ((hasDerivAt_id t).const_mul lam1).exp
        simpa [mul_comm] using this
      exact (he.mul (hasDerivAt_pi.1 (hGd y t ht) k)).congr_deriv (by ring)
    refine ⟨fun q _ => strongSol_dim_zero' (MeasurableSet.univ.prod measurableSet_Ioc) hvol
      (s₀ := 0) (s₁ := 2 * T)
      (fun X hX => ⟨mem_univ _, hX.2.1.le, by linarith [hX.2.2]⟩)
      (fun X hX => by
        rw [interior_prod_eq, interior_univ, interior_Ioc] at hX
        exact ⟨mem_univ _, hX.2.1, by linarith [hX.2.2]⟩) hder
      ((Continuous.continuousOn (by fun_prop)).mul (hGk y k))
      ((Continuous.continuousOn (by fun_prop)).mul (hGk y k) |>.add
        ((Continuous.continuousOn (by fun_prop)).mul (hAG y k))) fun X _ => ?_,
      (bc_dim_zero hφc).1, (bc_dim_zero hφc).2, fun x _ => ?_⟩
    · have hs : ∑ l, C X k l * φ l X =
          Real.exp (lam1 * X.2) * (A X.2 *ᵥ G y X.2) k := by
        simp only [hφ, hCX X, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      simp only [hφ]
      ring
    · simp only [hφ, mul_zero, Real.exp_zero, one_mul]
      rw [hexpT, hyGT, hG0, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne',
        one_mul]
  · -- `λ₁ ≤ Re μ`
    obtain ⟨u', v', hX0, huv⟩ := hμ
    have hu := fun k => (huv k).1
    have hv := fun k => (huv k).2
    set α' := μ.re with hα'
    set β' := μ.im with hβ'
    set m₁ : ℝ → ℝ := fun t => Real.exp (-α' * t) * Real.cos (β' * t) with hm₁
    set m₂ : ℝ → ℝ := fun t => Real.exp (-α' * t) * Real.sin (β' * t) with hm₂
    have hm₁c : ContDiff ℝ ∞ m₁ :=
      (contDiff_exp_neg_mul α').mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hm₂c : ContDiff ℝ ∞ m₂ :=
      (contDiff_exp_neg_mul α').mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    have hm₂n : ContDiff ℝ ∞ (fun t => -m₂ t) := hm₂c.neg
    have hd₁ : ∀ t, deriv m₁ t = -α' * m₁ t - β' * m₂ t := fun t =>
      (hasDerivAt_expCos α' β' t).deriv
    have hd₂ : ∀ t, deriv m₂ t = -α' * m₂ t + β' * m₁ t := fun t =>
      (hasDerivAt_expSin α' β' t).deriv
    have hd₂n : ∀ t, deriv (fun t => -m₂ t) t = -(-α' * m₂ t + β' * m₁ t) := fun t => by
      rw [deriv.fun_neg, hd₂]
    have hcomb : ∀ (k : Fin K) (Y : EuclideanSpace ℝ (Fin 0) × ℝ) (c₁ c₂ : ℝ)
        (w₁ w₂ : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ),
        ∑ l, C Y k l * (c₁ * w₁ l Y + c₂ * w₂ l Y) =
          c₁ * ∑ l, C Y k l * w₁ l Y + c₂ * ∑ l, C Y k l * w₂ l Y := by
      intro k Y c₁ c₂ w₁ w₂
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hpt0 : ∀ k, ∀ X ∈ frontier (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ (univ : Set ℝ),
        p k X = p k X ∧ p0 k X = p0 k X := fun _ _ _ => ⟨rfl, rfl⟩
    have hW₁ : IsSysSol univ (fun k => symmT (a k)) b p p0 C 0 T
        (fun k Y => m₁ Y.2 * u' k Y + m₂ Y.2 * v' k Y) := fun k =>
      isSrcSol_timeComb (hpt0 k) (hu k) (hv k) hm₁c hm₂c fun Y _ => by
        rw [hcomb, hd₁, hd₂]; ring
    have hW₂ : IsSysSol univ (fun k => symmT (a k)) b p p0 C 0 T
        (fun k Y => m₁ Y.2 * v' k Y + -m₂ Y.2 * u' k Y) := fun k =>
      isSrcSol_timeComb (hpt0 k) (hv k) (hu k) hm₁c hm₂n fun Y _ => by
        rw [hcomb, hd₁, hd₂n]; ring
    have hm₁0 : m₁ 0 = 1 := by simp [hm₁]
    have hm₂0 : m₂ 0 = 0 := by simp [hm₂]
    have hperu : ∀ k, u' k (0, 0) = u' k (0, T) := fun k => (hu k).2.2.2 0 (mem_univ _)
    have hperv : ∀ k, v' k (0, 0) = v' k (0, T) := fun k => (hv k).2.2.2 0 (mem_univ _)
    set y₁ : Fin K → ℝ := fun k => u' k (0, 0) with hy₁
    set y₂ : Fin K → ℝ := fun k => v' k (0, 0) with hy₂
    set z : ℂ := Complex.exp (-(μ * T)) with hz
    have hzre : z.re = m₁ T := by
      simp only [hz, Complex.exp_re, hm₁, Complex.neg_re, Complex.neg_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Real.cos_neg, hα', hβ']
      ring_nf
    have hzim : z.im = -m₂ T := by
      simp only [hz, Complex.exp_im, hm₂, Complex.neg_re, Complex.neg_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Real.sin_neg, hα', hβ']
      ring_nf
    have hznorm : ‖z‖ = Real.exp (-α' * T) := by
      rw [hz, Complex.norm_exp]
      simp [α']
    have hT' : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have h1 : G y₁ T = z.re • y₁ - z.im • y₂ := by
      funext k
      have e := huniq (hclass y₁) hW₁ (fun k => by simp [hG0, hy₁, hm₁0, hm₂0]) k T hT'
      simp only at e
      rw [e, hzre, hzim, ← hperu k, ← hperv k]
      simp [hy₁, hy₂]
    have h2 : G y₂ T = z.im • y₁ + z.re • y₂ := by
      funext k
      have e := huniq (hclass y₂) hW₂ (fun k => by simp [hG0, hy₂, hm₁0, hm₂0]) k T hT'
      simp only at e
      rw [e, hzre, hzim, ← hperu k, ← hperv k]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy₁, hy₂]
      ring
    have hne0 : y₁ ≠ 0 ∨ y₂ ≠ 0 := by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨hu0', hv0'⟩ := hcon
      have z₁ := huniq hW₁ IsSysSol.zero fun k => by
        have a1 := congrFun hu0' k
        have a2 := congrFun hv0' k
        simp only [hy₁, hy₂, Pi.zero_apply] at a1 a2
        simp [a1, a2]
      have z₂ := huniq hW₂ IsSysSol.zero fun k => by
        have a1 := congrFun hu0' k
        have a2 := congrFun hv0' k
        simp only [hy₁, hy₂, Pi.zero_apply] at a1 a2
        simp [a1, a2]
      obtain ⟨k, ⟨x, t⟩, ⟨-, ht⟩, hXne⟩ := hX0
      have hx : x = 0 := h00 x
      subst hx
      have e₁ := z₁ k t (Ioc_subset_Icc_self ht)
      have e₂ := z₂ k t (Ioc_subset_Icc_self ht)
      simp only at e₁ e₂
      have hsq : m₁ t ^ 2 + m₂ t ^ 2 = Real.exp (-α' * t) ^ 2 := by
        simp only [hm₁, hm₂]
        have := Real.cos_sq_add_sin_sq (β' * t)
        linear_combination (Real.exp (-α' * t)) ^ 2 * this
      have hpos : 0 < m₁ t ^ 2 + m₂ t ^ 2 := by rw [hsq]; positivity
      have hu'' : u' k (0, t) = 0 := by
        have : (m₁ t ^ 2 + m₂ t ^ 2) * u' k (0, t) = 0 := by
          linear_combination m₁ t * e₁ - m₂ t * e₂
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      have hv'' : v' k (0, t) = 0 := by
        have : (m₁ t ^ 2 + m₂ t ^ 2) * v' k (0, t) = 0 := by
          linear_combination m₂ t * e₁ + m₁ t * e₂
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      rcases hXne with h | h
      · exact h hu''
      · exact h hv''
    have hle := hgap z y₁ y₂ hne0 h1 h2
    have hr' : r = Real.exp (-lam1 * T) := by
      rw [neg_mul, Real.exp_neg, hexpT, inv_inv]
    rw [hznorm, hr', Real.exp_le_exp] at hle
    have : lam1 * T ≤ α' * T := by linarith
    exact le_of_mul_le_mul_right this hT

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
