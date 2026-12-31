/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Irred
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.FinGap
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.EigenRel
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Strong22
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.DimZeroWeak
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.DimZeroSys
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.DimZeroUniq
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysGap
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysOp
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.DimZero
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Gap
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lam–Lou, Theorem 3.2.2 and Remark 3.2.3 for `N = 0` (internal)

For `N = 0`, (3.9) is the cooperative ODE system `φ' = A(t) φ + λ φ`, `A(t) = (c_{kℓ}(0, t))`,
with the monodromy `Φ y = G y (T)` (`G y` the solution from `y`, as in
`Ch03Per.exists_weak_principal_dim_zero`, whose set-up is adapted here).

* `ode_transfer`: `g_l ≥ m > 0` and `A_{kl}(t₀) > 0` give `g_k(T) > 0` (`e^{M t} g_k` is
  nondecreasing and grows at rate `≥ A_{kl} m` near `t₀`);
* `exists_strong_principal_dim_zero`: if the relation "`c_{kl} > 0` somewhere in `Ω_T`" is
  irreducible (`IsIrred`), then `Φ^[K]` is strongly positive (`iterate_univ`), and the
  eigenfunction of Theorem 3.2.1 gives the principal eigenvalue: positivity, simplicity and the
  gap from `exists_fin_gap`, item 4 by comparison of eigenvalues, algebraic simplicity as in
  `Ch02Eig.alg_simple`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.exists_strong_principal_dim_zero`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology TauCeti.PDE Matrix
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped ContDiff

/-- **Transfer of positivity for the cooperative ODE system.** See the module docstring. -/
theorem ode_transfer {K : ℕ} {A : ℝ → Matrix (Fin K) (Fin K) ℝ} (hA : Continuous A) {M T : ℝ}
    (hM : 0 ≤ M) (hT : 0 < T) (hAb : ∀ s, ∀ k l, |A s k l| ≤ M)
    (hAc : ∀ s, ∀ k l, k ≠ l → 0 ≤ A s k l) {g : ℝ → Fin K → ℝ}
    (hgc : ContinuousOn g (Icc 0 T)) (hgd : ∀ t ∈ Ioo 0 T, HasDerivAt g (A t *ᵥ g t) t)
    (hgnn : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ g t k) {k l : Fin K} (hkl : k ≠ l) {m : ℝ} (hm : 0 < m)
    (hgl : ∀ t ∈ Icc 0 T, m ≤ g t l) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) (hA0 : 0 < A t₀ k l) :
    0 < g T k := by
  set f : ℝ → ℝ := fun t => Real.exp (M * t) * g t k with hf
  have hfc : ContinuousOn f (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_apply k).comp_continuousOn hgc)
  have hfd : ∀ t ∈ Ioo 0 T, HasDerivAt f (M * Real.exp (M * t) * g t k +
      Real.exp (M * t) * (A t *ᵥ g t) k) t := by
    intro t ht
    have he : HasDerivAt (fun t => Real.exp (M * t)) (M * Real.exp (M * t)) t := by
      have := ((hasDerivAt_id t).const_mul M).exp
      simpa [mul_comm] using this
    exact he.mul (hasDerivAt_pi.1 (hgd t ht) k)
  -- `f' ≥ A_{kl} m ≥ 0`
  have hlow : ∀ t ∈ Ioo 0 T, A t k l * m ≤ M * Real.exp (M * t) * g t k +
      Real.exp (M * t) * (A t *ᵥ g t) k := by
    intro t ht
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hc := Ch03Per2.SysContext.coupling_ge (A := A t) (v := g t) (M := M) hkl
      (hgnn t htI) (fun i hi => hAc t k i (Ne.symm hi)) (hAb t k k)
    have hE : 1 ≤ Real.exp (M * t) := Real.one_le_exp (mul_nonneg hM ht.1.le)
    have h1 : A t k l * m ≤ A t k l * g t l :=
      mul_le_mul_of_nonneg_left (hgl t htI) (hAc t k l hkl)
    have h2 : 0 ≤ A t k l * g t l := mul_nonneg (hAc t k l hkl) (hgnn t htI l)
    have h3 : A t k l * g t l ≤ ∑ i, A t k i * g t i + M * g t k := hc
    have h4 : 0 ≤ ∑ i, A t k i * g t i + M * g t k := h2.trans h3
    have e : M * Real.exp (M * t) * g t k + Real.exp (M * t) * (A t *ᵥ g t) k =
        Real.exp (M * t) * (∑ i, A t k i * g t i + M * g t k) := by
      simp only [Matrix.mulVec, dotProduct]; ring
    rw [e]
    nlinarith
  have hmono : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hfc ?_ ?_
    · rw [interior_Icc]; exact fun t ht => (hfd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hfd t ht).deriv]
      exact (mul_nonneg (hAc t k l hkl) hm.le).trans (hlow t ht)
  -- a window where `A_{kl} ≥ A_{kl}(t₀)/2`
  have hAkl : Continuous fun t => A t k l :=
    (continuous_apply l).comp ((continuous_apply k).comp hA)
  obtain ⟨δ, hδ, hδA⟩ := Metric.continuousAt_iff.1 hAkl.continuousAt (A t₀ k l / 2) (by linarith)
  set t₁ := max (t₀ - δ / 2) (t₀ / 2) with ht₁
  have ht₁0 : 0 < t₁ := lt_of_lt_of_le (by linarith [ht₀.1]) (le_max_right _ _)
  have ht₁t₀ : t₁ < t₀ := max_lt (by linarith) (by linarith [ht₀.1])
  have hwin : ∀ t ∈ Icc t₁ t₀, A t₀ k l / 2 ≤ A t k l := by
    intro t ht
    have hd : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      linarith [ht.1, le_max_left (t₀ - δ / 2) (t₀ / 2)]
    have := hδA hd
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1]
  set c := A t₀ k l / 2 * m with hc
  have hc0 : 0 < c := by positivity
  set h : ℝ → ℝ := fun t => f t - c * t with hh
  have hhmono : MonotoneOn h (Icc t₁ t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₀)
      (hfc.mono (Icc_subset_Icc ht₁0.le ht₀.2) |>.sub (continuous_const.mul
        continuous_id).continuousOn) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have hd : HasDerivAt h (M * Real.exp (M * t) * g t k +
          Real.exp (M * t) * (A t *ᵥ g t) k - c * 1) t :=
        (hfd t ⟨by linarith [ht.1], by linarith [ht.2, ht₀.2]⟩).sub
          ((hasDerivAt_id' t).const_mul c)
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Ioo 0 T := ⟨by linarith [ht.1], by linarith [ht.2, ht₀.2]⟩
      have hd : HasDerivAt h (M * Real.exp (M * t) * g t k +
          Real.exp (M * t) * (A t *ᵥ g t) k - c * 1) t :=
        (hfd t ht').sub ((hasDerivAt_id' t).const_mul c)
      rw [hd.deriv]
      have := hlow t ht'
      have hw := hwin t (Ioo_subset_Icc_self ht)
      have : c ≤ A t k l * m := mul_le_mul_of_nonneg_right hw hm.le
      simp only [mul_one]
      linarith
  have h1 := hhmono ⟨le_rfl, ht₁t₀.le⟩ ⟨ht₁t₀.le, le_rfl⟩ ht₁t₀.le
  have h2 := hmono ⟨le_rfl, hT.le⟩ ⟨ht₁0.le, ht₁t₀.le.trans ht₀.2⟩ ht₁0.le
  have h3 := hmono ⟨ht₀.1.le, ht₀.2⟩ ⟨hT.le, le_rfl⟩ ht₀.2
  have hf0 : 0 ≤ f 0 := mul_nonneg (Real.exp_pos _).le (hgnn 0 ⟨le_rfl, hT.le⟩ k)
  simp only [hh] at h1
  have hfT : 0 < f T := by nlinarith
  exact pos_of_mul_pos_right hfT (Real.exp_pos _).le

/-- Comparison of eigenvalues of a positive map of `ℝ^K`. -/
theorem rate_le_fin {K : ℕ} (Φ : (Fin K → ℝ) → Fin K → ℝ)
    (hlin : ∀ (c : ℝ) (y y' : Fin K → ℝ), Φ (c • y + y') = c • Φ y + Φ y')
    (hnn : ∀ y, (∀ k, 0 ≤ y k) → ∀ k, 0 ≤ Φ y k) {v₁ v₂ : Fin K → ℝ} {r₁ r₂ : ℝ}
    (hne : ∃ k, 0 < v₁ k) (hv₂ : ∀ k, 0 < v₂ k) (hP₁ : Φ v₁ = r₁ • v₁) (hP₂ : Φ v₂ = r₂ • v₂) :
    r₁ ≤ r₂ := by
  obtain ⟨k₁, hk₁⟩ := hne
  obtain ⟨k₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => v₁ k / v₂ k)
    ⟨k₁, Finset.mem_univ _⟩
  set κ := v₁ k₀ / v₂ k₀ with hκ
  have hle : ∀ k, v₁ k ≤ κ * v₂ k := fun k => by
    have := hmax k (Finset.mem_univ _)
    rwa [div_le_iff₀ (hv₂ k)] at this
  have hκpos : 0 < κ := by
    have := hle k₁
    nlinarith [hv₂ k₁]
  have h0 : Φ 0 = 0 := by
    have := hlin 1 0 0
    simp only [one_smul, add_zero] at this
    funext k; have := congrFun this k; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    linarith
  have hneg : Φ ((-1 : ℝ) • v₁) = (-1 : ℝ) • Φ v₁ := by simpa [h0] using hlin (-1) v₁ 0
  have h := hnn (κ • v₂ + (-1 : ℝ) • v₁) (fun k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hle k]) k₀
  rw [hlin, hneg] at h
  simp only [hP₁, hP₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have he : v₁ k₀ = κ * v₂ k₀ := by rw [hκ, div_mul_cancel₀ _ (hv₂ k₀).ne']
  rw [he] at h
  have hkw : 0 < κ * v₂ k₀ := mul_pos hκpos (hv₂ k₀)
  nlinarith

/-- **Lam–Lou, Theorem 3.2.2 and Remark 3.2.3, for `N = 0`** (irreducible coupling). -/
theorem exists_strong_principal_dim_zero {N K : ℕ} (hN : N = 0)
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
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    (hR : IsIrred fun k l => ∃ Y ∈ Ω ×ˢ Ioc 0 T, 0 < C Y k l) :
    ∃ lam1 : ℝ, LamLou.IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 := by
  obtain ⟨lam1, ⟨φ, hφne, hφnn, hφ⟩, -⟩ :=
    exists_weak_principal_dim_zero hN hK hset hC hper hcoop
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
  -- complex eigenvalues give eigenpairs of the monodromy
  have hpair : ∀ μ : ℂ, LamLou.IsPeriodicParabolicSystemEigenvalue univ T a b C p p0 μ →
      ∃ y₁ y₂ : Fin K → ℝ, (y₁ ≠ 0 ∨ y₂ ≠ 0) ∧
        G y₁ T = (Complex.exp (-(μ * T))).re • y₁ - (Complex.exp (-(μ * T))).im • y₂ ∧
        G y₂ T = (Complex.exp (-(μ * T))).im • y₁ + (Complex.exp (-(μ * T))).re • y₂ := by
    intro μ hμ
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
    exact ⟨y₁, y₂, hne0, h1, h2⟩
  -- real eigenfunctions and the monodromy
  have hpt0 : ∀ k, ∀ X ∈ frontier (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ (univ : Set ℝ),
      p k X = p k X ∧ p0 k X = p0 k X := fun _ _ _ => ⟨rfl, rfl⟩
  have hexp : ∀ (μ : ℝ) (ϕ : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ),
      IsRealEigfun univ T a b p p0 C μ ϕ →
      IsSysSol univ (fun k => symmT (a k)) b p p0 C 0 T
        (fun k Y => Real.exp (-μ * Y.2) * ϕ k Y + 0 * ϕ k Y) := fun μ ϕ hϕ k =>
    isSrcSol_timeComb (hpt0 k) (hϕ k) (hϕ k) (contDiff_exp_neg_mul μ)
      (contDiff_const (c := (0 : ℝ))) fun Y _ => by
        rw [sum_comb, (hasDerivAt_exp_neg_mul μ Y.2).deriv, deriv_const]
        ring
  have hrel : ∀ (μ : ℝ) (ϕ : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ),
      IsRealEigfun univ T a b p p0 C μ ϕ → ∀ k, ∀ t ∈ Icc 0 T,
        G (fun k => ϕ k (0, 0)) t k = Real.exp (-μ * t) * ϕ k (0, t) := by
    intro μ ϕ hϕ k t ht
    have e := huniq (hclass (fun k => ϕ k (0, 0))) (hexp μ ϕ hϕ) (fun k => by simp [hG0]) k t ht
    simpa using e
  have hrelT : ∀ (μ : ℝ) (ϕ : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ),
      IsRealEigfun univ T a b p p0 C μ ϕ →
        G (fun k => ϕ k (0, 0)) T = Real.exp (-μ * T) • fun k => ϕ k (0, 0) := by
    intro μ ϕ hϕ
    funext k
    rw [hrel μ ϕ hϕ k T ⟨hT.le, le_rfl⟩, ← (hϕ k).2.2.2 0 (mem_univ _)]
    rfl
  have hzero : ∀ (μ : ℝ) (ϕ : Fin K → EuclideanSpace ℝ (Fin 0) × ℝ → ℝ),
      IsRealEigfun univ T a b p p0 C μ ϕ → (∃ k, ∃ X ∈ univ ×ˢ Ioc 0 T, ϕ k X ≠ 0) →
        (fun k => ϕ k (0, 0)) ≠ 0 := by
    rintro μ ϕ hϕ ⟨k, ⟨x, t⟩, ⟨-, ht⟩, hne⟩ h0
    have hx : x = 0 := h00 x
    subst hx
    have e := huniq (hexp μ ϕ hϕ) IsSysSol.zero (fun k => by
      have := congrFun h0 k; simp only [Pi.zero_apply] at this; simp [this]) k t
      (Ioc_subset_Icc_self ht)
    simp only [zero_mul, add_zero] at e
    exact hne ((mul_eq_zero.1 e).resolve_left (Real.exp_pos _).ne')
  set Φ : (Fin K → ℝ) → Fin K → ℝ := fun y => G y T with hΦ
  have hnnΦ : ∀ y, (∀ k, 0 ≤ y k) → ∀ k, 0 ≤ Φ y k := fun y hy k =>
    (mul_nonneg (Real.exp_pos _).le (hy k)).trans (hGT y hy k)
  -- strong positivity of `Φ^[K]`
  have hstr : ∀ y : Fin K → ℝ, (∀ k, 0 ≤ y k) → y ≠ 0 → ∀ k, 0 < (Φ^[K] y) k := by
    intro y hy hy0 k
    obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hy0 (funext hcon)
    have hU := iterate_univ Φ (fun v => ∀ k, 0 ≤ v k) (fun v => {k | 0 < v k}) _ hR
      (fun v hv => hnnΦ v hv)
      (fun v hv k hk => lt_of_lt_of_le (mul_pos (Real.exp_pos _) hk) (hGT v hv k))
      (fun v hv k l hl ⟨Y, hY, hCY⟩ => by
        by_cases hkl : k = l
        · subst hkl; exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hl) (hGT v hv k)
        · have hCY' : 0 < A Y.2 k l := by rw [← hCX]; exact hCY
          refine ode_transfer hA hM0 hT (fun s => hAb s) (fun s => hAc s)
            ((hGc v).mono (Icc_subset_Icc_right (by linarith)))
            (fun t ht => hGd v t ⟨ht.1, by linarith [ht.2]⟩)
            (fun t ht k' => (mul_nonneg (Real.exp_pos _).le (hv k')).trans
              (hGpos v hv t ⟨ht.1, by linarith [ht.2]⟩ k')) hkl
            (m := Real.exp (-M * T) * v l) (mul_pos (Real.exp_pos _) hl) (fun t ht => ?_) hY.2 hCY'
          refine le_trans ?_ (hGpos v hv t ⟨ht.1, by linarith [ht.2]⟩ l)
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [ht.2]))
            (hv l)) hy ⟨l, lt_of_le_of_ne (hy l) (Ne.symm hl)⟩
    have : k ∈ {k | 0 < (Φ^[K] y) k} := by rw [hU]; exact mem_univ _
    exact this
  -- the eigenvector of `φ`
  set ρ := Real.exp (-lam1 * T) with hρdef
  have hρ : 0 < ρ := Real.exp_pos _
  set w : Fin K → ℝ := fun k => φ k (0, 0) with hw
  have hΦw : Φ w = ρ • w := hrelT lam1 φ hφ
  have hwnn : ∀ k, 0 ≤ w k := fun k => hφnn k _ ⟨by simp, le_rfl, hT.le⟩
  have hwne : w ≠ 0 := hzero lam1 φ hφ (by simpa using hφne)
  have hiter : ∀ {v : Fin K → ℝ} {r : ℝ}, Φ v = r • v → ∀ n : ℕ, Φ^[n] v = r ^ n • v := by
    intro v r hv n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have h1 := hlin (r ^ n) v 0
      rw [add_zero, h0G, add_zero] at h1
      change G (r ^ n • v) T = r ^ (n + 1) • v
      rw [h1, show G v T = r • v from hv, smul_smul, pow_succ]
  have hpos_of : ∀ {v : Fin K → ℝ} {r : ℝ}, 0 < r → (∀ k, 0 ≤ v k) → v ≠ 0 → Φ v = r • v →
      ∀ k, 0 < v k := by
    intro v r hr hv hv0 hΦv k
    have h := hstr v hv hv0 k
    rw [hiter hΦv K] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hwpos := hpos_of hρ hwnn hwne hΦw
  obtain ⟨hgeo, ε, hε, hgap⟩ := exists_fin_gap Φ hlin hGT hK hstr hρ hwpos hΦw
  have hX0 : ∀ X ∈ closure (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T,
      X = (0, X.2) := fun X _ => Prod.ext (h00 _) rfl
  refine ⟨lam1, φ, hφ, fun k X hX => ?_, fun ϕ hϕ => ?_, ?_, ?_, fun μ ϕ hϕ hϕnn hϕne => ?_⟩
  · -- positivity
    rw [hX0 X hX]
    have h1 := hrel lam1 φ hφ k X.2 hX.2
    have h2 := hGpos w hwnn X.2 ⟨hX.2.1, by linarith [hX.2.2]⟩ k
    have h3 : 0 < Real.exp (-lam1 * X.2) * φ k (0, X.2) := by
      rw [← h1]; exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hwpos k)) h2
    exact pos_of_mul_pos_right h3 (Real.exp_pos _).le
  · -- geometric simplicity
    obtain ⟨κ, hκ⟩ := hgeo _ (hrelT lam1 ϕ hϕ)
    refine ⟨κ, fun k X hX => ?_⟩
    rw [hX0 X hX]
    have hd := huniq ((hexp lam1 φ hφ).comb κ (hexp lam1 ϕ hϕ)) IsSysSol.zero (fun k => by
      have := congrFun hκ k
      simp only [Pi.smul_apply, smul_eq_mul] at this
      simp only [mul_zero, Real.exp_zero, one_mul, zero_mul, add_zero]
      rw [this]; ring) k X.2 hX.2
    simp only [zero_mul, add_zero] at hd
    have : Real.exp (-lam1 * X.2) * (κ * φ k (0, X.2) - ϕ k (0, X.2)) = 0 := by
      linear_combination hd
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · linarith
  · -- algebraic simplicity
    rintro ⟨ψ, hψ⟩
    set m₁ : ℝ → ℝ := fun t => Real.exp (-lam1 * t) with hm₁
    set m₂ : ℝ → ℝ := fun t => -t * Real.exp (-lam1 * t) with hm₂
    have hd₂ : ∀ t, HasDerivAt m₂ (-1 * Real.exp (-lam1 * t) +
        -t * (-lam1 * Real.exp (-lam1 * t))) t := fun t =>
      ((hasDerivAt_id t).neg).mul (hasDerivAt_exp_neg_mul lam1 t)
    have hm₂c : ContDiff ℝ ∞ m₂ := contDiff_id.neg.mul (contDiff_exp_neg_mul lam1)
    have hW : IsSysSol univ (fun k => symmT (a k)) b p p0 C 0 T
        (fun k Y => m₁ Y.2 * ψ k Y + m₂ Y.2 * φ k Y) :=
      fun k => isSrcSol_timeComb (hpt0 k) (hψ k) (hφ k) (contDiff_exp_neg_mul lam1) hm₂c
        fun Y _ => by
          rw [sum_comb, (hasDerivAt_exp_neg_mul lam1 Y.2).deriv, (hd₂ Y.2).deriv]
          simp only [hm₁, hm₂]
          ring
    set ψ₀ : Fin K → ℝ := fun k => ψ k (0, 0) with hψ₀
    obtain ⟨k₁, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => -ψ₀ k / w k)
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    set s := -ψ₀ k₁ / w k₁ with hs
    have hle : ∀ k, -ψ₀ k ≤ s * w k := fun k => by
      have := hmax k (Finset.mem_univ _)
      rwa [div_le_iff₀ (hwpos k)] at this
    have he : ψ₀ k₁ + s * w k₁ = 0 := by
      rw [hs, div_mul_cancel₀ _ (hwpos k₁).ne']; ring
    have hZ := hW.add ((hexp lam1 φ hφ).smul s)
    have hy : ∀ k, 0 ≤ ψ₀ k + s * w k := fun k => by linarith [hle k]
    have e := huniq hZ (hclass (fun k => ψ₀ k + s * w k)) (fun k => by
      simp [hm₁, hm₂, hG0, hψ₀, hw]) k₁ T ⟨hT.le, le_rfl⟩
    have h0 := (mul_nonneg (Real.exp_pos _).le (hy k₁)).trans
      (hGT (fun k => ψ₀ k + s * w k) hy k₁)
    rw [← e] at h0
    simp only [hm₁, hm₂, zero_mul, add_zero] at h0
    rw [← (hψ k₁).2.2.2 0 (mem_univ _), ← (hφ k₁).2.2.2 0 (mem_univ _)] at h0
    have hwz := hwpos k₁
    have hep := Real.exp_pos (-lam1 * T)
    have : 0 < T * Real.exp (-lam1 * T) * w k₁ := by positivity
    simp only [hψ₀, hw] at he hwz this
    nlinarith
  · -- the uniform gap
    set ε' := min ε (ρ / 2) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by linarith)
    have hε'ρ : ε' < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨-Real.log (ρ - ε') / T - lam1, ?_, fun μ hμ hne => ?_⟩
    · have h1 : Real.log (ρ - ε') < Real.log ρ := Real.log_lt_log (by linarith) (by linarith)
      rw [hρdef, Real.log_exp] at h1
      have : lam1 * T < -Real.log (ρ - ε') := by linarith
      have h2 : lam1 < -Real.log (ρ - ε') / T := by rw [lt_div_iff₀ hT]; linarith
      linarith
    obtain ⟨y₁, y₂, hne0, h1, h2⟩ := hpair μ hμ
    set z := Complex.exp (-(μ * T)) with hz
    have hzρ : z ≠ (ρ : ℂ) := by
      intro hzρ
      rw [hz, hρdef, Complex.ofReal_exp] at hzρ
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hzρ
      apply hne (-m)
      apply Complex.ext
      · have := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, Complex.add_re, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im, zero_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.mul_im, add_zero, neg_mul, Complex.re_ofNat, Complex.im_ofNat,
          sub_self] at this
        simp only
        have : μ.re * T = lam1 * T := by linarith
        exact mul_right_cancel₀ hT.ne' this
      · have := congrArg Complex.im hm
        simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
          Complex.I_re, Complex.I_im, zero_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.mul_re, sub_zero, zero_add, neg_mul, Complex.re_ofNat, Complex.im_ofNat,
          neg_zero] at this
        simp only [Int.cast_neg]
        field_simp
        linarith
    have hzle := hgap z y₁ y₂ hne0 h1 h2 hzρ
    have hzn : ‖z‖ = Real.exp (-(μ.re * T)) := by
      rw [hz, Complex.norm_exp]; simp
    rw [hzn] at hzle
    have hle : Real.exp (-(μ.re * T)) ≤ ρ - ε' :=
      hzle.trans (by linarith [min_le_left ε (ρ / 2)])
    have h3 : -(μ.re * T) ≤ Real.log (ρ - ε') := by
      rw [← Real.exp_le_exp, Real.exp_log (by linarith)]; exact hle
    have h4 : -Real.log (ρ - ε') / T ≤ μ.re := by rw [div_le_iff₀ hT]; linarith
    linarith
  · -- item 4
    have hw'nn : ∀ k, 0 ≤ ϕ k (0, 0) := fun k => hϕnn k _ ⟨by simp, le_rfl, hT.le⟩
    have hw'ne := hzero μ ϕ hϕ (by simpa using hϕne)
    have hw'pos := hpos_of (Real.exp_pos _) hw'nn hw'ne (hrelT μ ϕ hϕ)
    have r1 := rate_le_fin Φ hlin hnnΦ ⟨⟨0, hK⟩, hw'pos _⟩ hwpos (hrelT μ ϕ hϕ) hΦw
    have r2 := rate_le_fin Φ hlin hnnΦ ⟨⟨0, hK⟩, hwpos _⟩ hw'pos hΦw (hrelT μ ϕ hϕ)
    have h3 := Real.exp_injective (le_antisymm r1 r2)
    exact mul_right_cancel₀ hT.ne' (by linarith : μ * T = lam1 * T)

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
