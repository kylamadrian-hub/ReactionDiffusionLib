/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysGap
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Gap
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.StrongLift
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Eigenfunctions of the system and eigenvectors of its period map (internal)

In the context `SysContext` of Theorem 3.2.1 (`N ≥ 1`), with `Pl` the period map of the system
on liftable tuples (`sysPer`):

* `isSysSol_exp`: for a real eigenfunction `φ` for `μ ∈ ℝ`, `e^{−μ t} φ` solves the system;
* `exists_init`: its initial value `w` is liftable and `Pl w = e^{−μ T} w`;
* `exists_eigenpair`: for an eigenvalue `μ ∈ ℂ`, `z = e^{−μ T}` is a complex eigenvalue of `Pl`
  with a liftable eigenpair (the construction in the proof of `SysContext.le_re_of_eigenvalue`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.isSysSol_exp`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.exists_init`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.exists_eigenpair`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped ContDiff

variable {N K : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- `∑_ℓ c_{kℓ} (c₁ w₁ + c₂ w₂) = c₁ ∑_ℓ c_{kℓ} w₁ + c₂ ∑_ℓ c_{kℓ} w₂`. -/
theorem sum_comb (k : Fin K) (Y : EuclideanSpace ℝ (Fin N) × ℝ) (c₁ c₂ : ℝ)
    (w₁ w₂ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    ∑ l, C Y k l * (c₁ * w₁ l Y + c₂ * w₂ l Y) =
      c₁ * ∑ l, C Y k l * w₁ l Y + c₂ * ∑ l, C Y k l * w₂ l Y := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The real eigenfunction hypothesis for `μ ∈ ℝ`. -/
abbrev IsRealEigfun (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ) (μ : ℝ)
    (φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  ∀ k, LamLou.IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
    (fun X => ∑ l, C X k l * φ l X + μ * φ k X)

namespace SysContext

/-- **Eigenfunctions give solutions of the system**: `e^{−μ t} φ`. -/
theorem isSysSol_exp (X : SysContext hN Ω T a b p p0 C) {μ : ℝ}
    {φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hφ : IsRealEigfun Ω T a b p p0 C μ φ) :
    IsSysSol Ω (fun k => symmT (a k)) b (fun k => ptOf (X.β k)) (fun k => p0Of (X.γ k)) C 0 T
      (fun k Y => Real.exp (-μ * Y.2) * φ k Y + 0 * φ k Y) := fun k =>
  isSrcSol_timeComb (X.heq k) (hφ k) (hφ k) (contDiff_exp_neg_mul μ)
    (contDiff_const (c := (0 : ℝ))) fun Y _ => by
      rw [sum_comb, (hasDerivAt_exp_neg_mul μ Y.2).deriv, deriv_const]
      ring

/-- **The initial value of an eigenfunction is a liftable eigenvector of the period map.** -/
theorem exists_init (X : SysContext hN Ω T a b p p0 C) {μ : ℝ}
    {φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hφ : IsRealEigfun Ω T a b p p0 C μ φ) :
    ∃ w : liftSys X.Linf, (∀ z : closure Ω × Fin K,
        (w : C(closure Ω × Fin K, ℝ)) z = φ z.2 ((z.1 : EuclideanSpace ℝ (Fin N)), 0)) ∧
      sysPer (X.base X.hT) X.svInf w = Real.exp (-μ * T) • (w : C(closure Ω × Fin K, ℝ)) := by
  have hT := X.hT
  have hc : ∀ k, ContinuousOn (φ k) (closure Ω ×ˢ Icc 0 T) := fun k => (hφ k).2.1.1
  have hperφ := fun k => periodic_closure hT.le (hc k) (hφ k).2.2.2
  set w₀ : C(closure Ω × Fin K, ℝ) := ⟨fun z => φ z.2 ((z.1 : EuclideanSpace ℝ (Fin N)), 0),
    continuous_prod_of_discrete_right.2 fun k => (hc k).comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun x => ⟨x.2, le_rfl, hT.le⟩⟩ with hw₀
  have hpp : ∀ k, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
      ptOf (X.β k) Y = p k Y ∧ p0Of (X.γ k) Y = p0 k Y :=
    fun k Y hY => X.heq k Y ⟨hY.1, mem_univ _⟩
  have hw₀L : w₀ ∈ liftSys X.Linf := mem_liftSys.2 fun k => X.mem_Linf.2 fun q hq =>
    mem_liftSet_of_strong (X.hS k q T hq hT) (hpp k) (hφ k) (u₀ := sliceL k w₀) fun x => rfl
  refine ⟨⟨w₀, hw₀L⟩, fun z => rfl, ?_⟩
  ext z
  rw [sysPer_apply (X.base hT) X.svInf ⟨w₀, hw₀L⟩ ((isSysSol_exp X) hφ) (fun z => by simp [hw₀]) z]
  rw [← hperφ z.2 z.1 z.1.2]
  simp [hw₀]

/-- **Eigenvalues of (3.9) give eigenvalues of the period map**: `z = e^{−μ T}` with a liftable
eigenpair. -/
theorem exists_eigenpair (X : SysContext hN Ω T a b p p0 C) (μ : ℂ)
    (hμ : LamLou.IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ) :
    ∃ u₀ v₀ : liftSys X.Linf,
      ((u₀ : C(closure Ω × Fin K, ℝ)) ≠ 0 ∨ (v₀ : C(closure Ω × Fin K, ℝ)) ≠ 0) ∧
      sysPer (X.base X.hT) X.svInf u₀ = (Complex.exp (-(μ * T))).re •
        (u₀ : C(closure Ω × Fin K, ℝ)) - (Complex.exp (-(μ * T))).im •
          (v₀ : C(closure Ω × Fin K, ℝ)) ∧
      sysPer (X.base X.hT) X.svInf v₀ = (Complex.exp (-(μ * T))).im •
        (u₀ : C(closure Ω × Fin K, ℝ)) + (Complex.exp (-(μ * T))).re •
          (v₀ : C(closure Ω × Fin K, ℝ)) := by
  have hT := X.hT
  obtain ⟨u, v, hX0, huv⟩ := hμ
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
  have hW₁ : IsSysSol Ω (fun k => symmT (a k)) b (fun k => ptOf (X.β k))
      (fun k => p0Of (X.γ k)) C 0 T (fun k Y => m₁ Y.2 * u k Y + m₂ Y.2 * v k Y) := fun k =>
    isSrcSol_timeComb (X.heq k) (hu k) (hv k) hm₁c hm₂c fun Y _ => by
      rw [sum_comb, hd₁, hd₂]; ring
  have hW₂ : IsSysSol Ω (fun k => symmT (a k)) b (fun k => ptOf (X.β k))
      (fun k => p0Of (X.γ k)) C 0 T (fun k Y => m₁ Y.2 * v k Y + -m₂ Y.2 * u k Y) := fun k =>
    isSrcSol_timeComb (X.heq k) (hv k) (hu k) hm₁c hm₂n fun Y _ => by
      rw [sum_comb, hd₁, hd₂n]; ring
  have hm₁0 : m₁ 0 = 1 := by simp [hm₁]
  have hm₂0 : m₂ 0 = 0 := by simp [hm₂]
  have huc : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc 0 T) := fun k => (hu k).2.1.1
  have hvc : ∀ k, ContinuousOn (v k) (closure Ω ×ˢ Icc 0 T) := fun k => (hv k).2.1.1
  have hperu := fun k => periodic_closure hT.le (huc k) (hu k).2.2.2
  have hperv := fun k => periodic_closure hT.le (hvc k) (hv k).2.2.2
  set u₀ : C(closure Ω × Fin K, ℝ) := ⟨fun w => u w.2 ((w.1 : EuclideanSpace ℝ (Fin N)), 0),
    continuous_prod_of_discrete_right.2 fun k => (huc k).comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun x => ⟨x.2, le_rfl, hT.le⟩⟩ with hu₀
  set v₀ : C(closure Ω × Fin K, ℝ) := ⟨fun w => v w.2 ((w.1 : EuclideanSpace ℝ (Fin N)), 0),
    continuous_prod_of_discrete_right.2 fun k => (hvc k).comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun x => ⟨x.2, le_rfl, hT.le⟩⟩ with hv₀
  have hpp : ∀ k, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
      ptOf (X.β k) Y = p k Y ∧ p0Of (X.γ k) Y = p0 k Y :=
    fun k Y hY => X.heq k Y ⟨hY.1, mem_univ _⟩
  have hu₀L : u₀ ∈ liftSys X.Linf := mem_liftSys.2 fun k => X.mem_Linf.2 fun q hq =>
    mem_liftSet_of_strong (X.hS k q T hq hT) (hpp k) (hu k) (u₀ := sliceL k u₀) fun x => rfl
  have hv₀L : v₀ ∈ liftSys X.Linf := mem_liftSys.2 fun k => X.mem_Linf.2 fun q hq =>
    mem_liftSet_of_strong (X.hS k q T hq hT) (hpp k) (hv k) (u₀ := sliceL k v₀) fun x => rfl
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
  set H := X.base hT with hH
  refine ⟨⟨u₀, hu₀L⟩, ⟨v₀, hv₀L⟩, ?_, ?_, ?_⟩
  · by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨hu0, hv0⟩ := hcon
    have h0w : ∀ k, ∀ x ∈ closure Ω, u k (x, 0) = 0 ∧ v k (x, 0) = 0 := fun k x hx => by
      have h1 := congrArg (fun f : C(closure Ω × Fin K, ℝ) => f (⟨x, hx⟩, k)) hu0
      have h2 := congrArg (fun f : C(closure Ω × Fin K, ℝ) => f (⟨x, hx⟩, k)) hv0
      simp only [hu₀, hv₀, ContinuousMap.coe_mk, ContinuousMap.zero_apply] at h1 h2
      exact ⟨h1, h2⟩
    have z₁ := hW₁.eqOn H.hH IsSysSol.zero X.hM H.hCb' H.hcoop fun k x hx => by
      simp [(h0w k x hx).1, (h0w k x hx).2]
    have z₂ := hW₂.eqOn H.hH IsSysSol.zero X.hM H.hCb' H.hcoop fun k x hx => by
      simp [(h0w k x hx).1, (h0w k x hx).2]
    obtain ⟨k, ⟨x, t⟩, ⟨hx, ht⟩, hXne⟩ := hX0
    have e₁ := z₁ k x (subset_closure hx) t (Ioc_subset_Icc_self ht)
    have e₂ := z₂ k x (subset_closure hx) t (Ioc_subset_Icc_self ht)
    simp only at e₁ e₂
    have hsq : m₁ t ^ 2 + m₂ t ^ 2 = Real.exp (-α' * t) ^ 2 := by
      simp only [hm₁, hm₂]
      have := Real.cos_sq_add_sin_sq (β' * t)
      linear_combination (Real.exp (-α' * t)) ^ 2 * this
    have hpos : 0 < m₁ t ^ 2 + m₂ t ^ 2 := by rw [hsq]; positivity
    have hu' : u k (x, t) = 0 := by
      have : (m₁ t ^ 2 + m₂ t ^ 2) * u k (x, t) = 0 := by
        linear_combination m₁ t * e₁ - m₂ t * e₂
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    have hv' : v k (x, t) = 0 := by
      have : (m₁ t ^ 2 + m₂ t ^ 2) * v k (x, t) = 0 := by
        linear_combination m₂ t * e₁ + m₁ t * e₂
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    rcases hXne with h | h
    · exact h hu'
    · exact h hv'
  · ext w
    rw [sysPer_apply H X.svInf ⟨u₀, hu₀L⟩ hW₁ (fun w => by simp [hu₀, hm₁0, hm₂0]) w]
    rw [hzre, hzim, ← hperu w.2 w.1 w.1.2, ← hperv w.2 w.1 w.1.2]
    simp [hu₀, hv₀]
  · ext w
    rw [sysPer_apply H X.svInf ⟨v₀, hv₀L⟩ hW₂ (fun w => by simp [hv₀, hm₁0, hm₂0]) w]
    rw [hzre, hzim, ← hperu w.2 w.1 w.1.2, ← hperv w.2 w.1 w.1.2]
    simp only [hu₀, hv₀, ContinuousMap.coe_mk, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
