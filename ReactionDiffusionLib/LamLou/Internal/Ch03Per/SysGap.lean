/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysInf
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Gap
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.StrongLift
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.TimeMul
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Every eigenvalue of the system has real part at least `λ₁` (internal)

* `isSrcSol_timeComb`: the source version of `Ch02Eig.isEvolSol_timeComb`: for periodic strong
  solutions `u₁, u₂` (right sides `f₁, f₂`) and smooth `m₁, m₂`, the combination
  `m₁(t) u₁ + m₂(t) u₂` is a source solution with source
  `m₁ f₁ + m₁' u₁ + m₂ f₂ + m₂' u₂`.
* `SysContext.le_re_of_eigenvalue`: if every complex eigenvalue `z` of the period map of the
  system on liftable tuples satisfies `|z| ≤ e^{−λ₁ T}`, then `λ₁ ≤ Re μ` for every eigenvalue
  `μ` of (3.9). For an eigenfunction `(u, v)` the rotated combinations
  `e^{−α t}(cos(β t) u + sin(β t) v)`, `e^{−α t}(cos(β t) v − sin(β t) u)` (`μ = α + i β`) solve
  the system, their initial values are liftable (`Ch02Eig.mem_liftSet_of_strong`), and they give
  the eigenpair `z = e^{−μ T}` of the period map, `|z| = e^{−α T}`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.isSrcSol_timeComb`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysContext.le_re_of_eigenvalue`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ContDiff

section Scalar

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Combinations of periodic strong solutions are source solutions.** -/
theorem isSrcSol_timeComb
    {pt : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0t : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hpt : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), pt X = p X ∧ p0t X = p0 X)
    {u₁ u₂ f₁ f₂ G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h₁ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 u₁ f₁)
    (h₂ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 u₂ f₂)
    {m₁ m₂ : ℝ → ℝ} (hm₁ : ContDiff ℝ ∞ m₁) (hm₂ : ContDiff ℝ ∞ m₂)
    (hrel : ∀ X ∈ Ω ×ˢ Ioc 0 T, m₁ X.2 * f₁ X + deriv m₁ X.2 * u₁ X +
      (m₂ X.2 * f₂ X + deriv m₂ X.2 * u₂ X) = G X) :
    IsSrcSol Ω (symmT a) b pt c p0t 0 T G (fun X => m₁ X.2 * u₁ X + m₂ X.2 * u₂ X) := by
  obtain ⟨hs₁, hsub₁, hsup₁, -⟩ := h₁
  obtain ⟨hs₂, hsub₂, hsup₂, -⟩ := h₂
  have hc₁ := hsub₁.1
  have hc₂ := hsub₂.1
  obtain ⟨D₁, hD₁c, hD₁d, hB₁⟩ := exists_bc_eq_zero hsub₁ hsup₁ Ioc_subset_Icc_self
  obtain ⟨D₂, hD₂c, hD₂d, hB₂⟩ := exists_bc_eq_zero hsub₂ hsup₂ Ioc_subset_Icc_self
  have hm₁c := hm₁.continuous
  have hm₂c := hm₂.continuous
  refine ⟨?_, fun Q' hQ'o hQ'c hQ'sub => ?_, ?_⟩
  · exact ((hm₁c.comp continuous_snd).continuousOn.mul hc₁).add
      ((hm₂c.comp continuous_snd).continuousOn.mul hc₂)
  · have hQ'Q : Q' ⊆ Ω ×ˢ Ioc 0 T := fun X hX => by
      have := hQ'sub (subset_closure hX)
      exact ⟨this.1, this.2.1, this.2.2.le⟩
    have hQ'I : Q' ⊆ univ ×ˢ Icc 0 T := fun X hX =>
      ⟨trivial, (hQ'Q hX).2.1.le, (hQ'Q hX).2.2⟩
    have hfin : volume Q' ≠ ⊤ :=
      (hQ'c.measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    have hq : (1 : ℝ) < (N : ℝ) + 2 := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    have hr : (N : ℝ) + 1 ≤ (N : ℝ) + 2 := by linarith
    have e₁ := strongSol_timeMul hQ'I hm₁ (strongSol_restrict hQ'Q hfin hr (hs₁ _ hq))
    have e₂ := strongSol_timeMul hQ'I hm₂ (strongSol_restrict hQ'Q hfin hr (hs₂ _ hq))
    have e := strongSol_add e₁ e₂
    have e' := strongSol_congr_rhs hQ'o.measurableSet (g := G)
      (fun X hX => hrel X (hQ'Q hX)) e
    exact strongSol_symmT (by rw [hQ'o.interior_eq]) e'
  · refine ⟨fun X => m₁ X.2 • D₁ X + m₂ X.2 • D₂ X, ?_, fun X hX => ?_, fun X hX => ?_⟩
    · have hI : closure Ω ×ˢ Ioc 0 T ⊆ closure Ω ×ˢ Icc 0 T :=
        prod_mono subset_rfl Ioc_subset_Icc_self
      exact (((hm₁c.comp continuous_snd).continuousOn.smul (hD₁c.mono hI))).add
        ((hm₂c.comp continuous_snd).continuousOn.smul (hD₂c.mono hI))
    · have hX' : X ∈ Ω ×ˢ Icc 0 T := ⟨hX.1, Ioc_subset_Icc_self hX.2⟩
      exact ((hD₁d X hX').const_mul (m₁ X.2)).add ((hD₂d X hX').const_mul (m₂ X.2))
    · obtain ⟨hp1, hp2⟩ := hpt X ⟨hX.1, trivial⟩
      have h1 := hB₁ X hX
      have h2 := hB₂ X hX
      simp only [add_apply, smul_apply, smul_eq_mul,
        hp1, hp2]
      linear_combination m₁ X.2 * h1 + m₂ X.2 * h2

end Scalar

namespace SysContext

variable {N K : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- **Real parts of eigenvalues are at least `λ₁`.** See the module docstring. -/
theorem le_re_of_eigenvalue (X : SysContext hN Ω T a b p p0 C) {lam1 : ℝ}
    (hgap : ∀ (z : ℂ) (u₀ v₀ : liftSys X.Linf),
      ((u₀ : C(closure Ω × Fin K, ℝ)) ≠ 0 ∨ (v₀ : C(closure Ω × Fin K, ℝ)) ≠ 0) →
      sysPer (X.base X.hT) X.svInf u₀ =
        z.re • (u₀ : C(closure Ω × Fin K, ℝ)) - z.im • (v₀ : C(closure Ω × Fin K, ℝ)) →
      sysPer (X.base X.hT) X.svInf v₀ =
        z.im • (u₀ : C(closure Ω × Fin K, ℝ)) + z.re • (v₀ : C(closure Ω × Fin K, ℝ)) →
      ‖z‖ ≤ Real.exp (-lam1 * T))
    (μ : ℂ) (hμ : LamLou.IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ) :
    lam1 ≤ μ.re := by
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
  have hcomb : ∀ (k : Fin K) (Y : EuclideanSpace ℝ (Fin N) × ℝ) (c₁ c₂ : ℝ)
      (w₁ w₂ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ∑ l, C Y k l * (c₁ * w₁ l Y + c₂ * w₂ l Y) =
        c₁ * ∑ l, C Y k l * w₁ l Y + c₂ * ∑ l, C Y k l * w₂ l Y := by
    intro k Y c₁ c₂ w₁ w₂
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hW₁ : IsSysSol Ω (fun k => symmT (a k)) b (fun k => ptOf (X.β k))
      (fun k => p0Of (X.γ k)) C 0 T (fun k Y => m₁ Y.2 * u k Y + m₂ Y.2 * v k Y) := fun k =>
    isSrcSol_timeComb (X.heq k) (hu k) (hv k) hm₁c hm₂c fun Y _ => by
      rw [hcomb, hd₁, hd₂]; ring
  have hW₂ : IsSysSol Ω (fun k => symmT (a k)) b (fun k => ptOf (X.β k))
      (fun k => p0Of (X.γ k)) C 0 T (fun k Y => m₁ Y.2 * v k Y + -m₂ Y.2 * u k Y) := fun k =>
    isSrcSol_timeComb (X.heq k) (hv k) (hu k) hm₁c hm₂n fun Y _ => by
      rw [hcomb, hd₁, hd₂n]; ring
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
  have hznorm : ‖z‖ = Real.exp (-α' * T) := by
    rw [hz, Complex.norm_exp]
    simp [α']
  set H := X.base hT with hH
  have hrelu : sysPer H X.svInf ⟨u₀, hu₀L⟩ = z.re • u₀ - z.im • v₀ := by
    ext w
    rw [sysPer_apply H X.svInf ⟨u₀, hu₀L⟩ hW₁ (fun w => by simp [hu₀, hm₁0, hm₂0]) w]
    rw [hzre, hzim, ← hperu w.2 w.1 w.1.2, ← hperv w.2 w.1 w.1.2]
    simp [hu₀, hv₀]
  have hrelv : sysPer H X.svInf ⟨v₀, hv₀L⟩ = z.im • u₀ + z.re • v₀ := by
    ext w
    rw [sysPer_apply H X.svInf ⟨v₀, hv₀L⟩ hW₂ (fun w => by simp [hv₀, hm₁0, hm₂0]) w]
    rw [hzre, hzim, ← hperu w.2 w.1 w.1.2, ← hperv w.2 w.1 w.1.2]
    simp only [hu₀, hv₀, ContinuousMap.coe_mk, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  -- nontriviality
  have hne0 : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
    by_contra hcon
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
  have hle := hgap z ⟨u₀, hu₀L⟩ ⟨v₀, hv₀L⟩ hne0 hrelu hrelv
  rw [hznorm, Real.exp_le_exp] at hle
  have : lam1 * T ≤ α' * T := by linarith
  exact le_of_mul_le_mul_right this hT

end SysContext

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
