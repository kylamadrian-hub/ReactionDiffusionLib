/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Translate
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.StrongLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The uniform gap (item 2 of Lam–Lou, Theorem 2.1.1) from the gap of the period map (internal)

`gap_of_class_gap`: let `r > 0`, `ε > 0` be such that every complex eigenvalue `z ≠ r` of the
period map `Φ_T` on liftable initial values (in the class form: the solutions starting from
`u₀, v₀` have the values `Re z · u₀ − Im z · v₀`, `Im z · u₀ + Re z · v₀` at time `T`) has
`|z| < r − ε`. Then `λ₁ = −(log r)/T` has the uniform gap of item 2: for an eigenvalue `μ` of (2.1)
with eigenfunction `u + i v`, the initial values `u(·, 0), v(·, 0)` are liftable
(`mem_liftSet_of_strong`), the real and imaginary parts of `e^{−μ t}(u + i v)` are class
solutions (`isEvolSol_timeComb`), so `z = e^{−μT}` is an eigenvalue of `Φ_T`; `z = r` exactly when
`μ ∈ λ₁ + (2π i/T) ℤ`, and otherwise `e^{−T Re μ} < r − ε`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ContDiff NNReal

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} {κ K δ θ lam Λ k : ℝ}
  {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}

theorem hasDerivAt_expCos (α' β' t : ℝ) :
    HasDerivAt (fun t => Real.exp (-α' * t) * Real.cos (β' * t))
      (-α' * (Real.exp (-α' * t) * Real.cos (β' * t)) -
        β' * (Real.exp (-α' * t) * Real.sin (β' * t))) t := by
  have h2 : HasDerivAt (fun t => Real.cos (β' * t)) (-Real.sin (β' * t) * β') t := by
    simpa using ((hasDerivAt_id t).const_mul β').cos
  refine ((hasDerivAt_exp_neg_mul α' t).mul h2).congr_deriv ?_
  ring

theorem hasDerivAt_expSin (α' β' t : ℝ) :
    HasDerivAt (fun t => Real.exp (-α' * t) * Real.sin (β' * t))
      (-α' * (Real.exp (-α' * t) * Real.sin (β' * t)) +
        β' * (Real.exp (-α' * t) * Real.cos (β' * t))) t := by
  have h2 : HasDerivAt (fun t => Real.sin (β' * t)) (Real.cos (β' * t) * β') t := by
    simpa using ((hasDerivAt_id t).const_mul β').sin
  refine ((hasDerivAt_exp_neg_mul α' t).mul h2).congr_deriv ?_
  ring

/-- **The uniform gap from the gap of the period map** (see the module docstring). -/
theorem gap_of_class_gap (hT : 0 < T)
    (heq : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ptOf β X = p X ∧ p0Of γ X = p0 X)
    {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
    {cK : ℝ × (Fin N → ℝ) → ℝ}
    (S₀ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ ((N : ℝ) + 3) T lam Λ k (symmT a) b
      (ptOf β) c (p0Of γ))
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hcg : ∀ (z : ℂ) (u₀ v₀ : C(closure Ω, ℝ)),
      u₀ ∈ liftSet Ω β γ ((N : ℝ) + 3) T → v₀ ∈ liftSet Ω β γ ((N : ℝ) + 3) T →
      (u₀ ≠ 0 ∨ v₀ ≠ 0) →
      (∀ W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W →
        (∀ x : closure Ω, W (x, 0) = u₀ x) →
          ∀ x : closure Ω, W (x, T) = z.re * u₀ x - z.im * v₀ x) →
      (∀ W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W →
        (∀ x : closure Ω, W (x, 0) = v₀ x) →
          ∀ x : closure Ω, W (x, T) = z.im * u₀ x + z.re * v₀ x) →
      z ≠ (r : ℂ) → ‖z‖ < r - ε) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ μ : ℂ, LamLou.IsPeriodicParabolicEigenvalue Ω T a b c p p0 μ →
      (∀ n : ℤ, μ ≠ ⟨-Real.log r / T, 2 * Real.pi * n / T⟩) →
        -Real.log r / T + δ' ≤ μ.re := by
  set ε' := min ε (r / 2) with hε'def
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hrε : 0 < r - ε' := by linarith [min_le_right ε (r / 2)]
  have hlog : Real.log (r - ε') < Real.log r := Real.log_lt_log hrε (by linarith)
  refine ⟨(Real.log r - Real.log (r - ε')) / T, div_pos (by linarith) hT,
    fun μ hμ hne => ?_⟩
  obtain ⟨u, v, hX, hu, hv⟩ := hμ
  have hpp : ∀ X ∈ frontier Ω ×ˢ Icc 0 T, ptOf β X = p X ∧ p0Of γ X = p0 X :=
    fun X hX => heq X ⟨hX.1, mem_univ _⟩
  have huc : ContinuousOn u (closure Ω ×ˢ Icc 0 T) := hu.2.1.1
  have hvc : ContinuousOn v (closure Ω ×ˢ Icc 0 T) := hv.2.1.1
  set u₀ : C(closure Ω, ℝ) := ⟨fun x => u ((x : EuclideanSpace ℝ (Fin N)), 0),
    huc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun x => ⟨x.2, le_rfl, hT.le⟩⟩ with hu₀
  set v₀ : C(closure Ω, ℝ) := ⟨fun x => v ((x : EuclideanSpace ℝ (Fin N)), 0),
    hvc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun x => ⟨x.2, le_rfl, hT.le⟩⟩ with hv₀
  have hu₀L := mem_liftSet_of_strong S₀ hpp hu (u₀ := u₀) fun x => rfl
  have hv₀L := mem_liftSet_of_strong S₀ hpp hv (u₀ := v₀) fun x => rfl
  -- the rotated solutions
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
  have hW₁ := isEvolSol_timeComb heq hu hv hm₁c hm₂c fun X _ => by
    rw [hd₁, hd₂]; ring
  have hW₂ := isEvolSol_timeComb heq hv hu hm₁c hm₂n fun X _ => by
    rw [hd₁, hd₂n]; ring
  have hm₁0 : m₁ 0 = 1 := by simp [hm₁]
  have hm₂0 : m₂ 0 = 0 := by simp [hm₂]
  have hperu := periodic_closure hT.le huc hu.2.2.2
  have hperv := periodic_closure hT.le hvc hv.2.2.2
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
  -- the eigenpair of the period map
  have hE := S₀.evol
  have hrelu : ∀ W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W →
      (∀ x : closure Ω, W (x, 0) = u₀ x) →
        ∀ x : closure Ω, W (x, T) = z.re * u₀ x - z.im * v₀ x := by
    intro W hW h0 x
    have h1 := hW.eqOn hE hW₁ (fun y hy => by
      rw [h0 ⟨y, hy⟩]; simp [hu₀, hm₁0, hm₂0]) x x.2 T ⟨hT.le, le_rfl⟩
    rw [h1, hzre, hzim, ← hperu x x.2, ← hperv x x.2]
    simp [hu₀, hv₀]
  have hrelv : ∀ W : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T W →
      (∀ x : closure Ω, W (x, 0) = v₀ x) →
        ∀ x : closure Ω, W (x, T) = z.im * u₀ x + z.re * v₀ x := by
    intro W hW h0 x
    have h1 := hW.eqOn hE hW₂ (fun y hy => by
      rw [h0 ⟨y, hy⟩]; simp [hv₀, hm₁0, hm₂0]) x x.2 T ⟨hT.le, le_rfl⟩
    rw [h1, hzre, hzim, ← hperu x x.2, ← hperv x x.2]
    simp only [hu₀, hv₀, ContinuousMap.coe_mk]
    ring
  -- nontriviality
  have hne0 : u₀ ≠ 0 ∨ v₀ ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨hu0, hv0⟩ := hcon
    have z₁ := hW₁.eqOn hE (IsEvolSol.zero (s := 0) (t := T)) fun y hy => by
      have h1 := congrArg (fun f : C(closure Ω, ℝ) => f ⟨y, hy⟩) hu0
      have h2 := congrArg (fun f : C(closure Ω, ℝ) => f ⟨y, hy⟩) hv0
      simp only [hu₀, hv₀, ContinuousMap.coe_mk, ContinuousMap.zero_apply] at h1 h2
      simp [h1, h2]
    have z₂ := hW₂.eqOn hE (IsEvolSol.zero (s := 0) (t := T)) fun y hy => by
      have h1 := congrArg (fun f : C(closure Ω, ℝ) => f ⟨y, hy⟩) hu0
      have h2 := congrArg (fun f : C(closure Ω, ℝ) => f ⟨y, hy⟩) hv0
      simp only [hu₀, hv₀, ContinuousMap.coe_mk, ContinuousMap.zero_apply] at h1 h2
      simp [h1, h2]
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hXne⟩ := hX
    have e₁ := z₁ x (subset_closure hx) t (Ioc_subset_Icc_self ht)
    have e₂ := z₂ x (subset_closure hx) t (Ioc_subset_Icc_self ht)
    simp only at e₁ e₂
    have hsq : m₁ t ^ 2 + m₂ t ^ 2 = Real.exp (-α' * t) ^ 2 := by
      simp only [hm₁, hm₂]
      have := Real.cos_sq_add_sin_sq (β' * t)
      linear_combination (Real.exp (-α' * t)) ^ 2 * this
    have hpos : 0 < m₁ t ^ 2 + m₂ t ^ 2 := by rw [hsq]; positivity
    have hu' : u (x, t) = 0 := by
      have : (m₁ t ^ 2 + m₂ t ^ 2) * u (x, t) = 0 := by
        linear_combination m₁ t * e₁ - m₂ t * e₂
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    have hv' : v (x, t) = 0 := by
      have : (m₁ t ^ 2 + m₂ t ^ 2) * v (x, t) = 0 := by
        linear_combination m₂ t * e₁ + m₁ t * e₂
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    rcases hXne with h | h
    · exact h hu'
    · exact h hv'
  -- `z ≠ r`
  have hzr : z ≠ (r : ℂ) := by
    intro hzr
    have h1 : z.im = 0 := by rw [hzr]; simp
    have h2 : z.re = r := by rw [hzr]; simp
    rw [hzim] at h1
    rw [hzre] at h2
    simp only [hm₁] at h2
    simp only [hm₂] at h1
    simp only [neg_eq_zero, mul_eq_zero, (Real.exp_pos _).ne', false_or] at h1
    rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with hc | hc
    · rw [hc, mul_one] at h2
      obtain ⟨n, hn⟩ := Real.cos_eq_one_iff _ |>.1 hc
      have hα : α' = -Real.log r / T := by
        have := congrArg Real.log h2
        rw [Real.log_exp] at this
        field_simp
        linarith
      refine hne n (Complex.ext ?_ ?_)
      · exact hα
      · change β' = 2 * Real.pi * n / T
        field_simp
        linarith
    · rw [hc] at h2
      have : Real.exp (-α' * T) * -1 < 0 := by
        have := Real.exp_pos (-α' * T); linarith
      linarith
  have hlt := hcg z u₀ v₀ hu₀L hv₀L hne0 hrelu hrelv hzr
  rw [hznorm] at hlt
  have h3 : -α' * T < Real.log (r - ε') := by
    rw [← Real.exp_lt_exp, Real.exp_log hrε]
    linarith
  have h4 : -Real.log r / T + (Real.log r - Real.log (r - ε')) / T =
      -Real.log (r - ε') / T := by
    field_simp; ring
  rw [h4, div_le_iff₀ hT]
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
