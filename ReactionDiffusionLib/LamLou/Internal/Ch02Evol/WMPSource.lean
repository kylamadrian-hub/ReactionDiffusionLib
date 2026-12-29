/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.LocalWMP
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ExpTransform
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax

/-!
# Weak maximum principle for strong subsolutions with a bounded source (internal)

Let `Ω` be a smooth bounded domain (`N ≥ 1`). A strong subsolution `u` of
`u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u ≤ f` in `Ω × (τ, T)` (in `W^{2,1}_{N+1}` on compact
subcylinders, bounded measurable coefficients), continuous on `Ω̄ × [τ, T]` with spatial gradient
continuous on `Ω̄ × (τ, T]`, with `p · D u + p⁰ u ≤ 0` on `∂Ω × (τ, T]` (oblique, `p⁰ ≥ 0`),
`c ≤ k`, `0 ≤ k`, `f ≤ F` a.e. (`F ≥ 0`) and `u(·, τ) ≤ M` (`M ≥ 0`) satisfies
`u(x, t) ≤ e^{k (t − τ)} (M + F (t − τ))` (`wmp_source`).

Proof: `w = e^{−k t} u − e^{−k τ} (M + F (t − τ))` is a strong subsolution of the equation with
zero-order coefficient `c − k ≤ 0` and right side `0`, satisfies `B w ≤ 0` and `w(·, τ) ≤ 0`; the
local weak maximum principle `Ch01Huska.local_wmp` (with `G = ℝ^N`) gives `w ≤ 0`.

This is item MI-4 (scalar part) of the Ch. 2–3 plan: comparison with sources, used for the
cooperative-system maximum principle (`WMPSystem.lean`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.wmp_source`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01Huska ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

/-- The time-affine function `X ↦ A + B (X.2 − τ)` is in `W^{2,1}_p` of a bounded open set, with
derivatives `B`, `0`, `0`. -/
theorem isW21pSobolev_time_affine {N : ℕ} {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hQ : IsOpen Q) (hQb : Bornology.IsBounded Q) (A B τ : ℝ) :
    IsW21pSobolev p Q (fun X => ((A + B * (X.2 - τ) : ℝ) : ℂ)) (fun _ => ((B : ℝ) : ℂ))
      (fun _ _ => ((0 : ℝ) : ℂ)) (fun _ _ _ => ((0 : ℝ) : ℂ)) := by
  refine isW21pSobolev_of_classical (Fx := fun _ _ => 0) (Fxx := fun _ _ _ => 0) hQ
    hQb.isCompact_closure subset_closure (by fun_prop) continuousOn_const
    (fun _ => continuousOn_const) (fun _ _ => continuousOn_const) (fun X _ => ?_)
    (fun X _ i => ?_) (fun X _ i l => ?_)
  · unfold HasLineDerivAt
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    have h := (((hasDerivAt_id (0 : ℝ)).const_add (X.2 - τ)).const_mul B).const_add A
    convert h using 1
    · funext s; simp only [id]; ring
    · ring
  · unfold HasLineDerivAt
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    exact hasDerivAt_const _ _
  · unfold HasLineDerivAt
    exact hasDerivAt_const _ _

/-- The subsolution step: `w = e^{−k t} u − (A + B (t − τ))` is a strong subsolution with
zero-order coefficient `c − k` and right side `0` on `Q ⊆ ℝ^N × [τ, T]` (open, bounded), if
`u` is a subsolution with right side `f`, `e^{−k t} f ≤ B` a.e. and `(c − k)(A + B (t − τ)) ≤ 0`
on `Q`. -/
theorem subsol_shift {N : ℕ} {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hQ : IsOpen Q)
    (hQb : Bornology.IsBounded Q) {τ T : ℝ} (hQT : Q ⊆ univ ×ˢ Icc τ T) (k A B : ℝ)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsub : LamLou.IsParabolicStrongSubsolution q Q a b c f u)
    (hf : ∀ᵐ X ∂(volume.restrict Q), Real.exp (-k * X.2) * f X ≤ B)
    (hc : ∀ X ∈ Q, (c X - k) * (A + B * (X.2 - τ)) ≤ 0) :
    LamLou.IsParabolicStrongSubsolution q Q a b (fun X => c X - k) (fun _ => 0)
      (fun X => Real.exp (-k * X.2) * u X - (A + B * (X.2 - τ))) := by
  obtain ⟨vt, vx, vxx, hW, hineq⟩ := IsParabolicStrongSubsolution.exp_mul hQT k hsub
  have hG := isW21pSobolev_const_mul (-1) (isW21pSobolev_time_affine (p := q) hQ hQb A B τ)
  refine ⟨fun X => vt X + -1 * B, fun i X => vx i X + -1 * 0, fun i j X => vxx i j X + -1 * 0,
    ?_, ?_⟩
  · have h := isW21pSobolev_add hW hG
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  · filter_upwards [hineq, hf, ae_restrict_mem hQ.measurableSet] with X hX hfX hXQ
    have hcX := hc X hXQ
    simp only [mul_zero, add_zero] at hX ⊢
    nlinarith

/-- **Weak maximum principle with a bounded source** (oblique boundary condition, `N ≥ 1`).
A strong subsolution `u` of `u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u ≤ f` in `Ω × (τ, T)` with
`c ≤ k`, `k ≥ 0`, `f ≤ F` a.e., `F ≥ 0`, `B u ≤ 0` on `∂Ω × (τ, T]` and `u(·, τ) ≤ M`, `M ≥ 0`,
satisfies `u(x, t) ≤ e^{k (t − τ)} (M + F (t − τ))` on `Ω̄ × [τ, T]`. -/
theorem wmp_source {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain Ω) {τ T lam Λ k F M : ℝ} (hlam : 0 < lam)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (hco : CoeffBdOn (Ω ×ˢ Ioo τ T) lam Λ a b c) (hk : 0 ≤ k)
    (hck : ∀ X ∈ Ω ×ˢ Ioo τ T, c X ≤ k)
    (hu : ContinuousOn u (closure Ω ×ˢ Icc τ T))
    (hsub : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo τ T →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c f u)
    (hF : 0 ≤ F) (hf : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo τ T)), f X ≤ F)
    (hDc : ContinuousOn Du (closure Ω ×ˢ Ioc τ T))
    (hDd : ∀ X ∈ Ω ×ˢ Ioc τ T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    (hBc : ∀ X ∈ frontier Ω ×ˢ Ioc τ T, Du X (p X) + p0 X * u X ≤ 0)
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc τ T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X)
    (hM : 0 ≤ M) (h0 : ∀ x ∈ closure Ω, u (x, τ) ≤ M) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc τ T, u (x, t) ≤ Real.exp (k * (t - τ)) * (M + F * (t - τ)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (-k * τ) * M := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (-k * τ) * F := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg (Real.exp_pos _).le hM
  have hB0 : 0 ≤ B := hB ▸ mul_nonneg (Real.exp_pos _).le hF
  have hU : Ω ∩ univ = Ω := inter_univ Ω
  have hfr : frontier Ω ∩ univ = frontier Ω := inter_univ _
  have hco' : CoeffBdOn ((Ω ∩ univ) ×ˢ Ioo τ T) lam (Λ + k) a b (fun X => c X - k) := by
    rw [hU]
    refine ⟨hco.hell, fun X hX => ?_, hco.ham, hco.hbm⟩
    obtain ⟨h1, h2, h3⟩ := hco.hbd X hX
    refine ⟨fun i j => (h1 i j).trans (by linarith), h2.trans (by linarith), ?_⟩
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [hck X hX]
  have hwc : ContinuousOn (fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
      Real.exp (-k * X.2) * u X - (A + B * (X.2 - τ))) (closure (Ω ∩ univ) ×ˢ Icc τ T) := by
    rw [hU]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      hu).sub (by fun_prop)
  have hsub' : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ (Ω ∩ univ) ×ˢ Ioo τ T →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b (fun X => c X - k) (fun _ => 0)
        (fun X => Real.exp (-k * X.2) * u X - (A + B * (X.2 - τ))) := by
    intro Q' hQ' hQc hQs
    rw [hU] at hQs
    have hQ'Ω : Q' ⊆ Ω ×ˢ Ioo τ T := subset_closure.trans hQs
    refine subsol_shift hQ' (hQc.isBounded.subset subset_closure) (T := T) ?_ k A B
      (hsub Q' hQ' hQc hQs) ?_ ?_
    · exact fun X hX => ⟨mem_univ _, Ioo_subset_Icc_self (hQ'Ω hX).2⟩
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ'Ω hf,
        ae_restrict_mem hQ'.measurableSet] with X hX hXQ
      have ht : τ ≤ X.2 := (hQ'Ω hXQ).2.1.le
      have he : Real.exp (-k * X.2) ≤ Real.exp (-k * τ) :=
        Real.exp_le_exp.2 (by nlinarith)
      rw [hB]
      calc Real.exp (-k * X.2) * f X ≤ Real.exp (-k * X.2) * F :=
            mul_le_mul_of_nonneg_left hX (Real.exp_pos _).le
        _ ≤ Real.exp (-k * τ) * F := mul_le_mul_of_nonneg_right he hF
    · intro X hX
      have h1 : c X - k ≤ 0 := by linarith [hck X (hQ'Ω hX)]
      have h2 : 0 ≤ A + B * (X.2 - τ) := by
        have := (hQ'Ω hX).2.1; nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  have hDc' : ContinuousOn (fun X : EuclideanSpace ℝ (Fin N) × ℝ => Real.exp (-k * X.2) • Du X)
      (closure (Ω ∩ univ) ×ˢ Ioc τ T) := by
    rw [hU]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.smul hDc
  have hDd' : ∀ X ∈ (Ω ∩ univ) ×ˢ Ioc τ T, HasFDerivAt
      (fun y => Real.exp (-k * (y, X.2).2) * u (y, X.2) - (A + B * ((y, X.2).2 - τ)))
      (Real.exp (-k * X.2) • Du X) X.1 := by
    intro X hX
    rw [hU] at hX
    exact ((hDd X hX).const_mul (Real.exp (-k * X.2))).sub_const (A + B * (X.2 - τ))
  have hBc' : ∀ X ∈ (frontier Ω ∩ univ) ×ˢ Ioc τ T, (Real.exp (-k * X.2) • Du X) (p X) +
      p0 X * (Real.exp (-k * X.2) * u X - (A + B * (X.2 - τ))) ≤ 0 := by
    intro X hX
    rw [hfr] at hX
    have h1 := hBc X hX
    have h2 := (hobl X hX).2
    have h3 : 0 ≤ A + B * (X.2 - τ) := by have := hX.2.1; nlinarith
    have he := Real.exp_pos (-k * X.2)
    rw [smul_apply, smul_eq_mul]
    nlinarith
  have hobl' : ∀ X ∈ (frontier Ω ∩ univ) ×ˢ Ioc τ T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X := by
    rw [hfr]; exact hobl
  have h0' : ∀ x ∈ closure (Ω ∩ univ),
      Real.exp (-k * (x, τ).2) * u (x, τ) - (A + B * ((x, τ).2 - τ)) ≤ 0 := by
    intro x hx
    rw [hU] at hx
    simp only [sub_self, mul_zero, add_zero, hA]
    have := h0 x hx
    nlinarith [Real.exp_pos (-k * τ)]
  have key := local_wmp hN hΩ isOpen_univ hlam hco' hwc hsub' hDc' hDd' hBc' hobl' h0'
    (fun _ _ hx => absurd (mem_univ _) hx)
  intro x hx t ht
  have hw := key x (by rw [hU]; exact hx) t ht
  simp only at hw
  have e1 : Real.exp (k * t) * Real.exp (-k * t) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (k * t) * Real.exp (-k * τ) = Real.exp (k * (t - τ)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos := Real.exp_pos (k * t)
  calc u (x, t) = Real.exp (k * t) * (Real.exp (-k * t) * u (x, t)) := by
        rw [← mul_assoc, e1, one_mul]
    _ ≤ Real.exp (k * t) * (A + B * (t - τ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
    _ = Real.exp (k * (t - τ)) * (M + F * (t - τ)) := by
        rw [hA, hB, ← e2]; ring

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
