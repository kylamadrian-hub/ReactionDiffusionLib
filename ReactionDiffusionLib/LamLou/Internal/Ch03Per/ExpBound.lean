/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcClass
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ExpTransform
import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Data
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax

/-!
# Exponential bounds for source solutions (internal)

If `u` is a source solution (`IsSrcSol`) with `u(·, s) ≤ A e^{ω s}`, `c ≤ k < ω` and source
`F ≤ (ω − k) A e^{ω t}`, then `u ≤ A e^{ω t}` on `Ω̄ × [s, t]` (`IsSrcSol.le_exp`). Proof:
`w = e^{−ω t} u − A` is a strong subsolution with zero-order coefficient `c − ω ≤ 0` and right
side `e^{−ω t} F + (c − ω) A ≤ 0`, with `B w = −p⁰ A ≤ 0`; the weak maximum principle
`wmp_source` gives `w ≤ 0`.

This is the contraction estimate of the Picard iteration for the cooperative system: a source
bounded by `G e^{ω t}` produces a zero-initial solution bounded by `G e^{ω t} / (ω − k)`
(`IsSrcSol.abs_le_exp`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSrcSol.le_exp`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSrcSol.abs_le_exp`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch01Huska
open scoped RealInnerProductSpace

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t lam Λ k : ℝ}

/-- The subsolution step: `e^{−ω t} u − A` is a strong subsolution with zero-order coefficient
`c − ω` and right side `0`, if `u` is a subsolution with right side `f` and
`e^{−ω t} f + (c − ω) A ≤ 0` a.e. on `Q ⊆ ℝ^N × [s, t]`. -/
theorem subsol_exp_sub {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hQ : IsOpen Q)
    (hQb : Bornology.IsBounded Q) (hQT : Q ⊆ univ ×ˢ Icc s t) (ω A : ℝ)
    {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsub : LamLou.IsParabolicStrongSubsolution q Q a b c f u)
    (hf : ∀ᵐ X ∂(volume.restrict Q), Real.exp (-ω * X.2) * f X + (c X - ω) * A ≤ 0) :
    LamLou.IsParabolicStrongSubsolution q Q a b (fun X => c X - ω) (fun _ => 0)
      (fun X => Real.exp (-ω * X.2) * u X - (A + 0 * (X.2 - s))) := by
  obtain ⟨vt, vx, vxx, hW, hineq⟩ := Ch01KS.IsParabolicStrongSubsolution.exp_mul hQT ω hsub
  have hG := Ch01KS.isW21pSobolev_const_mul (-1) (isW21pSobolev_time_affine (p := q) hQ hQb A 0 s)
  refine ⟨fun X => vt X + -1 * 0, fun i X => vx i X + -1 * 0, fun i j X => vxx i j X + -1 * 0,
    ?_, ?_⟩
  · have h := isW21pSobolev_add hW hG
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  · filter_upwards [hineq, hf] with X hX hfX
    simp only [mul_zero, add_zero, zero_mul] at hX ⊢
    nlinarith

/-- `CoeffBdOn` for the shifted zero-order coefficient `c − ω`. -/
theorem CoeffBdOn.sub_const {S : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (h : CoeffBdOn S lam Λ a b c) (ω : ℝ) :
    CoeffBdOn S lam (Λ + |ω|) a b (fun X => c X - ω) := by
  refine ⟨h.hell, fun X hX => ?_, h.ham, h.hbm⟩
  obtain ⟨h1, h2, h3⟩ := h.hbd X hX
  have hω := abs_nonneg ω
  refine ⟨fun i j => (h1 i j).trans (by linarith), h2.trans (by linarith), ?_⟩
  calc |c X - ω| ≤ |c X| + |ω| := abs_sub _ _
    _ ≤ Λ + |ω| := by linarith

namespace IsSrcSol

/-- **Exponential upper bound.** See the module docstring. -/
theorem le_exp (hH : EvolHyp Ω lam Λ k a b p c p0) {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) {A ω : ℝ} (hA : 0 ≤ A) (hω : k < ω)
    (hF : ∀ X ∈ Ω ×ˢ Ioo s t, F X ≤ (ω - k) * A * Real.exp (ω * X.2))
    (h0 : ∀ x ∈ closure Ω, u (x, s) ≤ A * Real.exp (ω * s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u (x, t') ≤ A * Real.exp (ω * t') := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hΩo : IsOpen Ω := hH.hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hH.hΩ.isBounded
  set w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun X => Real.exp (-ω * X.2) * u X - (A + 0 * (X.2 - s)) with hw
  have hwc : ContinuousOn w (closure Ω ×ˢ Icc s t) := by
    have := hu.cont
    refine ((Continuous.continuousOn (by fun_prop)).mul this).sub
      (Continuous.continuousOn (by fun_prop))
  have hsub : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo s t →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b (fun X => c X - ω)
        (fun _ => 0) w := by
    intro Q' h1 h2 h3
    have hQ'Ω : Q' ⊆ Ω ×ˢ Ioo s t := subset_closure.trans h3
    refine subsol_exp_sub h1 (h2.isBounded.subset subset_closure)
      (fun X hX => ⟨mem_univ _, Ioo_subset_Icc_self (hQ'Ω hX).2⟩) ω A
      (Ch01Harnack.strongSol_sub (hu.strong Q' h1 h2 h3)) ?_
    refine (ae_restrict_mem h1.measurableSet).mono fun X hX => ?_
    have hX' := hQ'Ω hX
    have hck := hH.hck X ⟨hX'.1, mem_univ _⟩
    have hFX := hF X hX'
    have he := Real.exp_pos (-ω * X.2)
    have hee : Real.exp (-ω * X.2) * Real.exp (ω * X.2) = 1 := by
      rw [← Real.exp_add]; simp
    have h1' : Real.exp (-ω * X.2) * F X ≤ (ω - k) * A := by
      calc Real.exp (-ω * X.2) * F X ≤ Real.exp (-ω * X.2) * ((ω - k) * A *
            Real.exp (ω * X.2)) := mul_le_mul_of_nonneg_left hFX he.le
        _ = (ω - k) * A := by rw [mul_comm, mul_assoc, mul_comm (Real.exp _), hee, mul_one]
    nlinarith
  have hDc' : ContinuousOn (fun X => Real.exp (-ω * X.2) • Du X) (closure Ω ×ˢ Ioc s t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).smul hDc
  have hDd' : ∀ X ∈ Ω ×ˢ Ioc s t,
      HasFDerivAt (fun y => w (y, X.2)) (Real.exp (-ω * X.2) • Du X) X.1 := by
    intro X hX
    have := ((hDd X hX).const_smul (Real.exp (-ω * X.2))).sub_const (A + 0 * (X.2 - s))
    simpa [hw, smul_eq_mul] using this
  have hBc' : ∀ X ∈ frontier Ω ×ˢ Ioc s t,
      (Real.exp (-ω * X.2) • Du X) (p X) + p0 X * w X ≤ 0 := by
    intro X hX
    have h1 := hBc X hX
    have hp0 := (hH.hobl X ⟨hX.1, mem_univ _⟩).2
    simp only [smul_apply, smul_eq_mul, hw, zero_mul, add_zero]
    have : Real.exp (-ω * X.2) * (Du X) (p X) + p0 X * (Real.exp (-ω * X.2) * u X - A) =
        Real.exp (-ω * X.2) * ((Du X) (p X) + p0 X * u X) - p0 X * A := by ring
    rw [this, h1, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hp0 hA
  have hco := CoeffBdOn.sub_const
    (hH.hco.mono (prod_mono subset_rfl (subset_univ (Ioo s t)))) ω
  have h := wmp_source (k := 0) (F := 0) (M := 0) (f := fun _ => 0) hH.hN hH.hΩ hH.hlam hco
    le_rfl (fun X hX => by have := hH.hck X ⟨hX.1, mem_univ _⟩; linarith) hwc hsub le_rfl
    (ae_of_all _ fun _ => le_rfl) hDc' hDd' hBc'
    (fun X hX => by
      refine ⟨(hH.hobl X ⟨hX.1, mem_univ _⟩).1, (hH.hobl X ⟨hX.1, mem_univ _⟩).2⟩) le_rfl
    (fun x hx => by
      have h0x := h0 x hx
      have he := Real.exp_pos (-ω * s)
      have hee : Real.exp (-ω * s) * Real.exp (ω * s) = 1 := by
        rw [← Real.exp_add]; simp
      simp only [hw, zero_mul, add_zero, sub_nonpos]
      calc Real.exp (-ω * s) * u (x, s) ≤ Real.exp (-ω * s) * (A * Real.exp (ω * s)) :=
            mul_le_mul_of_nonneg_left h0x he.le
        _ = A := by rw [mul_comm A, ← mul_assoc, hee, one_mul])
  intro x hx t' ht'
  have hx' := h x hx t' ht'
  simp only [zero_mul, Real.exp_zero, add_zero, mul_zero, hw, sub_nonpos] at hx'
  have he := Real.exp_pos (ω * t')
  have hee : Real.exp (ω * t') * Real.exp (-ω * t') = 1 := by
    rw [← Real.exp_add]; simp
  calc u (x, t') = Real.exp (ω * t') * (Real.exp (-ω * t') * u (x, t')) := by
        rw [← mul_assoc, hee, one_mul]
    _ ≤ Real.exp (ω * t') * A := mul_le_mul_of_nonneg_left hx' he.le
    _ = A * Real.exp (ω * t') := mul_comm _ _

/-- **Exponential sup bound for zero-initial source solutions**: `u(·, s) = 0`,
`|F| ≤ G e^{ω t}` on `Ω × (s, t)`, `c ≤ k < ω` ⇒ `|u| ≤ G / (ω − k) · e^{ω t}`. -/
theorem abs_le_exp (hH : EvolHyp Ω lam Λ k a b p c p0) {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) {G ω : ℝ} (hG : 0 ≤ G) (hω : k < ω)
    (hF : ∀ X ∈ Ω ×ˢ Ioo s t, |F X| ≤ G * Real.exp (ω * X.2))
    (h0 : ∀ x ∈ closure Ω, u (x, s) = 0) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, |u (x, t')| ≤ G / (ω - k) * Real.exp (ω * t') := by
  have hωk : 0 < ω - k := by linarith
  have hA : 0 ≤ G / (ω - k) := div_nonneg hG hωk.le
  have hc : (ω - k) * (G / (ω - k)) = G := by field_simp
  intro x hx t' ht'
  refine _root_.abs_le.2 ⟨?_, hu.le_exp hH hA hω (fun X hX => ?_) (fun y hy => ?_) x hx t' ht'⟩
  · have h := (hu.smul (-1)).le_exp hH hA hω (fun X hX => ?_) (fun y hy => ?_) x hx t' ht'
    · simp only [neg_one_mul] at h; linarith
    · rw [hc]; have := hF X hX; simp only [neg_one_mul]; linarith [(_root_.abs_le.1 this).1]
    · simp only [h0 y hy, mul_zero]; positivity
  · rw [hc]; exact (_root_.abs_le.1 (hF X hX)).2
  · rw [h0 y hy]; positivity

end IsSrcSol

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
