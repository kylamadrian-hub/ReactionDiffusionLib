/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcClass
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysMax

/-!
# Scalar comparison with a bounded linearised coefficient (internal)

Lam–Lou §2.3. For a source solution `u` (zero-order coefficient `0`, source `F`)
and a bounded function `κ` (no measurability needed), `F ≤ κ (u − r)` on `Ω × (s, t)`, `r ≥ 0`
and `u(·, s) ≤ r` give `u ≤ r` (`IsSrcSol.le_of_lin`): `w = u − r` is a strong subsolution of
`w_t − aⁱʲ D_{ij} w − bⁱ D_i w − κ w ≤ 0` with `p · D w + p⁰ w = −p⁰ r ≤ 0`, so the scalar weak
maximum principle with a source (`wmp_source`, `F = M = 0`) applies. The mirror statement
`IsSrcSol.ge_of_lin` (`r ≤ 0`) follows by `u ↦ −u`. In applications `κ` is a difference
quotient of the nonlinearity, e.g. `F(u) − F(r) = κ (u − r)` with `F(r) ≤ 0`.

`EvolHyp.weaken` lowers the ellipticity constant and raises the bound, so that two operators
can share the constants of `wmp_system`-type statements.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsSrcSol.le_of_lin`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsSrcSol.ge_of_lin`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.EvolHyp.weaken`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch01Huska
open scoped RealInnerProductSpace

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t lam Λ : ℝ}

/-- Weakening of the constants of `EvolHyp`. -/
theorem EvolHyp.weaken {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {k lam' Λ' : ℝ}
    (hH : EvolHyp Ω lam Λ k a b p c p0) (hlam' : 0 < lam') (hl : lam' ≤ lam) (hΛ : Λ ≤ Λ') :
    EvolHyp Ω lam' Λ' k a b p c p0 := by
  refine ⟨hH.hN, hH.hΩ, hlam', ⟨fun X hX ξ => ?_, fun X hX => ?_, hH.hco.ham, hH.hco.hbm⟩,
    hH.hk, hH.hck, hH.hobl⟩
  · have := hH.hco.hell X hX ξ
    have h2 : lam' * ‖ξ‖ ^ 2 ≤ lam * ‖ξ‖ ^ 2 := by gcongr
    linarith
  · obtain ⟨h1, h2, h3⟩ := hH.hco.hbd X hX
    exact ⟨fun i j => (h1 i j).trans hΛ, h2.trans hΛ, h3.trans hΛ⟩

namespace IsSrcSol

/-- **Upper comparison with a bounded linearised coefficient.** See the module docstring. -/
theorem le_of_lin (hH : EvolHyp Ω lam Λ 0 a b p (fun _ => 0) p0)
    {F u κ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSrcSol Ω a b p (fun _ => 0) p0 s t F u)
    {M r : ℝ} (hκ : ∀ X ∈ Ω ×ˢ Ioo s t, |κ X| ≤ M)
    (hF : ∀ X ∈ Ω ×ˢ Ioo s t, F X ≤ κ X * (u X - r)) (hr : 0 ≤ r)
    (h0 : ∀ x ∈ closure Ω, u (x, s) ≤ r) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u (x, t') ≤ r := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hΩo : IsOpen Ω := hH.hΩ.isOpen
  set w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => u X - (r + 0 * (X.2 - s)) with hw
  set k : ℝ := |Λ| + |M| with hk
  have hk0 : 0 ≤ k := by positivity
  have hco : CoeffBdOn (Ω ×ˢ Ioo s t) lam k a b κ :=
    CoeffBdOn.with_c (hH.hco.mono (prod_mono subset_rfl (subset_univ _)))
      ((le_abs_self Λ).trans (by linarith [abs_nonneg M]))
      fun X hX => (hκ X hX).trans ((le_abs_self M).trans (by linarith [abs_nonneg Λ]))
  have hck : ∀ X ∈ Ω ×ˢ Ioo s t, κ X ≤ k := fun X hX =>
    (le_abs_self _).trans ((hκ X hX).trans ((le_abs_self M).trans (by linarith [abs_nonneg Λ])))
  have hwc : ContinuousOn w (closure Ω ×ˢ Icc s t) :=
    hu.cont.sub (Continuous.continuousOn (by fun_prop))
  have hsub : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo s t →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b κ (fun _ => 0) w := by
    intro Q' h1 h2 h3
    obtain ⟨ut, ux, uxx, hW, heq⟩ := hu.strong Q' h1 h2 h3
    have hQb : Bornology.IsBounded Q' := h2.isBounded.subset subset_closure
    have hm := Ch01KS.isW21pSobolev_const_mul (-1)
      (isW21pSobolev_time_affine (p := (N : ℝ) + 1) h1 hQb r 0 s)
    refine ⟨fun X => ut X + -1 * 0, fun i X => ux i X + -1 * 0,
      fun i j X => uxx i j X + -1 * 0, ?_, ?_⟩
    · have h := isW21pSobolev_add hW hm
      simpa only [neg_one_mul, ← sub_eq_add_neg] using h
    · filter_upwards [heq, ae_restrict_mem h1.measurableSet] with X hX hXQ
      have hX' : X ∈ Ω ×ˢ Ioo s t := h3 (subset_closure hXQ)
      have h4 := hF X hX'
      simp only [mul_zero, add_zero, zero_mul] at hX ⊢
      simp only [hw, zero_mul, add_zero]
      linarith
  have hDd' : ∀ X ∈ Ω ×ˢ Ioc s t, HasFDerivAt (fun y => w (y, X.2)) (Du X) X.1 := by
    intro X hX
    have := (hDd X hX).sub_const (r + 0 * (X.2 - s))
    simpa [hw] using this
  have hBc' : ∀ X ∈ frontier Ω ×ˢ Ioc s t, Du X (p X) + p0 X * w X ≤ 0 := by
    intro X hX
    have h1 := hBc X hX
    have hp0 := (hH.hobl X ⟨hX.1, mem_univ _⟩).2
    have e : Du X (p X) + p0 X * w X = (Du X (p X) + p0 X * u X) - p0 X * r := by
      simp only [hw]; ring
    rw [e, h1, zero_sub, neg_nonpos]
    positivity
  have hwle := wmp_source hH.hN hH.hΩ hH.hlam hco hk0 hck hwc hsub le_rfl
    (Eventually.of_forall fun _ => le_rfl) hDc hDd' hBc'
    (fun X hX => hH.hobl X ⟨hX.1, mem_univ _⟩) le_rfl (fun x hx => by
      simp only [hw, zero_mul, add_zero]; linarith [h0 x hx])
  intro x hx t' ht'
  have := hwle x hx t' ht'
  simp only [hw, zero_mul, add_zero, mul_zero] at this
  linarith

/-- **Lower comparison with a bounded linearised coefficient**: `κ (u − r) ≤ F`, `r ≤ 0`,
`r ≤ u(·, s)` ⇒ `r ≤ u`. -/
theorem ge_of_lin (hH : EvolHyp Ω lam Λ 0 a b p (fun _ => 0) p0)
    {F u κ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSrcSol Ω a b p (fun _ => 0) p0 s t F u)
    {M r : ℝ} (hκ : ∀ X ∈ Ω ×ˢ Ioo s t, |κ X| ≤ M)
    (hF : ∀ X ∈ Ω ×ˢ Ioo s t, κ X * (u X - r) ≤ F X) (hr : r ≤ 0)
    (h0 : ∀ x ∈ closure Ω, r ≤ u (x, s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, r ≤ u (x, t') := by
  intro x hx t' ht'
  have h := le_of_lin hH (hu.smul (-1)) hκ (r := -r) (fun X hX => by
    have := hF X hX; nlinarith) (by linarith) (fun y hy => by linarith [h0 y hy]) x hx t' ht'
  linarith

end IsSrcSol

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
