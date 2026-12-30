/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcClass
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.TimeMul

/-!
# Time multipliers and lower bounds in the source class (internal)

* `src_timeMul`: for a smooth `m = m(t)`, `m u` is a source solution with source
  `m F + m' u` (`Ch02Eig.strongSol_timeMul` on the interior subcylinders);
* `src_ge_of_ge`: with zero-order bound `k = 0`, `u(·, s) ≥ −M` and `F ≥ −G` give
  `u ≥ −(M + G (t' − s))` on `Ω̄ × [s, t]` (`IsSrcSol.le_of_le` for `−u`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.src_timeMul`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.src_ge_of_ge`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
  ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ContDiff

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t : ℝ}

/-- **Time multipliers**: `m u` is a source solution with source `m F + m' u`. -/
theorem src_timeMul {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) :
    IsSrcSol Ω a b p c p0 s t (fun X => m X.2 * F X + deriv m X.2 * u X)
      (fun X => m X.2 * u X) := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hmc : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ => m X.2 :=
    hm.continuous.comp continuous_snd
  refine ⟨hmc.continuousOn.mul hu.cont, fun Q' h1 h2 h3 => ?_,
    ⟨fun X => m X.2 • Du X, hmc.continuousOn.smul hDc, fun X hX => ?_, fun X hX => ?_⟩⟩
  · refine strongSol_timeMul (t₁ := s) (t₂ := t) (fun X hX => ?_) hm (hu.strong Q' h1 h2 h3)
    exact ⟨mem_univ _, Ioo_subset_Icc_self (h3 (subset_closure hX)).2⟩
  · exact (hDd X hX).const_mul (m X.2)
  · have h := hBc X hX
    simp only [smul_apply, smul_eq_mul]
    linear_combination m X.2 * h

/-- **Lower bound with a source** (`k = 0`): `u(·, s) ≥ −M`, `F ≥ −G` on `Ω × (s, t)`,
`M, G ≥ 0` ⇒ `u ≥ −(M + G (t' − s))` on `Ω̄ × [s, t]`. -/
theorem src_ge_of_ge {lam Λ : ℝ} (hH : EvolHyp Ω lam Λ 0 a b p c p0)
    {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSrcSol Ω a b p c p0 s t F u) {M G : ℝ}
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hF : ∀ X ∈ Ω ×ˢ Ioo s t, -G ≤ F X)
    (h0 : ∀ x ∈ closure Ω, -M ≤ u (x, s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, -(M + G * (t' - s)) ≤ u (x, t') := by
  intro x hx t' ht'
  have h := (hu.smul (-1)).le_of_le hH hM hG (fun X hX => by linarith [hF X hX])
    (fun y hy => by linarith [h0 y hy]) x hx t' ht'
  simp only [zero_mul, Real.exp_zero, one_mul] at h
  linarith

/-- **Positivity with a nonnegative source** (`k = 0`). -/
theorem src_nonneg {lam Λ : ℝ} (hH : EvolHyp Ω lam Λ 0 a b p c p0)
    {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSrcSol Ω a b p c p0 s t F u)
    (hF : ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ F X) (h0 : ∀ x ∈ closure Ω, 0 ≤ u (x, s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, 0 ≤ u (x, t') := by
  intro x hx t' ht'
  have h := src_ge_of_ge hH hu le_rfl le_rfl (fun X hX => by simpa using hF X hX)
    (fun y hy => by simpa using h0 y hy) x hx t' ht'
  simpa using h

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
