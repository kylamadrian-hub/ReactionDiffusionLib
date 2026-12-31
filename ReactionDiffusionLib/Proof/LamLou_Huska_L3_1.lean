/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Upper

/-!
# Provider of the exponential sup bound (modelled on Húska 2006, Lemma 3.1)

Provider of the theorem `ReactionDiffusionLib.LamLou.huska_lem_3_1`.
Exports `ReactionDiffusionLib.Proof.huska_lem_3_1` with exactly the type of that statement.

Proof: the one-sided bound `Internal.Ch01Huska.upper_all` (weak maximum principle for the oblique
problem: the parabolic ABP estimate at an interior maximum and the boundary point lemma at a
boundary maximum; an ODE estimate for `N = 0`) applied to `u` and to `−u`.

## References

* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Lemma 3.1, p. 548.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Huska

/-- **Exponential sup bound** (modelled on Húska 2006, Lemma 3.1). -/
theorem huska_lem_3_1 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (T lam0 Λ κ k : ℝ) (hlam0 : 0 < lam0) (hκ : 0 < κ)
    (ω : ℝ → ℝ) (_hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ)
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
        0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1))
    (_hmod : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
      ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    (hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ k)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hBsub : IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u)
    (hBsup : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u)
    (M : ℝ) (hM : ∀ x ∈ Ω, |u (x, 0)| ≤ M) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, |u (x, t)| ≤ Real.exp (k * t) * M := by
  obtain ⟨hΩb, -⟩ := isSmoothConnectedDomain_iff.mp hΩ
  have hco : Internal.Ch01Huska.CoeffBd Ω T lam0 Λ a b c := ⟨hell, hbd, ham, hbm, hcm⟩
  have hobl' : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X := fun X hX => by
    obtain ⟨h1, h2, h3, -⟩ := hobl X hX
    exact ⟨lt_of_lt_of_le (mul_pos hκ (hκ.trans_le h2)) h1, h3⟩
  intro t ht x hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have hup := upper_all hΩb hlam0 hco hck hu hsol hBsub hobl' hM0
    (fun y hy => (le_abs_self _).trans (hM y hy)) x (subset_closure hx) t ht
  have hlo := upper_all hΩb hlam0 hco hck hu.neg
    (fun Q' h1 h2 h3 => strongSol_neg (hsol Q' h1 h2 h3)) (boundarySub_neg hBsup) hobl' hM0
    (fun y hy => (neg_le_abs _).trans (hM y hy)) x (subset_closure hx) t ht
  have hlo' : -u (x, t) ≤ Real.exp (k * t) * M := hlo
  exact abs_le.mpr ⟨by linarith, hup⟩

end ReactionDiffusionLib.Proof

end
