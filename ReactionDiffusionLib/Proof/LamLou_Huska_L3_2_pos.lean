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
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Pos

/-!
# Provider of strict positivity up to the boundary (modelled on Húska 2006, Lemma 3.2)

Registered in `frozen-manifest.json` as the provider of the frozen theorem
`ReactionDiffusionLib.LamLou.huska_lem_3_2_pos`; it exports
`ReactionDiffusionLib.Proof.huska_lem_3_2_pos` with exactly the type of that statement.

Proof: `u ≥ 0` by the weak maximum principle `Internal.Ch01Huska.upper_all` applied to `−u`;
then `Internal.Ch01Huska.pos_pos` for `N ≥ 1` (interior Harnack inequality, boundary point
lemma) and `Internal.Ch01Huska.zero_pos` for `N = 0` (backward ODE estimate).

## References

* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Lemma 3.2, p. 548.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Huska

/-- **Strict positivity up to the boundary** (modelled on Húska 2006, Lemma 3.2, second
part). -/
theorem huska_lem_3_2_pos {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (T lam0 Λ κ : ℝ) (hlam0 : 0 < lam0) (hκ : 0 < κ)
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
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsol : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (_hBsub : IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u)
    (hBsup : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, 0 ≤ u (x, 0)) (h0ne : ∃ x ∈ Ω, u (x, 0) ≠ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < u (x, t) := by
  obtain ⟨hΩb, -⟩ := isSmoothConnectedDomain_iff.mp hΩ
  have hco : Internal.Ch01Huska.CoeffBd Ω T lam0 Λ a b c := ⟨hell, hbd, ham, hbm, hcm⟩
  have hobl' : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X := fun X hX => by
    obtain ⟨h1, h2, h3, -⟩ := hobl X hX
    exact ⟨lt_of_lt_of_le (mul_pos hκ (hκ.trans_le h2)) h1, h3⟩
  have hck : ∀ X ∈ Ω ×ˢ Ioo 0 T, c X ≤ Λ := fun X hX => (le_abs_self _).trans (hbd X hX).2.2
  have hnn : ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u X := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have h := upper_all hΩb hlam0 hco hck hu.neg
      (fun Q' h1 h2 h3 => strongSol_neg (hsol Q' h1 h2 h3)) (boundarySub_neg hBsup) hobl'
      le_rfl (fun y hy => by have := h0 y hy; change -u (y, 0) ≤ 0; linarith) x hx t ht
    have h' : -u (x, t) ≤ Real.exp (Λ * t) * 0 := h
    simp only [mul_zero] at h'
    linarith
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    obtain ⟨x₀, hx₀, hne⟩ := h0ne
    have hΩu : Ω = univ := eq_univ_of_forall fun z => by rw [Subsingleton.elim z x₀]; exact hx₀
    subst hΩu
    intro x _ t ht
    have hx : x = 0 := Subsingleton.elim _ _
    have hx₀' : x₀ = 0 := Subsingleton.elim _ _
    subst hx hx₀'
    rw [closure_univ] at hu hnn
    have hT : 0 ≤ T := ht.1.le.trans ht.2
    exact zero_pos (fun X hX => (hbd X hX).2.2) hu hsol (fun τ hτ => hnn _ ⟨mem_univ _, hτ⟩)
      (lt_of_le_of_ne (hnn _ ⟨mem_univ _, le_rfl, hT⟩) hne.symm) t ht
  · exact pos_pos hN hΩ hlam0 hco hu hsol hBsup (fun X hX => (hobl' X hX).1) hnn h0ne

end ReactionDiffusionLib.Proof

end
