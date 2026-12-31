/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysEigfun
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysGap
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.PosHyp
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff

/-!
# Lam–Lou, Theorem 3.2.1 for `N ≥ 1` (internal)

`exists_weak_principal_of_pos`: under the hypotheses of `lamlou_thm_3_2_1` and
`N ≥ 1`, the cooperative periodic-parabolic system (3.9) has a real eigenvalue `λ₁` with a
componentwise nonnegative, nontrivial eigenfunction (strong sense of §2.1 per component) and
`λ₁ ≤ Re μ` for every eigenvalue `μ` (`SysContext.exists_sys_eigenfunction`,
`SysContext.le_re_of_eigenvalue`; strong positivity of the scalar period maps of the
components from `Ch02Eig.exists_posHyp` and `Ch02Evol.periodOp_pos`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_weak_principal_of_pos`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig

/-- **Lam–Lou, Theorem 3.2.1, for `N ≥ 1`.** -/
theorem exists_weak_principal_of_pos {N K : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, LamLou.IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l) :
    ∃ lam1 : ℝ,
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        (∃ k, ∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ k X ≠ 0) ∧
        (∀ k, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, 0 ≤ φ k X) ∧
        ∀ k, LamLou.IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k)
          (φ k) (fun X => ∑ l, C X k l * φ l X + lam1 * φ k X)) ∧
      ∀ μ : ℂ, LamLou.IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ → lam1 ≤ μ.re := by
  set k₀ : Fin K := ⟨0, hK⟩
  have hT : 0 < T := (hset k₀).1.2.1
  have hΩs := (hset k₀).1.1
  have : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp (setting_isCompact_closure (hset k₀))
  obtain ⟨x₀, hx₀⟩ : (closure Ω).Nonempty :=
    (isSmoothConnectedDomain_iff.mp hΩs).2.nonempty.mono subset_closure
  obtain ⟨X⟩ := nonempty_sysContext hN hT hset hC hper hpper hp hcoop
  have hpos : ∀ k (y : absSpace (liftSet Ω (X.β k) (X.γ k) ((N : ℝ) + 3) T)),
      (∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x) → (∃ x, (y : C(closure Ω, ℝ)) x ≠ 0) →
      ∀ x, 0 < periodOp (X.hS k _ T SysContext.hq₀ X.hT) y x := by
    intro k y hy hne x
    obtain ⟨lam0, Λ', κ', ω, hlam0, hκ', hω, hell, hbd, ham, hbm, hcm, hobl, hmod⟩ :=
      exists_posHyp hN (hset k) (fun x hx t => ⟨((hper x hx t).1 k).1, ((hper x hx t).1 k).2,
        rfl⟩) (hpper k) (hp k) (X.heq k)
    exact periodOp_pos (X.hS k _ T SysContext.hq₀ X.hT) hΩs hlam0 hκ' ω hω hell hbd ham hbm
      hcm hobl hmod y hy hne x
  obtain ⟨lam1, hφ, hgap⟩ := X.exists_sys_eigenfunction ⟨x₀, hx₀⟩ k₀ hpos hper hpper
  exact ⟨lam1, hφ, fun μ hμ => X.le_re_of_eigenvalue hgap μ hμ⟩

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
