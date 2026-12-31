/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Translate
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.PosHyp
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPos

/-!
# Reduction of Lam–Lou, Theorem 2.1.1, to a positive eigenpair and the gap (internal)

`principal_of_eigenpair`: under the hypotheses of Lam–Lou, Theorem 2.1.1, with `N ≥ 1`, a
periodic eigenfunction `φ₁ > 0` on `Ω̄_T` for `λ₁ ∈ ℝ` together with the uniform gap (item 2)
gives `IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 λ₁`: items 1 (geometric and
algebraic simplicity) and 4 follow from `Items.lean`, with the class hypotheses supplied by
`exists_evolSetting` (maximum principle) and `exists_posHyp` (strong positivity).
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Reduction to a positive eigenpair and the gap** (see the module docstring). -/
theorem principal_of_eigenpair (hN : 0 < N) (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    {lam1 : ℝ} {φ1 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ1 : IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ1 (fun X => lam1 * φ1 X))
    (hφ1pos : ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 < φ1 X)
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsPeriodicParabolicEigenvalue Ω T a b c p p0 μ →
      (∀ n : ℤ, μ ≠ ⟨lam1, 2 * Real.pi * n / T⟩) → lam1 + δ ≤ μ.re) :
    IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 lam1 := by
  obtain ⟨κ, K, δ, θ, lam, Λ, k, β, γ, -, -, heq, hS⟩ := exists_evolSetting hN hset hper hpper hp
  have hT := hset.1.2.1
  have S := hS ((N : ℝ) + 3) T (by linarith) hT
  have H := S.evol
  obtain ⟨lam0, Λ', κ', ω, hlam0, hκ', hω, hell, hbd, ham, hbm, hcm, hobl, hmod⟩ :=
    exists_posHyp hN hset hper hpper hp heq
  have hΩs := hset.1.1
  have hK := setting_isCompact_closure hset
  have hne : (closure Ω).Nonempty :=
    (isSmoothConnectedDomain_iff.mp hΩs).2.nonempty.mono subset_closure
  have hpos : ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      IsEvolSol Ω (symmT a) b (ptOf β) c (p0Of γ) 0 T u →
      (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) → (∃ x ∈ closure Ω, u (x, 0) ≠ 0) →
      ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < u (x, t) := fun u hu h0 hne0 =>
    IsEvolSol.pos hΩs hT hlam0 hκ' ω hω hell hbd ham hbm hcm hobl hmod hu h0 hne0
  refine ⟨φ1, hφ1, hφ1pos, fun φ hφ => ?_, ?_, hgap, fun μ φ hφ hnn hnt => ?_⟩
  · exact geom_simple hT hK hne heq H hpos hφ1 hφ1pos hφ
  · exact alg_simple hT hK hne heq H hφ1 hφ1pos
  · exact eq_of_nonneg hT hK hne heq H hpos hφ1 hφ1pos hφ hnn hnt

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
