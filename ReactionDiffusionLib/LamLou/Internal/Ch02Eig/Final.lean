/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Eigenpair
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Reduce
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.DimZero

/-!
# Lam–Lou, Theorem 2.1.1 (internal)

`exists_principal_of_pos`: under the hypotheses of Lam–Lou, Theorem 2.1.1, and `N ≥ 1`, the
periodic-parabolic problem (2.1) has a principal eigenvalue
(`IsPeriodicParabolicPrincipalEigenvalue`): `exists_eigenpair` (positive eigenpair and uniform
gap) and `principal_of_eigenpair` (items 1 and 4). `exists_principal`: every `N`, with
`exists_principal_dim_zero` for `N = 0`; its type is that of the statement
`ReactionDiffusionLib.LamLou.lamlou_thm_2_1_1`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Lam–Lou, Theorem 2.1.1, for `N ≥ 1`.** -/
theorem exists_principal_of_pos (hN : 0 < N) (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∃ lam1 : ℝ, IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 lam1 := by
  obtain ⟨lam1, φ1, h1, h2, hgap⟩ := exists_eigenpair hN hset hper hpper hp
  exact ⟨lam1, principal_of_eigenpair hN hset hper hpper hp h1 h2 hgap⟩

/-- **Lam–Lou, Theorem 2.1.1** (all `N`; the type of the statement `lamlou_thm_2_1_1`). -/
theorem exists_principal (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∃ lam1 : ℝ, IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 lam1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact exists_principal_dim_zero hN hset hper
  · exact exists_principal_of_pos hN hset hper hpper hp

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
