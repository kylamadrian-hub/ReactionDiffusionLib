/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysTranslate
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Principal
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Strong22
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.WeakPos
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.PosHyp
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPos

/-!
# Lam–Lou, Theorem 3.2.2 for `N ≥ 1` (internal)

* `scalarPos`: strong positivity of the class solutions of the scalar components
  (`Ch02Eig.exists_posHyp` and `Ch02Evol.IsEvolSol.pos`, via the Húska lemma);
* `exists_strong_principal_of_pos`: under the hypotheses of `lamlou_thm_3_2_2` and
  `N ≥ 1`, the system (3.9) has a principal eigenvalue
  (`IsPeriodicParabolicSystemPrincipalEigenvalue`): the eigenfunction of Theorem 3.2.1
  (`Ch03Per.exists_weak_principal_of_pos`), the strong positivity of the period map
  (`SysContext.strongPos_of_inf`) and `SysContext.principal_of_strongPos` with `n = 1`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.exists_strong_principal_of_pos`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
  ReactionDiffusionLib.LamLou.Internal.Ch03Per

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

/-- **Strong positivity of the scalar components** in the context of the system. -/
theorem scalarPos {hN : 0 < N} [CompactSpace (closure Ω)] (X : SysContext hN Ω T a b p p0 C)
    (hset : ∀ k, LamLou.IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ)) :
    ∀ k (h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsEvolSol Ω (symmT (a k)) (b k) (ptOf (X.β k)) (fun _ => 0) (p0Of (X.γ k)) 0 T h →
      (∀ x ∈ closure Ω, 0 ≤ h (x, 0)) → (∃ x ∈ closure Ω, h (x, 0) ≠ 0) →
      ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < h (x, t) := by
  intro k h hh h0 hne
  obtain ⟨lam0, Λ', κ', ω, hlam0, hκ', hω, hell, hbd, ham, hbm, hcm, hobl, hmod⟩ :=
    exists_posHyp hN (hset k) (fun x hx t => ⟨((hper x hx t).1 k).1, ((hper x hx t).1 k).2,
      rfl⟩) (hpper k) (hp k) (X.heq k)
  exact IsEvolSol.pos (hset k).1.1 X.hT hlam0 hκ' ω hω hell hbd ham hbm hcm hobl hmod hh h0 hne

/-- **Lam–Lou, Theorem 3.2.2, for `N ≥ 1`.** -/
theorem exists_strong_principal_of_pos (hN : 0 < N) (hK : 1 ≤ K)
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
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ε ≤ C X k l) :
    ∃ lam1 : ℝ, LamLou.IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 := by
  have hcoop' : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l := fun k l hkl X hX => by
    obtain ⟨ε, hε, hεC⟩ := hcoop k l hkl
    exact hε.le.trans (hεC X hX)
  obtain ⟨lam1, ⟨φ, hφne, hφnn, hφ⟩, -⟩ :=
    exists_weak_principal_of_pos hN hK hset hC hper hpper hp hcoop'
  set k₀ : Fin K := ⟨0, hK⟩
  have hT : 0 < T := (hset k₀).1.2.1
  have : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp (setting_isCompact_closure (hset k₀))
  obtain ⟨X⟩ := nonempty_sysContext hN hT hset hC hper hpper hp hcoop'
  have hsc := scalarPos X hset hper hpper hp
  exact ⟨lam1, SysContext.principal_of_strongPos X le_rfl
    (SysContext.strongPos_of_inf X hsc hcoop) hsc hφne hφnn hφ⟩

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
