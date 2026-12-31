/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.StrongPos22
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.Strong23
import ReactionDiffusionLib.LamLou.Internal.Ch03Per2.DimZeroStrong

/-!
# Lam–Lou, Theorem 3.2.2 and Remark 3.2.3 (internal)

* `exists_strong_principal`: the type of `lamlou_thm_3_2_2` (all `N`):
  `exists_strong_principal_of_pos` for `N ≥ 1`, `exists_strong_principal_dim_zero` for `N = 0`
  (the coupling relation is irreducible since every `c_{kℓ}`, `k ≠ ℓ`, is positive);
* `exists_irred_principal`: the type of `lamlou_rem_3_2_3` (all `N`):
  `exists_irred_principal_of_pos` for `N ≥ 1`, `exists_strong_principal_dim_zero` for `N = 0`
  (irreducibility of the matrix of suprema, `isIrred_of_pow_pos`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.exists_strong_principal`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.exists_irred_principal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open Set TauCeti.PDE

/-- **Lam–Lou, Theorem 3.2.2** (all `N`; the type of `lamlou_thm_3_2_2`). -/
theorem exists_strong_principal {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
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
    ∃ lam1 : ℝ, IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hcoop' : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l := fun k l hkl X hX => by
      obtain ⟨ε, hε, hεC⟩ := hcoop k l hkl
      exact hε.le.trans (hεC X hX)
    have hT : 0 < T := (hset ⟨0, hK⟩).1.2.1
    obtain ⟨x₀, hx₀⟩ : Ω.Nonempty :=
      (isSmoothConnectedDomain_iff.mp (hset ⟨0, hK⟩).1.1).2.nonempty
    refine exists_strong_principal_dim_zero hN hK hset hC hper hcoop' fun Z ⟨l, hl⟩ hZ => ?_
    obtain ⟨k, hk⟩ : ∃ k, k ∉ Z := by
      by_contra h
      push Not at h
      exact hZ (eq_univ_of_forall h)
    have hkl : k ≠ l := fun h => hk (h ▸ hl)
    obtain ⟨ε, hε, hεC⟩ := hcoop k l hkl
    exact ⟨k, hk, l, hl, (x₀, T), ⟨hx₀, hT, le_rfl⟩, hε.trans_le (hεC _ ⟨hx₀, hT, le_rfl⟩)⟩
  · exact exists_strong_principal_of_pos hN hK hset hC hper hpper hp hcoop

/-- **Lam–Lou, Remark 3.2.3** (all `N`; the type of `lamlou_rem_3_2_3`). -/
theorem exists_irred_principal {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ C X k l)
    (hirr : ∃ M : Matrix (Fin K) (Fin K) ℝ,
      (∀ k l, IsLUB ((fun X => C X k l) '' (Ω ×ˢ Set.Ioc 0 T)) (M k l)) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ α : ℝ, 0 < α ∧
        ∀ k l, 0 < ((α • (1 : Matrix (Fin K) (Fin K) ℝ) + M) ^ m) k l) :
    ∃ lam1 : ℝ, IsPeriodicParabolicSystemPrincipalEigenvalue Ω T a b C p p0 lam1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hT : 0 < T := (hset ⟨0, hK⟩).1.2.1
    obtain ⟨x₀, hx₀⟩ : Ω.Nonempty :=
      (isSmoothConnectedDomain_iff.mp (hset ⟨0, hK⟩).1.1).2.nonempty
    obtain ⟨M, hM, m, -, α, -, hpos⟩ := hirr
    have hMnn : ∀ k l, k ≠ l → 0 ≤ M k l := fun k l hkl =>
      (hcoop k l hkl (x₀, T) ⟨hx₀, hT, le_rfl⟩).trans
        ((hM k l).1 ⟨(x₀, T), ⟨hx₀, hT, le_rfl⟩, rfl⟩)
    have hR0 := isIrred_of_pow_pos hMnn hpos
    refine exists_strong_principal_dim_zero hN hK hset hC hper hcoop fun Z hZ hZu => ?_
    obtain ⟨k, hk, l, hl, hkl⟩ := hR0 Z hZ hZu
    exact ⟨k, hk, l, hl, exists_pos_of_isLUB_pos (hM k l) hkl⟩
  · exact exists_irred_principal_of_pos hN hK hset hC hper hpper hp hcoop hirr

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
