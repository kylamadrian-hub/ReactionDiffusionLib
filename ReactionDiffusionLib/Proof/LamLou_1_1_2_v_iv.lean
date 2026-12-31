/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Glue

/-!
# Provider of Lam–Lou, Remark 1.1.2(5), gluing of supersolutions with boundary inequality

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_2_v_iv`. Exports
`ReactionDiffusionLib.Proof.lamlou_rem_1_1_2_v_iv` with exactly the type of that statement.

Proof: write `A_i = O_i ∩ (Ω̄ × [0, T])`. Continuity on `Ω̄ × (0, T]` follows from the strict
inequalities on the seams (`Internal.Ch01Gen.continuousOn_glue_min`); the interior and
boundary touching properties need only `u ≷ u_i` on `A_i` (`Internal.Ch01Gen.isTouchedAbove_glue`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.2(5), gluing of supersolutions with boundary inequality, p. 5.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen

/-- **Lam–Lou, Remark 1.1.2(5), gluing of supersolutions with boundary inequality** (provider). -/
theorem lamlou_rem_1_1_2_v_iv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hA₁ : ∃ O : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen O ∧ A₁ = O ∩ (closure Ω ×ˢ Icc 0 T))
    (hA₂ : ∃ O : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen O ∧ A₂ = O ∩ (closure Ω ×ˢ Icc 0 T))
    (hcover : (closure Ω ×ˢ Icc 0 T) ⊆ A₁ ∪ A₂) {u₁ u₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (closure A₁ ∩ (closure Ω ×ˢ Ioc 0 T)))
    (hu₂_cont : ContinuousOn u₂ (closure A₂ ∩ (closure Ω ×ˢ Ioc 0 T)))
    (hu₁ : IsParabolicGenSupersolution (A₁ ∩ (Ω ×ˢ Ioc 0 T)) a b c f u₁)
    (hu₂ : IsParabolicGenSupersolution (A₂ ∩ (Ω ×ˢ Ioc 0 T)) a b c f u₂)
    (hB₁ : IsParabolicGenBoundarySupersolution (A₁ ∩ (frontier Ω ×ˢ Ioc 0 T)) A₁ p p0 g u₁)
    (hB₂ : IsParabolicGenBoundarySupersolution (A₂ ∩ (frontier Ω ×ˢ Ioc 0 T)) A₂ p p0 g u₂)
    (hb₁ : ∀ X ∈ (closure A₁ \ A₁) ∩ A₂ ∩ (closure Ω ×ˢ Ioc 0 T),
      u₂ X < u₁ X)
    (hb₂ : ∀ X ∈ A₁ ∩ (closure A₂ \ A₂) ∩ (closure Ω ×ˢ Ioc 0 T),
      u₁ X < u₂ X)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu₁₂ : ∀ X ∈ A₁ ∩ A₂, u X = min (u₁ X) (u₂ X))
    (hu₁' : ∀ X ∈ A₁ \ A₂, u X = u₁ X) (hu₂' : ∀ X ∈ A₂ \ A₁, u X = u₂ X) :
    ContinuousOn u (closure Ω ×ˢ Ioc 0 T) ∧
      IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c f u ∧
      IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
        (closure Ω ×ˢ Icc 0 T) p p0 g u := by
  obtain ⟨O₁, hO₁, rfl⟩ := hA₁
  obtain ⟨O₂, hO₂, rfl⟩ := hA₂
  have hSK : Ω ×ˢ Ioc 0 T ⊆ closure Ω ×ˢ Icc 0 T := prod_mono subset_closure Ioc_subset_Icc_self
  have hPK : closure Ω ×ˢ Ioc 0 T ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono subset_rfl Ioc_subset_Icc_self
  have hΓK : frontier Ω ×ˢ Ioc 0 T ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono frontier_subset_closure Ioc_subset_Icc_self
  refine ⟨continuousOn_glue_min hO₁ hO₂ hcover hPK hu₁_cont hu₂_cont hb₁ hb₂ hu₁₂ hu₁' hu₂',
    isTouchedAbove_glue hO₁ hO₂ hcover hSK hSK hu₁ hu₂ hu₁₂ hu₁' hu₂',
    isTouchedAbove_glue hO₁ hO₂ hcover hΓK subset_rfl ?_ ?_ hu₁₂ hu₁' hu₂'⟩
  · exact IsTouchedAbove.mono hB₁ subset_rfl inter_subset_left fun _ _ _ h => h
  · exact IsTouchedAbove.mono hB₂ subset_rfl inter_subset_left fun _ _ _ h => h

end ReactionDiffusionLib.Proof

end
