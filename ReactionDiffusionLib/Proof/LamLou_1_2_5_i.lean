/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm125Pos
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Thm125Zero

/-!
# Provider of Lam–Lou, Theorem 1.2.5, (1.17)

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_5_i`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_1_2_5_i` with exactly the type of that statement.

Proof: for `N = 0`, `Internal.Ch01KS.lamlou_thm_1_2_5_i_zero` (a one-dimensional estimate for
`W^{1,1}` solutions of `φ' = c φ`, with time reversed). For `N ≥ 1`,
`Internal.Ch01KS.lamlou_thm_1_2_5_i_pos`: the Krylov–Safonov local forward Harnack inequality
(Chen, Ch. 7, §3: positivity from a large density, expansion of positivity, the parabolic
ink-spots covering vendored from PaperLib, and the local maximum principle), chained along a
compact set containing `K`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.5, (1.17), p. 11.
* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, §3.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01KS

/-- **Lam–Lou, Theorem 1.2.5, (1.17)** (p. 11), the interior Harnack inequality. -/
theorem lamlou_thm_1_2_5_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicSetting Ω T a b c) (K : Set (EuclideanSpace ℝ (Fin N))) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T → δ ≤ s → δ ≤ t - s →
        ∀ x ∈ K, ∀ y ∈ K, u (x, s) ≤ C₁ * u (y, t) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact lamlou_thm_1_2_5_i_zero hN hset K hK hKΩ δ hδ
  · exact lamlou_thm_1_2_5_i_pos hN hset K hK hKΩ δ hδ

end ReactionDiffusionLib.Proof

end
