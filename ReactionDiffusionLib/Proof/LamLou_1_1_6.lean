/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import Mathlib.Topology.Order.LocalExtr
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.LocalMax

/-!
# Provider of Lam–Lou, Lemma 1.1.6

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_lem_1_1_6`. Exports
`ReactionDiffusionLib.Proof.lamlou_lem_1_1_6` with exactly the type of that statement.

Proof: at a local maximum `X₀ ∈ Ω_T` of `u` on `Ω_T`, a touching function `θ` from below has a
parabolic local maximum (`Ω` open, so `Ω_T` is a parabolic neighbourhood of `X₀`). There
`Dθ = 0`, `aⁱʲDᵢⱼθ ≤ 0` and `θ_t ≥ 0` (one-sided at `t = T`), so
`0 ≥ θ_t + Lθ ≥ −c θ(X₀) = −c u(X₀) > 0`
(`Internal.Ch01Gen.neg_mul_le_parabolicOp_of_isLocalMaxOn_past`).

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Lemma 1.1.6, p. 6.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen

/-- **Lam–Lou, Lemma 1.1.6** (provider): with `c < 0`, a generalized subsolution of
`u_t + L u ≤ 0` has no positive local maximum in `Ω_T`. -/
theorem lamlou_lem_1_1_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (_hΩc : IsConnected Ω) {T : ℝ} (_hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (_ha : ContinuousOn a (Ω ×ˢ Ioc 0 T)) (_hb : ContinuousOn b (Ω ×ˢ Ioc 0 T))
    (_hc : ContinuousOn c (Ω ×ˢ Ioc 0 T))
    (hell : ∀ X ∈ (Ω ×ˢ Ioc 0 T), ∀ ξ : EuclideanSpace ℝ (Fin N), ξ ≠ 0 →
      0 < ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hneg : ∀ X ∈ (Ω ×ˢ Ioc 0 T), c X < 0) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (_hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u) :
    ¬ ∃ X₀ ∈ (Ω ×ˢ Ioc 0 T), IsLocalMaxOn u (Ω ×ˢ Ioc 0 T) X₀ ∧ 0 < u X₀ := by
  rintro ⟨X₀, hX₀, hmax, hpos⟩
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := hu X₀ hX₀
  have hθmax := isLocalMaxOn_past_of_touch (IsC21On.isOpen hθ) hX₀V hle heq hmax
    (prod_Ioc_mem_nhdsWithin_past hΩ hX₀)
  have hA : ∀ ξ : EuclideanSpace ℝ (Fin N), 0 ≤ ∑ i, ∑ j, a X₀ i j * ξ i * ξ j := fun ξ => by
    by_cases hξ : ξ = 0
    · simp [hξ]
    · exact (hell X₀ hX₀ ξ hξ).le
  have key := neg_mul_le_parabolicOp_of_isLocalMaxOn_past (b := b) (c := c) hθ hX₀V hA hθmax
  have hcθ : c X₀ * θ X₀ < 0 := mul_neg_of_neg_of_pos (hneg X₀ hX₀) (heq ▸ hpos)
  have : parabolicOp a b c θ X₀ ≤ 0 := hineq
  linarith

end ReactionDiffusionLib.Proof

end
