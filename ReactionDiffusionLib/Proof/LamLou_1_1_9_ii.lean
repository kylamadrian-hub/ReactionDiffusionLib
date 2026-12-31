/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.StrongMaxZero

/-!
# Provider of Lam–Lou, Theorem 1.1.9, part 2

Provider of the theorem `ReactionDiffusionLib.LamLou.lamlou_thm_1_1_9_ii`. Exports
`ReactionDiffusionLib.Proof.lamlou_thm_1_1_9_ii` with exactly the type of that statement.

Proof (`Internal.Ch01Hopf.eq_zero_of_isParabolicObliqueSetting`): part 1 (`u ≤ 0`) by the
book's route (touching in `Ω_T`, the boundary point lemma with `β = p` on `SΩ_T`); interior zeros
propagate to `Ω × (0, t₀]` by the growth lemma and connectedness of `Ω`; a boundary zero with
`u(·, t₀) < 0` in `Ω` contradicts the boundary point lemma and `B u ≤ 0`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.1.9, pp. 8–9.
-/

public section

namespace ReactionDiffusionLib.Proof

open Set ReactionDiffusionLib.LamLou

/-- **Lam–Lou, Theorem 1.1.9, part 2** (provider). -/
theorem lamlou_thm_1_1_9_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω T a b c p p0) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) u)
    (hB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
      (fun _ => 0) u)
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ 0)
    {X₀ : EuclideanSpace ℝ (Fin N) × ℝ} (hX₀ : X₀ ∈ closure Ω ×ˢ Ioc 0 T) (hX₀0 : u X₀ = 0) :
    ∀ X ∈ closure Ω ×ˢ Ioc 0 X₀.2, u X = 0 :=
  Internal.Ch01Hopf.eq_zero_of_isParabolicObliqueSetting hset hu_cont hu hB h0 hX₀ hX₀0

end ReactionDiffusionLib.Proof

end
