/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalStrictSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenStrictSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
import ReactionDiffusionLib.Proof.LamLou_1_1_2_ii_v2

/-!
# Classical subsolutions are generalized subsolutions (Lam–Lou, Remark 1.1.2(2))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
1.1.2(2) (p. 5): each of `u_t + L u ≤ f(x, t, u, Du)` in `Ω_T`, `u_t + L u < f(x, t, u, Du)` in
`Ω_T` and `B u ≤ 0` in `SΩ_T`, when it holds in the classical sense, also holds in the
generalized sense.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_2_ii_v2`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.1.1 and Remark 1.1.2, pp. 4–5.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.1.2(2)** (p. 5). Three implications: classical `u_t + L u ≤ f` in `Ω_T` ⇒
generalized; classical `u_t + L u < f` ⇒ generalized (Remark 1.1.2(1)); classical `B u ≤ 0` on
`SΩ_T` ⇒ generalized. The third implication assumes in addition that `u` is of class
`C^{2,1}` up to `SΩ_T` (local `C^{2,1}` representatives on neighbourhoods in `Ω̄_T` of the
points of `SΩ_T`); with only `u ∈ C^{1,0}(Ω̄_T)` it fails (for example,
`u(x, t) = −|t − t_0|^{1/2}` satisfies `B u = 0` classically for `p^0 = 0` but has no `C^{2,1}`
function touching it from below at `(x_0, t_0) ∈ SΩ_T`). `Ω` is open (`hΩ`), as for the
domain `Ω` of §1.1. -/
theorem lamlou_rem_1_1_2_ii_v2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} :
    (IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) a b c f u →
      IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c f u) ∧
    (IsParabolicClassicalStrictSubsolution (Ω ×ˢ Ioc 0 T) a b c f u →
      IsParabolicGenStrictSubsolution (Ω ×ˢ Ioc 0 T) a b c f u) ∧
    ((∀ X₀ ∈ (frontier Ω ×ˢ Ioc 0 T), ∃ V : Set (EuclideanSpace ℝ (Fin N) × ℝ), X₀ ∈ V ∧
        ∃ θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsC21On V θ ∧
          Set.EqOn θ u (V ∩ (closure Ω ×ˢ Icc 0 T))) →
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u →
      IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
        (fun _ => 0) u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_1_2_ii_v2 hΩ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
