/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.Proof.LamLou_1_2_3

/-!
# Subequilibria and superequilibria are subsolutions and supersolutions (Lam–Lou, Remark 1.2.3)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark 1.2.3
(p. 10): for `f` independent of `t`, every classical (resp. generalized) subequilibrium `θ` of
(1.13) is also a classical (resp. generalized) subsolution of (1.13); the same holds for
superequilibria and supersolutions.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_2_3`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.2.2 and Remark 1.2.3, p. 10.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.2.3** (p. 10). Coefficients independent of time and `f =
f(x, s, ξ)`; `θ(x)` is viewed as the function `(x, t) ↦ θ(x)`. Four implications: classical /
generalized subequilibrium ⇒ classical / generalized subsolution of (1.13) (`u_t + L u ≤ f` in
`Ω_T` and `B u ≤ 0` on `SΩ_T`, Definition 1.1.1(1)–(2), (5)), and the same for superequilibria. `T`
is arbitrary; only `Ω` open is used. -/
theorem lamlou_rem_1_2_3 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {θ : EuclideanSpace ℝ (Fin N) → ℝ} (T : ℝ) :
    (IsObliqueClassicalSubequilibrium Ω a b c p p0 f θ →
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) (fun X => θ X.1) ∧
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) (fun X => θ X.1)) ∧
    (IsObliqueClassicalSuperequilibrium Ω a b c p p0 f θ →
      IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) (fun X => θ X.1) ∧
      IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T)
        (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) (fun X => θ X.1)) ∧
    (IsObliqueGenSubequilibrium Ω a b c p p0 f θ →
      IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) (fun X => θ X.1) ∧
      IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T)
        (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) (fun X => θ X.1)) ∧
    (IsObliqueGenSuperequilibrium Ω a b c p p0 f θ →
      IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T)
        (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
        (fun X s q => f X.1 s q) (fun X => θ X.1) ∧
      IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T)
        (fun X => p X.1)
        (fun X => p0 X.1) (fun _ => 0) (fun X => θ X.1)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_2_3 hΩ T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
