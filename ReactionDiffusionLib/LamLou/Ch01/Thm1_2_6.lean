/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
import ReactionDiffusionLib.Proof.LamLou_1_2_6

/-!
# Harnack principle with a constant independent of `T` (Lam–Lou, Theorem 1.2.6)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 1.2.6
(Harnack principle) (p. 12): for `c ∈ L^∞(Ω_T)` and `T ≥ δ_0` there is a constant `C`, depending
on `δ_0` (among other things) but not on `T`, such that every nonnegative strong solution
`u ∈ W^{2,1}_{N+1,loc}(Ω × (0, T)) ∩ C^{0,1}(Ω̄_T)` of `u_t + L u = 0` in `Ω × (0, T)` with
`B u = 0` on `SΩ_T` in the classical sense satisfies
`sup_{x∈Ω} u(x, t) ≤ C inf_{x∈Ω} u(x, t)` for every `t ∈ [δ_0, T]`.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_6`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.6, p. 12.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology TauCeti.PDE

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 1.2.6** (p. 12), in the uniform form of its source, J. Húska, J. Differential
Equations 226 (2006), Theorem 2.5. "Depending on `δ_0` among other things, but
independent of `T`": `C` is chosen after `δ_0`, an ellipticity constant `λ_0`, a bound `Λ` of
`|a^{ij}|`, `|b|`, `|c|` (`c ∈ L^∞`), an obliqueness constant `κ` and a modulus of continuity `ω`,
and is uniform in `T ≥ δ_0`, in the operator within these bounds, and in `u`; `Ω` is fixed. The
standing assumptions of §1.1 hold on `Ω_T` (`IsParabolicObliqueSetting`). Boundary operator (the
hypotheses give Húska's (1.7)–(1.9)): on `∂Ω × [0, T]`, `p · n ≥ κ |p|` and `|p| ≥ κ`
(uniform obliqueness, normalised), `p^0 ≤ Λ p · n` (Húska (1.9)),
and `ω` is a modulus of continuity of `p` and `p^0` (`ω(r) → 0` as `r → 0⁺`, `|p(X) − p(Y)| ≤
ω(dist(X, Y))`, the same for `p^0`). With `Ω` smooth these give Húska's cone condition (1.7)–(1.8)
(`β = −p`: in coordinates with the `x_N`-axis along `β(X_0)`, `∂Ω` is a Lipschitz graph with
constant `ω_0` depending on `κ`, and `|β'| ≤ μ_0 β_N` near `X_0` with `μ_0` as small as needed once
the radius `r_0` is small in terms of `ω`, `κ`, `Ω`) and (1.9) uniformly in `X_0` and `T`. The lower
bound `|p| ≥ κ` makes the modulus control the direction `p / |p|`: the condition `B u = 0` is
invariant under multiplying `(p, p^0)` by a positive function, so without it a modulus of `p` alone
gives no uniform control. This normalisation is without loss of generality: all other hypotheses
and the conclusion are invariant under rescaling `(p, p^0)` by a positive function, so (dividing
by `|p|`) the statement is equivalent to the form in
which `ω` is a modulus of continuity of `p / |p|` and `p^0 / |p|` (the moduli correspond up to
factors depending only on `κ`, `Λ`). Without such a condition (pointwise or merely uniform
obliqueness) the statement is not covered by the source. `C^{0,1}(Ω̄_T)` is read as `C^{1,0}(Ω̄_T)`,
the regularity under which `B u = 0` holds classically (Definition 1.1.1(2)). -/
theorem lamlou_thm_1_2_6 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (lam0 Λ κ : ℝ) (hlam0 : 0 < lam0) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, δ₀ ≤ T →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsParabolicObliqueSetting Ω T a b c p p0 →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ X ∈ frontier Ω ×ˢ Icc 0 T,
        κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
          p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)) →
      (∀ X ∈ frontier Ω ×ˢ Icc 0 T, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)) →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u →
      IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u →
      ∀ t ∈ Icc δ₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, t) ≤ C * u (y, t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_1_2_6 δ₀ hδ₀ lam0 Λ κ hlam0 hκ ω hω
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
