/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.Proof.LamLou_3_3_4_ii

/-!
# Theorem 3.3.4, second part (Lam–Lou, p. 70)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.3.4,
second part (p. 70). In the book: let `(u_1, v_1)` be a subsolution and `(u_2, v_2)` a
supersolution of (3.22) in the generalized sense. If (3.23) `u_1(x, 0) ≤ u_2(x, 0)` and
`v_1(x, 0) ≥ v_2(x, 0)` in `Ω`, then `u_1(x, t) ≤ u_2(x, t)` and `v_1(x, t) ≥ v_2(x, t)` in
`Ω_T`. If moreover `∂_v f_1 < 0` and `∂_u f_2 < 0` in `Ω_T × [0, ∞) × [0, ∞)`, (3.23) holds and
`(u_1, v_1) ≢ (u_2, v_2)` in `Ω × {0}`, then `u_1(x, t) < u_2(x, t)` and
`v_1(x, t) > v_2(x, t)` in `Ω_T`. Here (3.22) is `u_t + ℒ_1 u = f_1(x, t, u, v)`,
`v_t + ℒ_2 v = f_2(x, t, u, v)` in `Ω_T`, `ℬ_1 u = g_1(x, t)`, `ℬ_2 v = g_2(x, t)` on `SΩ_T`,
with `u ↦ f_2(x, t, u, v)` and `v ↦ f_1(x, t, u, v)` nonincreasing.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_thm_3_3_4_ii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem 3.3.4,
  second part, p. 70; §3.1, p. 59.
-/

public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Theorem 3.3.4, second part** (p. 70). In the book: let `(u_1, v_1)` be a
subsolution and `(u_2, v_2)` a supersolution of (3.22) in the generalized sense. If (3.23)
`u_1(x, 0) ≤ u_2(x, 0)` and `v_1(x, 0) ≥ v_2(x, 0)` in `Ω`, then `u_1(x, t) ≤ u_2(x, t)` and
`v_1(x, t) ≥ v_2(x, t)` in `Ω_T`. If moreover `∂_v f_1 < 0` and `∂_u f_2 < 0` in
`Ω_T × [0, ∞) × [0, ∞)`, (3.23) holds and `(u_1, v_1) ≢ (u_2, v_2)` in `Ω × {0}`, then
`u_1(x, t) < u_2(x, t)` and `v_1(x, t) > v_2(x, t)` in `Ω_T`. Here (3.22) is
`u_t + ℒ_1 u = f_1(x, t, u, v)`, `v_t + ℒ_2 v = f_2(x, t, u, v)` in `Ω_T`, `ℬ_1 u = g_1(x, t)`,
`ℬ_2 v = g_2(x, t)` on `SΩ_T`, with `u ↦ f_2(x, t, u, v)` and `v ↦ f_1(x, t, u, v)`
nonincreasing.

Encoding.
* `K = 2`; standing setting of §3.1 for each `k` (`IsParabolicObliqueSetting`, `c = 0`).
* `f_k(x, t, u, v)` differentiable in `(u, v)` with derivative continuous on `Ω̄_T × ℝ^2` (as the
  added regularity of `lamlou_thm_3_1_5`, used through Theorem 3.1.5 and the mean-value
  coefficient (3.24)); `v ↦ f_1` and `u ↦ f_2` nonincreasing at every point of `Ω_T`.
* "Sub- and supersolutions of (3.22)" in the competitive order (the only reading under which the
  conclusion `v_1 ≥ v_2` can hold): `(u_1, v_1)` is a subsolution if `u_1` is a generalized
  subsolution of the first equation and `v_1` a generalized supersolution of the second (`ℬ_1 u_1 ≤
  g_1`, `ℬ_2 v_1 ≥ g_2`), with right-hand sides `f_k(x, t, u_1, v_1)` at the touching point; a
  supersolution has the reverse inequalities. All four functions are in `C(Ω̄_T)`; (3.23) on `Ω`
  (initial condition in the classical sense).
* `∂_v f_1 < 0`, `∂_u f_2 < 0` at every `(x, t, u, v) ∈ Ω_T × [0, ∞) × [0, ∞)` (`deriv` of the
  partial maps; differentiable by `hf₁`, `hf₂`). Added hypothesis: `u_1 ≥ 0` and `v_2 ≥ 0` in `Ω_T`
  (with the first part, all four functions then take values in `[0, ∞)`, where the strict
  monotonicity is assumed; without it the conclusion fails, e.g. for `f_1, f_2` constant on `(−∞,
  −1]` and negative constant solutions).
* "`(u_1, v_1) ≢ (u_2, v_2)` in `Ω × {0}`": `u_1(x, 0) ≠ u_2(x, 0)` or `v_1(x, 0) ≠ v_2(x, 0)` for
  some `x ∈ Ω`. -/
theorem lamlou_thm_3_3_4_ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    {f₁ f₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ → ℝ}
    (hf₁ : ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, Differentiable ℝ (fun z : ℝ × ℝ => f₁ X z.1 z.2))
    (hf₂ : ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, Differentiable ℝ (fun z : ℝ × ℝ => f₂ X z.1 z.2))
    (hf₁C : ContinuousOn
      (fun w : (EuclideanSpace ℝ (Fin N) × ℝ) × (ℝ × ℝ) =>
        fderiv ℝ (fun z : ℝ × ℝ => f₁ w.1 z.1 z.2) w.2)
      ((closure Ω ×ˢ Set.Icc 0 T) ×ˢ Set.univ))
    (hf₂C : ContinuousOn
      (fun w : (EuclideanSpace ℝ (Fin N) × ℝ) × (ℝ × ℝ) =>
        fderiv ℝ (fun z : ℝ × ℝ => f₂ w.1 z.1 z.2) w.2)
      ((closure Ω ×ˢ Set.Icc 0 T) ×ˢ Set.univ))
    (hf₁v : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ s : ℝ, Antitone (fun w => f₁ X s w))
    (hf₂u : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ w : ℝ, Antitone (fun s => f₂ X s w))
    {g₁ g₂ u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₁c : ContinuousOn u₁ (closure Ω ×ˢ Set.Icc 0 T))
    (hv₁c : ContinuousOn v₁ (closure Ω ×ˢ Set.Icc 0 T))
    (hu₂c : ContinuousOn u₂ (closure Ω ×ˢ Set.Icc 0 T))
    (hv₂c : ContinuousOn v₂ (closure Ω ×ˢ Set.Icc 0 T))
    (hu₁ : IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => f₁ X (u₁ X) (v₁ X)) u₁)
    (hv₁ : IsParabolicGenSupersolution (Ω ×ˢ Set.Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => f₂ X (u₁ X) (v₁ X)) v₁)
    (hu₁B : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 0) (p0 0) g₁ u₁)
    (hv₁B : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 1) (p0 1) g₂ v₁)
    (hu₂ : IsParabolicGenSupersolution (Ω ×ˢ Set.Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => f₁ X (u₂ X) (v₂ X)) u₂)
    (hv₂ : IsParabolicGenSubsolution (Ω ×ˢ Set.Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => f₂ X (u₂ X) (v₂ X)) v₂)
    (hu₂B : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 0) (p0 0) g₁ u₂)
    (hv₂B : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Set.Ioc 0 T)
      (closure Ω ×ˢ Set.Icc 0 T) (p 1) (p0 1) g₂ v₂)
    (h0 : ∀ x ∈ Ω, u₁ (x, 0) ≤ u₂ (x, 0) ∧ v₂ (x, 0) ≤ v₁ (x, 0))
    (hf₁v' : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ s w : ℝ, 0 ≤ s → 0 ≤ w →
      deriv (fun w' => f₁ X s w') w < 0)
    (hf₂u' : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, ∀ s w : ℝ, 0 ≤ s → 0 ≤ w →
      deriv (fun s' => f₂ X s' w) s < 0)
    (hnn : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, 0 ≤ u₁ X ∧ 0 ≤ v₂ X)
    (hne : ∃ x ∈ Ω, u₁ (x, 0) ≠ u₂ (x, 0) ∨ v₁ (x, 0) ≠ v₂ (x, 0)) :
    ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, u₁ X < u₂ X ∧ v₂ X < v₁ X :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_thm_3_3_4_ii
      hset hf₁ hf₂ hf₁C hf₂C hf₁v hf₂u hu₁c hv₁c hu₂c hv₂c hu₁ hv₁ hu₁B hv₁B hu₂ hv₂ hu₂B hv₂B h0
      hf₁v' hf₂u' hnn hne
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
