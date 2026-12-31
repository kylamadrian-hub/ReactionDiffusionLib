/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicNeumannAdmissible
public import ReactionDiffusionLib.LamLou.Ch02.FrequencyFunctional
import ReactionDiffusionLib.Proof.LamLou_2_2_14

/-!
# Lemma 2.2.14 (Lam–Lou, p. 46)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.14
(p. 46): for every `ζ ∈ 𝕊_+`, (2.27) `J_τ(u_τ) − J_τ(ζ) = ∫_C u_τ v_τ |∇ log(ζ/u_τ)|^2` holds.
Here `u_τ` is "a positive eigenfunction associated with `λ(τ)`" of (2.24), `v_τ` a positive
eigenfunction of (2.25) for `λ(τ)`, normalized by `∫_C u_τ^2 = ∫_C u_τ v_τ = 1`,
`C = Ω × [0, 1]`, and `u_τ, v_τ ∈ 𝕊_+` for every `τ > 0` (pp. 45–46).

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_lem_2_2_14`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 2.2.14, p.
  46.
-/

public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory Filter Topology TauCeti.PDE
open scoped NNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Lemma 2.2.14** (p. 46). In the book: for every `ζ ∈ 𝕊_+`, (2.27)
`J_τ(u_τ) − J_τ(ζ) = ∫_C u_τ v_τ |∇ log(ζ/u_τ)|^2` holds. Here `u_τ` is "a positive
eigenfunction associated with `λ(τ)`" of (2.24), `v_τ` a positive eigenfunction of (2.25) for
`λ(τ)`, normalized by `∫_C u_τ^2 = ∫_C u_τ v_τ = 1`, `C = Ω × [0, 1]`, and `u_τ, v_τ ∈ 𝕊_+`
for every `τ > 0` (pp. 45–46).

Encoding.
* Problem (2.4) (p. 36): `Ω` a bounded domain with smooth boundary (`IsSmoothConnectedDomain`, the
  standing assumption of Chapter 1); `c` Hölder continuous on `Ω̄ × ℝ` with some exponent `α ∈ (0,
  1)` (product metric; equivalent to parabolic Hölder continuity for a bounded periodic function),
  `1`-periodic in `t`.
* `τ > 0`; `u = u_τ`, `v = v_τ` in `𝕊_+` (`IsPeriodicNeumannAdmissible`), with `L_τ u = λ u` and
  `L_τ^* v = λ v` at every point of `Ω × (0, 1)` for one real `λ` (`L_τ = frequencyOp τ c`, `L_τ^* =
  frequencyOp (−τ) c`). Positive eigenfunctions of (2.24), (2.25) for a common `λ` force `λ = λ(τ)`;
  the normalization `∫ u^2 = ∫ u v = 1` is not assumed (both sides of (2.27) are linear in the
  product `u v`).
* `J_τ` is `frequencyFunctional Ω τ c u v`. No integrability hypothesis:
  with the Lipschitz gradient in `𝕊_+` the integrands of `J_τ(u)`, `J_τ(ζ)` and of the right side
  are continuous and bounded on `Ω × (0, 1)`, so all three integrals are genuine ("`J_τ` is well
  defined on the cone `𝕊_+`").
* `|∇ log(ζ/u_τ)|^2` is the squared norm of the spatial gradient of `y ↦ log(ζ(y, t)/u(y, t))` (`ζ,
  u > 0`: no junk value); `∫_C` over `Ω × [0, 1]`. -/
theorem lamlou_lem_2_2_14 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {τ : ℝ} (hτ : 0 < τ) {lam : ℝ}
    {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsPeriodicNeumannAdmissible Ω u)
    (hv : IsPeriodicNeumannAdmissible Ω v)
    (hu_eq : ∀ X ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, frequencyOp τ c u X = lam * u X)
    (hv_eq : ∀ X ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, frequencyOp (-τ) c v X = lam * v X)
    {ζ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hζ : IsPeriodicNeumannAdmissible Ω ζ) :
    frequencyFunctional Ω τ c u v u - frequencyFunctional Ω τ c u v ζ =
      ∫ X in Ω ×ˢ Set.Icc (0 : ℝ) 1,
        u X * v X * ‖gradient (fun y => Real.log (ζ (y, X.2) / u (y, X.2))) X.1‖ ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_lem_2_2_14 hΩ hα hα1 hc hcper hτ hu hv hu_eq hv_eq hζ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
