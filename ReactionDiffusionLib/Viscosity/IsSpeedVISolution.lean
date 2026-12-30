/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.Real

/-!
# Viscosity solutions of the variational inequality `min{ρ − sρ' + d|ρ'|² + R(s), ρ} = 0`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), (2.2) and Definition 2.1, p. 11–12: "We say that a lower
semicontinuous function `ρ̂` is a viscosity super-solution of (2.2) if `ρ̂ ≥ 0`, and for all test
functions `φ ∈ C¹`, if `s₀` is a strict local minimum point of `ρ̂ − φ`, then
`ρ̂(s₀) − s₀φ'(s₀) + d̂|φ'(s₀)|² + R̂*(s₀) ≥ 0`. We say that a upper semicontinuous function
`ρ̂` is a viscosity sub-solution of (2.2) if for any test function `φ ∈ C¹`, if `s₀` is a
strict local maximum point of `ρ̂ − φ` such that `ρ̂(s₀) > 0`, then
`ρ̂(s₀) − s₀φ'(s₀) + d̂|φ'(s₀)|² + R̂_*(s₀) ≤ 0`. Finally, `ρ̂` is a viscosity solution of (2.2) if
and only if `ρ̂` is a viscosity super- and sub-solution." Here
"`R̂*(s) = limsup_{s'→s} R̂(s')` and `R̂_*(s) = liminf_{s'→s} R̂(s')`", the upper and lower
semicontinuous envelopes; "we will henceforth assume that the function `R̂(s)` is bounded and
piecewise Lipschitz continuous."

This equation in the speed variable `s = x/t` (the reduction of `min{∂ₜw + d|∂ₓw|² + R(x/t), w} = 0`
under `w = tρ(x/t)`, Lemma 2.2) is not covered by the time-measurable notions of
`ReactionDiffusionLib.Viscosity` (Calvez–Lam): it has the obstacle `ρ ≥ 0`, a discontinuous
coefficient `R` entering through its envelopes, and semicontinuous (not Lipschitz) solutions.

Encoding:
* on an open set `Ω ⊆ ℝ` (for (1.9): `Ω = (0,∞)`); semicontinuity, `ρ ≥ 0`, test points and the
  strict local extrema are taken within `Ω`;
* test functions `φ ∈ C¹(ℝ)` (equivalent to `C¹(Ω)` for interior points: local modification);
* envelopes as `limsup`/`liminf` of `R` along `𝓝 s` (the standard envelopes, the point `s` itself
  included);
* `R` is locally bounded at every point of `Ω` (first conjunct), so that the envelopes are the real
  numbers of the definition: the paper's standing assumption "we will henceforth assume that the
  function `R̂(s)` is bounded and piecewise Lipschitz continuous" (p. 11), of which only the local
  boundedness near `Ω` is needed for the definition to be meaningful.

## Main definitions

* `ReactionDiffusionLib.Viscosity.IsSpeedVISolution`
-/

@[expose] public section

namespace ReactionDiffusionLib.Viscosity

open Filter Topology

/-- **Viscosity solution of `min{ρ − sρ' + d|ρ'|² + R(s), ρ} = 0` on `Ω`**: `R` is bounded near
every point of `Ω` ("we will henceforth assume that the function `R̂(s)` is bounded …");
(super-solution) `ρ` is lower semicontinuous on `Ω`, `ρ ≥ 0` on `Ω`, and for every `φ ∈ C¹` and
every strict local minimum point `s₀ ∈ Ω` of `ρ − φ`,
`ρ(s₀) − s₀φ'(s₀) + d|φ'(s₀)|² + R*(s₀) ≥ 0`; (sub-solution) `ρ` is upper semicontinuous on `Ω`
and for every `φ ∈ C¹` and every strict local maximum point `s₀ ∈ Ω` of `ρ − φ` with `ρ(s₀) > 0`,
`ρ(s₀) − s₀φ'(s₀) + d|φ'(s₀)|² + R_*(s₀) ≤ 0`. Here `R*(s₀) = limsup_{s→s₀} R(s)`,
`R_*(s₀) = liminf_{s→s₀} R(s)`. -/
def IsSpeedVISolution (d : ℝ) (R : ℝ → ℝ) (Ω : Set ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ s₀ ∈ Ω, ∃ M : ℝ, ∀ᶠ s in 𝓝 s₀, |R s| ≤ M) ∧
    (LowerSemicontinuousOn ρ Ω ∧ (∀ s ∈ Ω, 0 ≤ ρ s) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ s₀ ∈ Ω,
        (∃ δ > (0 : ℝ), ∀ s ∈ Ω, |s - s₀| < δ → s ≠ s₀ → ρ s₀ - φ s₀ < ρ s - φ s) →
        0 ≤ ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + limsup R (𝓝 s₀)) ∧
    (UpperSemicontinuousOn ρ Ω ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ s₀ ∈ Ω,
        (∃ δ > (0 : ℝ), ∀ s ∈ Ω, |s - s₀| < δ → s ≠ s₀ → ρ s - φ s < ρ s₀ - φ s₀) →
        0 < ρ s₀ →
        ρ s₀ - s₀ * deriv φ s₀ + d * deriv φ s₀ ^ 2 + liminf R (𝓝 s₀) ≤ 0)

end ReactionDiffusionLib.Viscosity

end
