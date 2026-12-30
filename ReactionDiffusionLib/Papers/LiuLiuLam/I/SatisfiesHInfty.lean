/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Order.Real

/-!
# Hypothesis `(H_∞)` on the initial data

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts I: a
geometric optics approach* (arXiv:1908.05025v2), p. 2: "`(u₀, v₀) ∈ C(ℝ; [0,1])²`: (H_∞) There exist
positive constants `θ₀, x₀` such that `θ₀ ≤ u₀(x) ≤ 1` in `(−∞, 0]`, and `u₀(x) = 0` in `[x₀, ∞)`.
Also, `v₀(x)` is non-trivial and has compact support."

## Main definitions

* `LiuLiuLam.I.SatisfiesHInfty`
-/

@[expose] public section

namespace LiuLiuLam.I

/-- **Hypothesis `(H_∞)`** (p. 2): `u₀, v₀` continuous with values in `[0,1]`; there are
`θ₀ > 0`, `x₀ > 0` with `θ₀ ≤ u₀ ≤ 1` on `(−∞, 0]` and `u₀ = 0` on `[x₀, ∞)`; `v₀ ≢ 0` has
compact support. -/
def SatisfiesHInfty (u₀ v₀ : ℝ → ℝ) : Prop :=
  Continuous u₀ ∧ (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
    Continuous v₀ ∧ (∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∃ θ₀ > (0 : ℝ), ∃ x₀ > (0 : ℝ), (∀ x ≤ 0, θ₀ ≤ u₀ x ∧ u₀ x ≤ 1) ∧ ∀ x ≥ x₀, u₀ x = 0) ∧
    v₀ ≠ 0 ∧ HasCompactSupport v₀

end LiuLiuLam.I

end
