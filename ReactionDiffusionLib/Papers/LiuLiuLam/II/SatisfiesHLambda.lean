/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SimExpAtTop
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SimExpAtBot

/-!
# Hypothesis `(H_λ)` on the initial data

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
exponentially decaying initial data* (arXiv:1908.05026v3), p. 5: "(H_λ) The initial value
`(u₀, v₀) ∈ C(ℝ; [0,1])²` is strictly positive on `ℝ`, and there exist positive constants
`θ₀, λ_u, λ_v⁺, λ_v⁻` such that `u₀(x) ≥ θ₀` in `(−∞, 0]`, `u₀(x) ∼ e^{−λ_u x}` at `∞`,
`v₀(x) ∼ e^{λ_v⁻ x}` at `−∞`, and `v₀(x) ∼ e^{−λ_v⁺ x}` at `∞`."

The rates `λ_u, λ_v⁺, λ_v⁻` enter the conclusions (through `σ₁, σ₂, σ₃`), so they are parameters
of the hypothesis (they are determined by `u₀, v₀`).

## Main definitions

* `LiuLiuLam.II.SatisfiesHLambda`
-/

@[expose] public section

namespace LiuLiuLam.II

/-- **Hypothesis `(H_λ)` with rates `λ_u = lu`, `λ_v⁺ = lvp`, `λ_v⁻ = lvm`** (p. 5): `u₀, v₀`
continuous, with values in `[0,1]`, strictly positive; `lu, lvp, lvm > 0`; some `θ₀ > 0` has
`u₀ ≥ θ₀` on `(−∞, 0]`; `u₀ ∼ e^{−lu·x}` at `+∞`, `v₀ ∼ e^{lvm·x}` at `−∞`, `v₀ ∼ e^{−lvp·x}` at
`+∞`. -/
def SatisfiesHLambda (lu lvp lvm : ℝ) (u₀ v₀ : ℝ → ℝ) : Prop :=
  Continuous u₀ ∧ (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
    Continuous v₀ ∧ (∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, 0 < u₀ x ∧ 0 < v₀ x) ∧ 0 < lu ∧ 0 < lvp ∧ 0 < lvm ∧
    (∃ θ₀ > (0 : ℝ), ∀ x ≤ 0, θ₀ ≤ u₀ x) ∧
    simExpAtTop u₀ lu ∧ simExpAtBot v₀ lvm ∧ simExpAtTop v₀ lvp

end LiuLiuLam.II

end
