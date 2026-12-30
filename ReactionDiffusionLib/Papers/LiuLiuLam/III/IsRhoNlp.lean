/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module
public import ReactionDiffusionLib.Viscosity.IsSpeedVISolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.CalR
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The problem (1.9) defining `ρ_nlp`

Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
species* (arXiv:1910.04217v2), Definition 1.5, p. 4: "For given
`c₁ > c₂ > 0` and `λ ∈ (0,∞]`, let `ρ_nlp : [0,∞) → [0,∞)` be the unique viscosity solution of the
following variational inequality: `min{ρ − sρ' + d₃|ρ'|² + 𝓡(s), ρ} = 0` in `(0,∞)`, `ρ(0) = 0`,
`lim_{s→∞} ρ(s)/s = λ` (1.9) […] See Definition 2.1 for the definitions of viscosity solutions. We
define the speed `s_nlp = s_nlp(c₁,c₂,λ)` as the free boundary point given by
`s_nlp = sup {s : ρ_nlp(s) = 0}`."

`ρ_nlp` is not introduced as an object (its existence and uniqueness are claims of the paper):
statements quantify over all `ρ` with `IsRhoNlp … ρ`, and Theorem C asserts that one exists.
`s_nlp` is then `sSup {s ≥ 0 | ρ(s) = 0}` (the set contains `0` and is bounded above, since
`ρ(s)/s → λ > 0`, so `sSup` is the true supremum).

## Main definitions

* `LiuLiuLam.III.IsRhoNlp`
-/

@[expose] public section

namespace LiuLiuLam.III

open Filter Topology ReactionDiffusionLib.Viscosity
open scoped ENNReal

/-- **`ρ` solves (1.9)** (Definition 1.5, p. 4) for `λ = lam ∈ (0,∞]`: `ρ ≥ 0` on `[0,∞)`, `ρ` is a
viscosity solution (Definition 2.1, `IsSpeedVISolution`) of `min{ρ − sρ' + d₃|ρ'|² + 𝓡(s), ρ} = 0`
on `(0,∞)`, `ρ(0) = 0`, and `ρ(s)/s → λ` as `s → ∞` in `[0,∞]` (`ENNReal.ofReal` is exact here, as
`ρ(s)/s ≥ 0` for `s > 0`). Values of `ρ` on `(−∞,0)` are irrelevant. -/
def IsRhoNlp (d₃ r₃ a₃₁ a₃₂ c₁ c₂ : ℝ) (lam : ℝ≥0∞) (ρ : ℝ → ℝ) : Prop :=
  (∀ s, 0 ≤ s → 0 ≤ ρ s) ∧ IsSpeedVISolution d₃ (calR r₃ a₃₁ a₃₂ c₁ c₂) (Set.Ioi 0) ρ ∧
    ρ 0 = 0 ∧ Tendsto (fun s => ENNReal.ofReal (ρ s / s)) atTop (𝓝 lam)

end LiuLiuLam.III

end
