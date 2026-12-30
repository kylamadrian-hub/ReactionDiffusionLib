/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Papers.GirardinLam.FSpeed
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Thm13

/-!
# Provider of `GirardinLam.thm1_3`

Provider of the theorem
`GirardinLam.thm1_3` (Girardin–Lam, Theorem 1.3). Exports
`ReactionDiffusionLib.Proof.GirardinLam.thm1_3` with exactly the type of that statement.

Route (differs from the paper's: no super-solution for Proposition 1.6): the data are the
sub-solution of Proposition 1.6 at `t = 0` (`(1 − a)`-wave at speed `c₂` glued to `w̲`) and
`v₀ = min(1, e^{−λ_v(c₁)x})`; the three limits come from `u ≥ u̲` and Liouville on a
left-unbounded region, from the invasion of `v` up to `c₁` and the `F_δ` super-pair, and from
the barriers (`thm1_3_core`).
-/

public section

namespace ReactionDiffusionLib.Proof.GirardinLam

open Filter Topology ReactionDiffusionLib.Competition _root_.GirardinLam
  _root_.GirardinLam.Internal

/-- **Girardin–Lam, Theorem 1.3** (p. 7), proof. -/
theorem thm1_3 {d r a b c₁ c₂ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hc₁ : 2 * Real.sqrt (r * d) < c₁) (hc₂₁ : c₂ < c₁)
    (hc₂ : ∃ c' < c₂, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hf : fSpeed a c₂ < c₁) :
    ∃ u₀ v₀ : ℝ → ℝ, Continuous u₀ ∧ Continuous v₀ ∧
      (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1 ∧ v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧ u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
      ∀ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution d r a b u₀ v₀ u v →
        (∀ ε, 0 < ε → ε < c₂ → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < (c₂ - ε) * t →
          |u t x - 1| + |v t x| ≤ η) ∧
        (∀ ε, 0 < ε → ε < (c₁ - c₂) / 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
          (c₂ + ε) * t < x → x < (c₁ - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
        (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
          |u t x| + |v t x| ≤ η) :=
  thm1_3_core hd hr ha₀ ha₁ hb hc₁ hc₂₁ hc₂ hf

end ReactionDiffusionLib.Proof.GirardinLam

end
