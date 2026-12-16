/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The boundary coefficient class `M_θ(K, L, H)`

Boundary-straightening argument for the variable oblique/Robin problem ("Coefficient class on Γ"): a
function `m` of `(t, y) ∈ ℝ × E` (`E` the tangential variables)
belongs to `M_θ(K, L, H)` if `|m| ≤ K`, `m` is Lipschitz in `y` with constant `L` uniformly in
`t`, and Hölder of order `θ` in `t` with constant `H` uniformly in `y`.

* `IsBoundaryCoeff θ K L H m`: the class;
* `IsBoundaryCoeff.abs_sub_le`: `|m(t, y) − m(t', y')| ≤ H|t − t'|^θ + L‖y − y'‖`;
* `IsBoundaryCoeff.continuous`: for `θ > 0` a member of the class is continuous.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The class `M_θ(K, L, H)` of boundary coefficients: `|m| ≤ K`, `L`-Lipschitz in `y`
uniformly in `t`, `θ`-Hölder in `t` with constant `H` uniformly in `y`. -/
structure IsBoundaryCoeff (θ K L H : ℝ) (m : ℝ × E → ℝ) : Prop where
  /-- `|m| ≤ K`. -/
  abs_le : ∀ q, |m q| ≤ K
  /-- Lipschitz in the tangential variable. -/
  lip : ∀ t (y y' : E), |m (t, y) - m (t, y')| ≤ L * ‖y - y'‖
  /-- Hölder in time. -/
  hol : ∀ t t' (y : E), |m (t, y) - m (t', y)| ≤ H * |t - t'| ^ θ

namespace IsBoundaryCoeff

variable {θ K L H : ℝ} {m : ℝ × E → ℝ}

theorem abs_sub_le (hm : IsBoundaryCoeff θ K L H m) (t t' : ℝ) (y y' : E) :
    |m (t, y) - m (t', y')| ≤ H * |t - t'| ^ θ + L * ‖y - y'‖ := by
  calc |m (t, y) - m (t', y')| = |(m (t, y) - m (t', y)) + (m (t', y) - m (t', y'))| := by
        ring_nf
    _ ≤ |m (t, y) - m (t', y)| + |m (t', y) - m (t', y')| := abs_add_le _ _
    _ ≤ _ := add_le_add (hm.hol t t' y) (hm.lip t' y y')

theorem nonneg_K (hm : IsBoundaryCoeff θ K L H m) [Nonempty E] : 0 ≤ K :=
  (abs_nonneg _).trans (hm.abs_le (0, Classical.arbitrary E))

theorem continuous (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) : Continuous m := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun q : ℝ × E => H * |q.1 - t₀| ^ θ + L * ‖q.2 - y₀‖) (𝓝 (t₀, y₀))
      (𝓝 0) := by
    have h1 : Continuous fun q : ℝ × E => H * |q.1 - t₀| ^ θ + L * ‖q.2 - y₀‖ := by
      fun_prop (disch := exact hθ.le)
    simpa [hθ.ne'] using h1.tendsto (t₀, y₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hb
  simpa [Real.norm_eq_abs] using hm.abs_sub_le q.1 t₀ q.2 y₀

end IsBoundaryCoeff

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
