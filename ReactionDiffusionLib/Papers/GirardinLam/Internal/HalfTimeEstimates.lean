/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.CutoffEntire
public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalUniformContinuity
import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.ClassicalGradientLipschitz

/-!
# Interior estimates for solutions on `(0, ∞) × ℝ` (tool)

The library estimates `classical_lipschitz`, `classical_wx_lipschitz`,
`classical_uniformContinuous` (stated for solutions defined for all times) applied to the cut-off
`ψw` of `CutoffEntire`. A solution `w` of `w_t = D w_xx + g` on `(0, ∞) × ℝ` with `|w| ≤ M`,
`|g| ≤ F` is uniformly Lipschitz in space for `t ≥ s + 1` (`halfTime_lipschitz`); if moreover `g`
and `w` are Lipschitz in space for `t ≥ s`, then so is `w_x` for `t ≥ s + 1`
(`halfTime_wx_lipschitz`); with one more level, `ψw`, `ψw_x`, `ψw_xx` are uniformly continuous
on `ℝ²` (`halfTime_uniformContinuous`).

## Main statements

* `halfTime_lipschitz`, `halfTime_wx_lipschitz`, `halfTime_uniformContinuous`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real Function ReactionDiffusionLib

variable {D M F s : ℝ} {w wt wx wxx g : ℝ → ℝ → ℝ}

/-- **Lipschitz bound in space** for `t ≥ s + 1`. -/
theorem halfTime_lipschitz (hD : 0 < D) (hs : 0 < s)
    (cw : ContinuousOn (uncurry w) (Ioi 0 ×ˢ univ))
    (cwt : ContinuousOn (uncurry wt) (Ioi 0 ×ˢ univ))
    (cwx : ContinuousOn (uncurry wx) (Ioi 0 ×ˢ univ))
    (cwxx : ContinuousOn (uncurry wxx) (Ioi 0 ×ˢ univ))
    (cg : ContinuousOn (uncurry g) (Ioi 0 ×ˢ univ))
    (hwt : ∀ τ, 0 < τ → ∀ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (w τ) (wx τ x) x)
    (hwxx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ, 0 < τ → ∀ x, |w τ x| ≤ M) (hF : ∀ τ, 0 < τ → ∀ x, |g τ x| ≤ F)
    (heq : ∀ τ, 0 < τ → ∀ x, wt τ x = D * wxx τ x + g τ x)
    (hM0 : 0 ≤ M) (hF0 : 0 ≤ F) {C : ℝ} (hC : ∀ s τ, |cutψ' s τ| ≤ C) :
    ∀ t, s + 1 ≤ t → ∀ z₁ z₂, |w t z₁ - w t z₂| ≤ (M + 2 * (F + C * M)) / √(π * D) * |z₁ - z₂| := by
  intro t ht z₁ z₂
  have key := Heat.classical_lipschitz (c := 0) (M := M) (F := F + C * M) hD
    (w := fun τ x => cutψ s τ * w τ x) (wt := fun τ x => cutψ s τ * wt τ x + cutψ' s τ * w τ x)
    (wx := fun τ x => cutψ s τ * wx τ x) (wxx := fun τ x => cutψ s τ * wxx τ x)
    (g := fun τ x => cutψ s τ * g τ x + cutψ' s τ * w τ x)
    (cutoff_continuous1 hs cw) (cutoff_continuous hs cwt cw) (cutoff_continuous1 hs cwx)
    (cutoff_continuous1 hs cwxx) (cutoff_continuous hs cg cw)
    (fun τ x => cutoff_hasDerivAt_t hs hwt τ x) (fun τ x => cutoff_hasDerivAt_x hs hwx τ x)
    (fun τ x => cutoff_hasDerivAt_x hs hwxx τ x)
    (fun τ x => cutoff_abs_le1 hM hs hM0 τ x) (fun τ x => cutoff_abs_le (hC s) hF hM hs hF0 hM0 τ x)
    (fun τ x => cutoff_eq heq hs τ x) t z₁ z₂
  simp only [cutψ_eq_one ht, one_mul] at key
  exact key

/-- **Lipschitz bound in space for `w_x`** for `t ≥ s + 1`, when `g` and `w` are Lipschitz in
space for `t ≥ s`. -/
theorem halfTime_wx_lipschitz (hD : 0 < D) (hs : 0 < s)
    (cw : ContinuousOn (uncurry w) (Ioi 0 ×ˢ univ))
    (cwt : ContinuousOn (uncurry wt) (Ioi 0 ×ˢ univ))
    (cwx : ContinuousOn (uncurry wx) (Ioi 0 ×ˢ univ))
    (cwxx : ContinuousOn (uncurry wxx) (Ioi 0 ×ˢ univ))
    (cg : ContinuousOn (uncurry g) (Ioi 0 ×ˢ univ))
    (hwt : ∀ τ, 0 < τ → ∀ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (w τ) (wx τ x) x)
    (hwxx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ, 0 < τ → ∀ x, |w τ x| ≤ M) (hF : ∀ τ, 0 < τ → ∀ x, |g τ x| ≤ F)
    (heq : ∀ τ, 0 < τ → ∀ x, wt τ x = D * wxx τ x + g τ x)
    (hM0 : 0 ≤ M) (hF0 : 0 ≤ F) {C : ℝ} (hC : ∀ s τ, |cutψ' s τ| ≤ C)
    {Lg Lw : ℝ} (hLg : 0 ≤ Lg) (hLw : 0 ≤ Lw)
    (hgL : ∀ τ, s ≤ τ → ∀ x y, |g τ x - g τ y| ≤ Lg * |x - y|)
    (hwL : ∀ τ, s ≤ τ → ∀ x y, |w τ x - w τ y| ≤ Lw * |x - y|) :
    ∀ t, s + 1 ≤ t → ∀ z₁ z₂, |wx t z₁ - wx t z₂| ≤
      ((M + 2 * (F + C * M)) / √(π * D) + 2 * (Lg + C * Lw)) / √(π * D) * |z₁ - z₂| := by
  intro t ht z₁ z₂
  have key := Heat.classical_wx_lipschitz (c := 0) (M := M) (F := F + C * M)
    (Lg := Lg + C * Lw) hD
    (w := fun τ x => cutψ s τ * w τ x) (wt := fun τ x => cutψ s τ * wt τ x + cutψ' s τ * w τ x)
    (wx := fun τ x => cutψ s τ * wx τ x) (wxx := fun τ x => cutψ s τ * wxx τ x)
    (g := fun τ x => cutψ s τ * g τ x + cutψ' s τ * w τ x)
    (cutoff_continuous1 hs cw) (cutoff_continuous hs cwt cw) (cutoff_continuous1 hs cwx)
    (cutoff_continuous1 hs cwxx) (cutoff_continuous hs cg cw)
    (fun τ x => cutoff_hasDerivAt_t hs hwt τ x) (fun τ x => cutoff_hasDerivAt_x hs hwx τ x)
    (fun τ x => cutoff_hasDerivAt_x hs hwxx τ x)
    (fun τ x => cutoff_abs_le1 hM hs hM0 τ x) (fun τ x => cutoff_abs_le (hC s) hF hM hs hF0 hM0 τ x)
    (fun τ x => cutoff_eq heq hs τ x) (fun τ x y => cutoff_lip_x (hC s) hLg hLw hgL hwL τ x y)
    t z₁ z₂
  simp only [cutψ_eq_one ht, one_mul] at key
  exact key

/-- **Uniform continuity** of `ψw`, `ψw_x`, `ψw_xx` on `ℝ²` and bounds, when `g`, `w`, `g_x`,
`w_x` are Lipschitz in space for `t ≥ s` (with `g_x` the space derivative of `g`). -/
theorem halfTime_uniformContinuous (hD : 0 < D) (hs : 0 < s) {gx : ℝ → ℝ → ℝ}
    (cw : ContinuousOn (uncurry w) (Ioi 0 ×ˢ univ))
    (cwt : ContinuousOn (uncurry wt) (Ioi 0 ×ˢ univ))
    (cwx : ContinuousOn (uncurry wx) (Ioi 0 ×ˢ univ))
    (cwxx : ContinuousOn (uncurry wxx) (Ioi 0 ×ˢ univ))
    (cg : ContinuousOn (uncurry g) (Ioi 0 ×ˢ univ))
    (hwt : ∀ τ, 0 < τ → ∀ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (w τ) (wx τ x) x)
    (hwxx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hgx : ∀ τ, 0 < τ → ∀ x, HasDerivAt (g τ) (gx τ x) x)
    (hM : ∀ τ, 0 < τ → ∀ x, |w τ x| ≤ M) (hF : ∀ τ, 0 < τ → ∀ x, |g τ x| ≤ F)
    (heq : ∀ τ, 0 < τ → ∀ x, wt τ x = D * wxx τ x + g τ x)
    (hM0 : 0 ≤ M) (hF0 : 0 ≤ F) {C : ℝ} (hC : ∀ s τ, |cutψ' s τ| ≤ C)
    {Lg Lw Lgx Lwx : ℝ} (hLg : 0 ≤ Lg) (hLw : 0 ≤ Lw) (hLgx : 0 ≤ Lgx) (hLwx : 0 ≤ Lwx)
    (hgL : ∀ τ, s ≤ τ → ∀ x y, |g τ x - g τ y| ≤ Lg * |x - y|)
    (hwL : ∀ τ, s ≤ τ → ∀ x y, |w τ x - w τ y| ≤ Lw * |x - y|)
    (hgxL : ∀ τ, s ≤ τ → ∀ x y, |gx τ x - gx τ y| ≤ Lgx * |x - y|)
    (hwxL : ∀ τ, s ≤ τ → ∀ x y, |wx τ x - wx τ y| ≤ Lwx * |x - y|) :
    UniformContinuous (uncurry fun τ x => cutψ s τ * w τ x) ∧
      UniformContinuous (uncurry fun τ x => cutψ s τ * wx τ x) ∧
      UniformContinuous (uncurry fun τ x => cutψ s τ * wxx τ x) ∧
      (∀ τ x, |cutψ s τ * wx τ x| ≤ (M + 2 * (F + C * M)) / √(π * D)) ∧
      (∀ τ x, |cutψ s τ * wxx τ x| ≤
        ((M + 2 * (F + C * M)) / √(π * D) + 2 * (Lg + C * Lw)) / √(π * D)) :=
  Heat.classical_uniformContinuous (c := 0) (M := M) (F := F + C * M)
    (Lg := Lg + C * Lw) (Lgx := Lgx + C * Lwx) hD
    (w := fun τ x => cutψ s τ * w τ x) (wt := fun τ x => cutψ s τ * wt τ x + cutψ' s τ * w τ x)
    (wx := fun τ x => cutψ s τ * wx τ x) (wxx := fun τ x => cutψ s τ * wxx τ x)
    (g := fun τ x => cutψ s τ * g τ x + cutψ' s τ * w τ x)
    (gx := fun τ x => cutψ s τ * gx τ x + cutψ' s τ * wx τ x)
    (cutoff_continuous1 hs cw) (cutoff_continuous hs cwt cw) (cutoff_continuous1 hs cwx)
    (cutoff_continuous1 hs cwxx) (cutoff_continuous hs cg cw)
    (fun τ x => cutoff_hasDerivAt_t hs hwt τ x) (fun τ x => cutoff_hasDerivAt_x hs hwx τ x)
    (fun τ x => cutoff_hasDerivAt_x hs hwxx τ x)
    (fun τ x => cutoff_abs_le1 hM hs hM0 τ x) (fun τ x => cutoff_abs_le (hC s) hF hM hs hF0 hM0 τ x)
    (fun τ x => cutoff_eq heq hs τ x) (fun τ x y => cutoff_lip_x (hC s) hLg hLw hgL hwL τ x y)
    (fun τ x => cutoff_hasDerivAt_x2 hs hgx hwx τ x)
    (fun τ x y => cutoff_lip_x (hC s) hLgx hLwx hgxL hwxL τ x y)

end GirardinLam.Internal

end
