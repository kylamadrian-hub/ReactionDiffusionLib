/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousOn

/-!
# Classical `C^{1,2}` regularity of a function of `(t, x)` on a subset of `ℝ × ℝ`

The class `C¹((0,+∞), C²(ℝ))` of L. Girardin, K.-Y. Lam, *Invasion of open space by two
competitors*, Proc. London Math. Soc. 2019 (arXiv:1803.00454v5), Definition 2.1 (p. 11), read as the
classical class: `w`, `∂ₜw`, `∂ₓw`, `∂ₓₓw` exist and are continuous on `Q`.

## Main definitions

* `ReactionDiffusionLib.Competition.IsC12On`
-/

@[expose] public section

namespace ReactionDiffusionLib.Competition

/-- **Classical `C^{1,2}` regularity on `Q`** (used for open `Q ⊆ ℝ × ℝ`; time first): at every
`(t, x) ∈ Q` the partial derivatives `∂ₜw`, `∂ₓw`, `∂ₓₓw` exist (`deriv` paired with
differentiability), and `w`, `∂ₜw`, `∂ₓw`, `∂ₓₓw` are continuous on `Q`. -/
def IsC12On (w : ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ Q, DifferentiableAt ℝ (fun s => w s p.2) p.1 ∧ DifferentiableAt ℝ (w p.1) p.2 ∧
      DifferentiableAt ℝ (deriv (w p.1)) p.2) ∧
    ContinuousOn (Function.uncurry w) Q ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => w s p.2) p.1) Q ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (w p.1) p.2) Q ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (w p.1)) p.2) Q

end ReactionDiffusionLib.Competition

end
