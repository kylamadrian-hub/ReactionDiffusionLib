/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import ReactionDiffusionLib.LamLou.AppE.IsStableRelativeTo

/-!
# Local asymptotic stability relative to a set (Lam–Lou, Appendix E.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Corollary E.1.8 (p. 296): `E₁` and `E₂` are both "locally asymptotically stable relative to
`I`"; Theorem E.1.16 (p. 302) and Corollary E.1.18 (p. 303): "every positive fixed point is
locally asymptotically stable". The book does not define the notion; this is the standard
definition with initial data restricted to a set `D`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsLocallyAsymptoticallyStableRelativeTo`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open Filter Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Locally asymptotically stable relative to a set** (Lam–Lou, Appendix E.1: Cor. E.1.8,
p. 296, "locally asymptotically stable relative to `I`"; Thm. E.1.16, p. 302, and
Cor. E.1.18, p. 303, "every positive fixed point is locally asymptotically stable"; not defined
in the book). A point `p` is locally asymptotically stable for `S` relative to `D` if it is
stable relative to `D` and there is a `δ > 0` such that `Sⁿ(x) → p` as `n → ∞` for every
`x ∈ D` with `‖x − p‖ < δ`.

Encoding.
* "Locally asymptotically stable" is Lyapunov stable and locally attractive.
* `D = I = [E₂, E₁]_K` in Cor. E.1.8; `D = C` in Thm. E.1.16 and Cor. E.1.18 (positive fixed
  points relative to `C`). For a positive fixed point `p ∈ Int C` the choice
  `D = C` or the whole space makes no difference, nor does `D = I` (then `E₂ ≪_K p ≪_K E₁` by
  Thm. E.1.7 and (H4), so `p ∈ interior I`).
* Own ε–δ definition. It is the same notion as PaperLib's
  `Dynamics.IsDiscreteLocallyAsymptoticallyStableIn S D p` (see
  `Dynamics.isDiscreteLocallyAsymptoticallyStableIn_iff_norm`); this file does not import
  PaperLib. -/
def IsLocallyAsymptoticallyStableRelativeTo {E : Type*} [NormedAddCommGroup E] (S : E → E)
    (D : Set E) (p : E) : Prop :=
  IsStableRelativeTo S D p ∧
    ∃ δ > (0 : ℝ), ∀ x ∈ D, ‖x - p‖ < δ → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 p)
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
