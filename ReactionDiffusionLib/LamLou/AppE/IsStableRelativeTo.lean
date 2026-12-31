/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Stability of a point relative to a set (Lam–Lou, Appendix E.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Appendix E.1 uses "unstable relative to `I`"
and "locally asymptotically stable relative to `I`" (Corollary E.1.8, p. 296), where
`I = [E₂, E₁]_K`. The book does not define these notions; this is the standard Lyapunov
definition with initial data restricted to a set `D`.

## Main definitions

* `ReactionDiffusionLib.LamLou.IsStableRelativeTo`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open Filter Topology

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Stable relative to a set** (Lam–Lou, Appendix E.1, used through "unstable" and "locally
asymptotically stable relative to `I`" in Cor. E.1.8; not defined in the book. The phrase
"`E₁` is the stable fixed point relative to `I`" in the proof of Thm. E.1.15, p. 302, means "the
one attracting all positive orbits in `I`" and only motivates the name).
A point `p` is stable for the map `S` relative to `D` if for every `ε > 0` there is a `δ > 0`
such that every `x ∈ D` with `‖x − p‖ < δ` satisfies `‖Sⁿ(x) − p‖ < ε` for all `n ≥ 0`.

Encoding.
* `Sⁿ` is `S^[n]` (`n = 0` included, harmless). `D` is `I = [E₂, E₁]_K` (Cor. E.1.8) or `C`
  (Thm. E.1.16, Cor. E.1.18); only orbits starting in `D` are tested.
* Neither `p ∈ D` nor `S p = p` is part of the definition. If `p ∉ closure D` the condition holds
  vacuously; in the book's uses `p ∈ D`, and then the condition forces `S p = p`.
* Own ε–δ definition. It is the same notion as PaperLib's
  `Dynamics.IsDiscreteLyapunovStableIn S D p` (neighbourhood form; see
  `Dynamics.isDiscreteLyapunovStableIn_iff_norm`, PaperLib
  `Dynamics/DifferenceEquation/Stability.lean`); this file does not import PaperLib. -/
def IsStableRelativeTo {E : Type*} [NormedAddCommGroup E] (S : E → E) (D : Set E) (p : E) :
    Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ D, ‖x - p‖ < δ → ∀ n : ℕ, ‖S^[n] x - p‖ < ε
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
