/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import ReactionDiffusionLib.LamLou.AppE.IsStableRelativeTo

/-!
# Instability relative to a set (Lam–Lou, Appendix E.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Corollary E.1.8 (p. 296): "Both `E₁` and `E₂` are unstable relative to `I`". The book does not
define the notion; "unstable" is read as "not stable" (Lyapunov).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsUnstableRelativeTo`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Unstable relative to a set** (Lam–Lou, Cor. E.1.8, p. 296: "Both `E₁` and `E₂` are
unstable relative to `I`"; not defined in the book). A point `p` is unstable for `S` relative
to `D` if it is not stable relative to `D`: there is an `ε > 0` such that for every `δ > 0`
some `x ∈ D` with `‖x − p‖ < δ` has `‖Sⁿ(x) − p‖ ≥ ε` for some `n`.

Encoding. The negation of `IsStableRelativeTo` (the standard Lyapunov reading). The book also
glosses the word as "repelling" / "mutually invasible" (p. 296: "the
boundary fixed point is repelling, i.e. any trajectory in `Int C` does not converge to `E₂`";
p. 297; Cor. E.2.6); that notion is not comparable with "not stable": for `S = id` every point
is stable and none is approached by another orbit, while for `S x = 2x` (`x ≥ 0`), `S x = x / 2`
(`x < 0`) on `ℝ` the point `0` is not stable, yet orbits from `x < 0` converge to it.
Corollary E.1.8 is therefore stated with "neither `E₁` nor `E₂` is locally asymptotically stable
relative to `I`", which follows from either reading (see `lamlou_cor_E_1_8`). This definition is
kept for the standard reading and for relating it to that form. -/
def IsUnstableRelativeTo {E : Type*} [NormedAddCommGroup E] (S : E → E) (D : Set E) (p : E) :
    Prop :=
  ¬ IsStableRelativeTo S D p
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
