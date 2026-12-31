/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Compact maps on a subset (Lam–Lou, Appendices A–C)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022. The book
uses "compact map" without a numbered definition (e.g. (S4), p. 274: "There exists a compact
map `f : C → C`"; (S5), p. 274: "`S : C → C` is compact") and lists continuity separately ("a
compact, continuous map", Corollary B.4.4, p. 262); a subset `S` of a Banach space
is precompact if its closure is compact (footnote 2, p. 261).

## Main definitions

* `ReactionDiffusionLib.LamLou.IsCompactMapOn`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Compact map** (Lam–Lou, Appendices A–C; no numbered definition). A map `f : C → X` is
compact if it sends bounded subsets of `C` to precompact sets ("precompact if the closure of
`S` is compact", footnote 2, p. 261). Continuity is not included: the book states it
separately ("a compact, continuous map", Corollary B.4.4, p. 262).

Encoding. `f : X → X`; only its values on `C` are used. -/
def IsCompactMapOn {X : Type*} [TopologicalSpace X] [Bornology X] (C : Set X) (f : X → X) :
    Prop :=
  ∀ B ⊆ C, Bornology.IsBounded B → IsCompact (closure (f '' B))
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
