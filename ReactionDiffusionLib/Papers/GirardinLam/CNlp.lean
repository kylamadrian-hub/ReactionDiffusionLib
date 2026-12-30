/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.FSpeedInv

/-!
# The nonlocally pulled speed `c_nlp`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Theorem 1.1(2), p. 6: "define
`c_nlp = f⁻¹(2√(rd)) = √(rd) − √a + (1 − a)/(√(rd) − √a)`."

## Main definitions

* `GirardinLam.cNlp`
-/

@[expose] public section

namespace GirardinLam

/-- **`c_nlp = f⁻¹(2√(rd))`** (Theorem 1.1(2), p. 6). The printed closed form is part of the
conclusion of `GirardinLam.thm1_1_ii`. -/
noncomputable def cNlp (d r a : ℝ) : ℝ :=
  fSpeedInv a (2 * Real.sqrt (r * d))

end GirardinLam

end
