/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The auxiliary function `λ_v`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §1.1.2, p. 6 (and §4.1.1): "`λ_v : [2√(rd), +∞) → (0, √(r/d)]`,
`c ↦ (1/(2d))(c − √(c² − 4rd))`."

## Main definitions

* `GirardinLam.lambdaV`
-/

@[expose] public section

namespace GirardinLam

/-- **`λ_v(c) = (c − √(c² − 4rd))/(2d)`** (p. 6). Total function of `c`; the paper's domain is
`c ≥ 2√(rd)`, and it is used (Theorem 1.2) only there. -/
noncomputable def lambdaV (d r c : ℝ) : ℝ :=
  (c - Real.sqrt (c ^ 2 - 4 * r * d)) / (2 * d)

end GirardinLam

end
