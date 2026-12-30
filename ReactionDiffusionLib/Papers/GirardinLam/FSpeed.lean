/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The auxiliary function `f` of (1.3)

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), (1.3), p. 5: "`f : [2√(1−a), +∞) → (2√a, 2(√(1−a) + √a)]`,
`c ↦ c − √(c² − 4(1 − a)) + 2√a`."

## Main definitions

* `GirardinLam.fSpeed`
-/

@[expose] public section

namespace GirardinLam

/-- **The function `f` of (1.3)** (p. 5): `f(c) = c − √(c² − 4(1 − a)) + 2√a`. Total function of
`c`; the paper's domain is `c ≥ 2√(1 − a)` (for smaller `c` the Mathlib square root returns `0`;
every use in the theorems is at `c ≥ c_LLW ≥ 2√(1 − a)`). -/
noncomputable def fSpeed (a c : ℝ) : ℝ :=
  c - Real.sqrt (c ^ 2 - 4 * (1 - a)) + 2 * Real.sqrt a

end GirardinLam

end
