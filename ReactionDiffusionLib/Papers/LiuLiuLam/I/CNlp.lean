/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The nonlocally pulled speed `c_nlp`

Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts I: a
geometric optics approach* (arXiv:1908.05025v2), Theorem 1.3, (4), p. 4:
"`c_nlp = √(dr) − √a + (1 − a)/(√(dr) − √a)` if `√(dr) ≤ √a + √(1 − a)`, `c_nlp = 2√(1 − a)` if
`√(dr) > √a + √(1 − a)`."

## Main definitions

* `LiuLiuLam.I.cNlp`
-/

@[expose] public section

namespace LiuLiuLam.I

/-- **`c_nlp`** ((4), p. 4): `√(dr) − √a + (1 − a)/(√(dr) − √a)` if `√(dr) ≤ √a + √(1 − a)`,
`2√(1 − a)` otherwise. Used for `dr > 1 > a`, where `√(dr) − √a > 0` (no division by zero). -/
noncomputable def cNlp (d r a : ℝ) : ℝ :=
  if Real.sqrt (d * r) ≤ Real.sqrt a + Real.sqrt (1 - a) then
    Real.sqrt (d * r) - Real.sqrt a + (1 - a) / (Real.sqrt (d * r) - Real.sqrt a)
  else 2 * Real.sqrt (1 - a)

end LiuLiuLam.I

end
