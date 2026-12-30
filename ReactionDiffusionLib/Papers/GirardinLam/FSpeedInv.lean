/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The inverse `f⁻¹` of the function `f` of (1.3)

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), p. 5: "`f⁻¹ : c̃ ↦ c̃/2 − √a + 2(1 − a)/(c̃ − 2√a)`."

## Main definitions

* `GirardinLam.fSpeedInv`
-/

@[expose] public section

namespace GirardinLam

/-- **The inverse `f⁻¹` of (1.3)** (p. 5), by the printed formula
`f⁻¹(c̃) = c̃/2 − √a + 2(1 − a)/(c̃ − 2√a)`; the paper's domain is `c̃ ∈ (2√a, 2(√(1 − a) + √a)]`
(at `c̃ = 2√a` the Lean division returns `0`; it is used only at `c̃ = 2√(rd) ≥ 2 > 2√a`). -/
noncomputable def fSpeedInv (a c : ℝ) : ℝ :=
  c / 2 - Real.sqrt a + 2 * (1 - a) / (c - 2 * Real.sqrt a)

end GirardinLam

end
