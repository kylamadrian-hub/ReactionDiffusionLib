/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import ReactionDiffusionLib.LamLou.Ch02.FrequencyOp

/-!
# The functional `J_τ` of (2.26) (Lam–Lou, p. 46)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.2.4 (p. 46):
the functional `J_τ : 𝕊_+ → ℝ` is defined by (2.26)
`J_τ(ζ) = ∫_C u_τ v_τ (L_τ ζ / ζ) dx dt` for `ζ ∈ 𝕊_+`, where `C = Ω × [0, 1]`.

## Main definitions

* `ReactionDiffusionLib.LamLou.frequencyFunctional`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.2.4, (2.26),
  p. 46.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open MeasureTheory

/-- **Lam–Lou, (2.26) (p. 46).** `J_τ(ζ) = ∫_C u v (L_τ ζ / ζ) dx dt` with `C = Ω × [0, 1]`
(Lebesgue measure on `ℝ^N × ℝ`), `u = u_τ`, `v = v_τ` and `L_τ = frequencyOp τ c`. Bochner
integral (value `0` for a non-integrable integrand). The book: "`J_τ` is well defined on the cone
`𝕊_+`": for `Ω` bounded and open, `c`, `u`, `v` continuous on `C̄` and `ζ ∈ 𝕊_+`
(`IsPeriodicNeumannAdmissible`, with its Lipschitz gradient) the integrand is continuous and
bounded on `Ω × (0, 1)`, hence integrable, so no junk value occurs. -/
noncomputable def frequencyFunctional {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (τ : ℝ) (c u v ζ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : ℝ :=
  ∫ X in Ω ×ˢ Set.Icc (0 : ℝ) 1, u X * v X * (frequencyOp τ c ζ X / ζ X)

end ReactionDiffusionLib.LamLou

end
