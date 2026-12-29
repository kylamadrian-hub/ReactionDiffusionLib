/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

/-!
# The standing setting of Lam–Lou, §1.1, with the oblique boundary operator

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1
(p. 3): "let `n = (n_i)_{i=1}^N` be the unit outward normal vector on `∂Ω`" and the operator is
"endowed with the oblique boundary condition (1.2) `B u ≡ p^i D_i u + p^0 u = g` on `SΩ_T` [...].
For each `i`, `p^i` satisfies `p^i(x, t) n_i(x) > 0` and `p^0 ≥ 0` on `∂Ω × [0, T]`."

## Main definitions

* `ReactionDiffusionLib.LamLou.IsParabolicObliqueSetting`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1,
  (1.1)–(1.3), pp. 3–4.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, §1.1 (pp. 3–4), the standing setting with the oblique boundary operator
`B u = p^i D_i u + p^0 u`.** `IsParabolicSetting Ω T a b c`, and on `∂Ω × [0, T]`:
`p^i n_i > 0` (summation over `i`; `n = −inwardUnitNormal Ω` is the unit outward normal) and
`p^0 ≥ 0`. No regularity of `p`, `p^0` is stated in Chapter 1; none is assumed. -/
def IsParabolicObliqueSetting {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsParabolicSetting Ω T a b c ∧
    (∀ X ∈ frontier Ω ×ˢ Set.Icc 0 T, 0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1)) ∧
    ∀ X ∈ frontier Ω ×ˢ Set.Icc 0 T, 0 ≤ p0 X

end ReactionDiffusionLib.LamLou

end
