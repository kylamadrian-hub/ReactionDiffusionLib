/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence

/-!
# The operator `L_τ` of (2.24) (Lam–Lou, p. 45)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.2.4 (p. 45),
(2.24): "`L_τ u := τ ∂_t u − Δu − c(x, t) u = λ(τ) u`", and (2.25) (p. 45): "`L_τ^* v := −τ ∂_t v −
Δv − c(x, t) v = λ(τ) v`".

## Main definitions

* `ReactionDiffusionLib.LamLou.frequencyOp`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §2.2.4,
  (2.24)–(2.25), p. 45.
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open TauCeti.PDE

/-- **Lam–Lou, (2.24) (p. 45).** The value at `X = (x, t)` of
`L_τ ζ = τ ∂_t ζ − Δζ − c(x, t) ζ`: the time derivative is `(d/ds) ζ(x, s)|_{s = t}`, and
`Δζ + c ζ` is `nonDivergenceOp` with `a = I`, `b = 0` applied to the time slice `ζ(·, t)` (as in
`parabolicOp`). The adjoint operator of (2.25), `L_τ^* v = −τ ∂_t v − Δv − c v`, is
`frequencyOp (-τ) c v`. Classical only where the derivatives exist (junk value `0` for a missing
derivative); every use is at points where `ζ` is `C^{2,1}`. -/
noncomputable def frequencyOp {N : ℕ} (τ : ℝ)
    (c ζ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) : ℝ :=
  τ * deriv (fun s => ζ (X.1, s)) X.2 -
    nonDivergenceOp (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0)
      (fun y => c (y, X.2)) (fun y => ζ (y, X.2)) X.1

end ReactionDiffusionLib.LamLou

end
