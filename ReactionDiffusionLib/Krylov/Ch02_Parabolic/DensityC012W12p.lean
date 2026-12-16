/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
import ReactionDiffusionLib.Proof.Krylov_p51_density

/-!
# Density of `C_0^{1,2}(ℝ̄^{d+1}_T)` in `W^{1,2}_p(ℝ^{d+1}_T)` (Krylov, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 51 (unnumbered, after Definition 2.2.1): "As before for
`u ∈ W^{r,k+2r}_p(Ω)` the Sobolev derivatives `D^α ∂_t^ρ u` are introduced, the space provided
with the norm (1) becomes a Banach space, and the set `C_0^{r,k+2r}(ℝ̄^{d+1}_T)` turns out to be
dense in `W^{r,k+2r}_p(ℝ^{d+1}_T)`."

Recorded for `r = 1`, `k = 0` (the case used in Lemma 2.2.11 (ii) and Theorem 2.2.8); `p ∈ [1,∞)`
is the standing assumption of §2.2 (p. 51), `T ∈ [−∞, ∞)` (p. 46).

`C_0^{1,2}(ℝ̄^{d+1}_T)` (p. 46): functions of `C^{1,2}(ℝ̄^{d+1}_T)` (the definition
`IsC12BarWitness` on `ℝ^{d+1}_T`, with the classical derivatives as witnesses) "vanishing for
large `|t| + |x|`" (at points of `ℝ^{d+1}_T`; `|x|` is any fixed norm of `ℝ^d`, here the sup
norm, equivalent).
Their Sobolev derivatives are the classical ones.

Encoding. Density in the norm (1) of Definition 2.2.1,
`‖u‖_{W^{1,2}_p} = ‖u‖_p + Σ_i ‖D_i u‖_p + Σ_{|α|=2} ‖D^α u‖_p + ‖∂_t u‖_p`, is stated in metric
form: for every `ε > 0` there is `v ∈ C_0^{1,2}(ℝ̄^{d+1}_T)` with `‖v − u‖ < ε`. The norm is
written with the ordered second derivatives `Σ_{i,j} ‖D_j D_i (v − u)‖_p`, which lies between the
multi-index sum and twice it (equivalent norms, same density statement).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, p. 51 (density, `r = 1`, `k = 0`).** Let `p ∈ [1,∞)`, `T ∈ [−∞,∞)` and
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)` with Sobolev derivatives `ut, ux, uxx`. For every `ε > 0` there is
`v ∈ C_0^{1,2}(ℝ̄^{d+1}_T)` with `‖v − u‖_{W^{1,2}_p(ℝ^{d+1}_T)} < ε`. -/
theorem krylov_density_C012_W12p (d : ℕ) (T : WithBot ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p < ⊤) (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v vt : ℝ × (Fin d → ℝ) → ℂ) (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsC12BarWitness (halfSpace d T) v vt vx vxx ∧
      (∃ R : ℝ, ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → v z = 0) ∧
      eLpNorm (v - u) p (volume.restrict (halfSpace d T)) +
          eLpNorm (vt - ut) p (volume.restrict (halfSpace d T)) +
          ∑ i, eLpNorm (vx i - ux i) p (volume.restrict (halfSpace d T)) +
          ∑ i, ∑ j, eLpNorm (vxx i j - uxx i j) p (volume.restrict (halfSpace d T)) <
        ENNReal.ofReal ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_density_C012_W12p d T hp hp' u ut ux uxx hu hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
