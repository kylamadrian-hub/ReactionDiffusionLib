/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ReactionDiffusionLib.Proof.Krylov_2_1_7

/-!
# Krylov, Lemma 2.1.7 (p. 50): the maximum principle

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 50:
"**7. Lemma.** Let `u` be a bounded from above function on `ℝ^{d+1}` having continuous
derivatives `u_t`, `u_x`, and `u_xx`. Assume that `u_t + Δu − λu ≥ 0` in `ℝ^{d+1}`.
Then `u ≤ 0`. In particular, if `u` is bounded and `u_t + Δu − λu = 0` in `ℝ^{d+1}`,
then `±u ≤ 0`, so that `u ≡ 0`."

`λ > 0` is the standing assumption of §2.1 (p. 45: "where `λ > 0` is a fixed number").
`ℝ^{d+1} = {(t, x) : t ∈ ℝ, x ∈ ℝ^d}` (p. 45) is encoded as `ℝ × (Fin d → ℝ)`.

Encoding. `u` is real-valued ("bounded from above", "`±u ≤ 0`"). The continuous derivatives
are explicit witnesses, as in `IsC12BarWitness`: at every point, `ut = ∂_t u`,
`ux i = D_i u`, `uxx i j = D_j D_i u = u_{x^i x^j}` (derivatives along the coordinate lines),
and `ut`, `ux i`, `uxx i j` are continuous on `ℝ^{d+1}`. `Δu = Σ_i u_{x^i x^i}`. The relations
"`≥ 0` in `ℝ^{d+1}`" and "`= 0` in `ℝ^{d+1}`" are read almost everywhere (Preface, p. xv);
for the continuous function `u_t + Δu − λu` this is the same as everywhere. The conclusions
`u ≤ 0` and `u ≡ 0` hold at every point.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Lemma 2.1.7 (p. 50).** Let `λ > 0`. (1) If `u` on `ℝ^{d+1}` is bounded from
above, has continuous derivatives `u_t`, `u_x`, `u_xx`, and `u_t + Δu − λu ≥ 0` in
`ℝ^{d+1}`, then `u ≤ 0`. (2) If `u` is bounded, has continuous derivatives `u_t`, `u_x`,
`u_xx`, and `u_t + Δu − λu = 0` in `ℝ^{d+1}`, then `u ≡ 0`. -/
theorem krylov_lemma_2_1_7 (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ (u ut : ℝ × (Fin d → ℝ) → ℝ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℝ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ),
        BddAbove (Set.range u) →
        (∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1) →
        (∀ i (z : ℝ × (Fin d → ℝ)),
          HasDerivAt (fun s : ℝ => u (z.1, Function.update z.2 i s)) (ux i z) (z.2 i)) →
        (∀ i j (z : ℝ × (Fin d → ℝ)),
          HasDerivAt (fun s : ℝ => ux i (z.1, Function.update z.2 j s)) (uxx i j z)
            (z.2 j)) →
        Continuous ut → (∀ i, Continuous (ux i)) → (∀ i j, Continuous (uxx i j)) →
        (∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
          0 ≤ ut z + ∑ i, uxx i i z - lam * u z) →
        ∀ z, u z ≤ 0) ∧
    ∀ (u ut : ℝ × (Fin d → ℝ) → ℝ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℝ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ),
      (∃ C : ℝ, ∀ z, |u z| ≤ C) →
      (∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1) →
      (∀ i (z : ℝ × (Fin d → ℝ)),
        HasDerivAt (fun s : ℝ => u (z.1, Function.update z.2 i s)) (ux i z) (z.2 i)) →
      (∀ i j (z : ℝ × (Fin d → ℝ)),
        HasDerivAt (fun s : ℝ => ux i (z.1, Function.update z.2 j s)) (uxx i j z) (z.2 j)) →
      Continuous ut → (∀ i, Continuous (ux i)) → (∀ i j, Continuous (uxx i j)) →
      (∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
        ut z + ∑ i, uxx i i z - lam * u z = 0) →
      ∀ z, u z = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_lemma_2_1_7 d hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
