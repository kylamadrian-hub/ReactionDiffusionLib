/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW1k2pSobolev
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.MemW0kp
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.W0kNorm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
import ReactionDiffusionLib.Proof.Krylov_2_2_12

/-!
# Krylov, Theorem 2.2.12 (p. 56)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 56:
"**12. Theorem.** Let `λ > 0` and let `L` be the operator from Section 1, `k ≥ 0`,
`f ∈ W^{0,k}_2(ℝ^{d+1}_T)`. Then there exists a unique solution `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` of
equation (1.1). Furthermore, for any `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` and `λ ≥ 0` we have
`‖u_t‖_{W^{0,k}_2(ℝ^{d+1}_T)} + ‖u_xx‖_{W^{0,k}_2(ℝ^{d+1}_T)} + λ‖u‖_{W^{0,k}_2(ℝ^{d+1}_T)}
  ≤ N(d,κ,k)‖u_t + Lu − λu‖_{W^{0,k}_2(ℝ^{d+1}_T)}`. (10)"

Section 1 (p. 45): `L = a^{ij}(t) D_{ij}`, elliptic in the sense of Definition 1.4.1 with
constant `κ` independent of `t`, `a` measurable: `IsCh4Coeff κ a`. Equation (1.1) is
`u_t + Lu − λu = f`, almost everywhere in `ℝ^{d+1}_T` (Preface, p. xv).

Encoding.
* `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)`: `IsW1k2pSobolev 2 k (ℝ^{d+1}_T) D Dt` with `u = D 0`,
  `D α = D^α u`, `Dt α = D^α u_t`; `f ∈ W^{0,k}_2(ℝ^{d+1}_T)`: `MemW0kp 2 k (ℝ^{d+1}_T) f`.
* `‖·‖_{W^{0,k}_2}` is `w0kNorm` (Definition 2.2.1, (1)) of the Sobolev derivatives:
  `D^α u_t = Dt α`, `D^α u_xx = (D^{α+e_i+e_j} u)_{i,j}` (Euclidean norm of the matrix),
  `D^α u = D α`, and `D^α (u_t + Lu − λu) = Dt α + a^{ij}(t) D^{α+e_i+e_j} u − λ D^α u`.
* Uniqueness is uniqueness of `u` (up to a.e. equality) among solutions in
  `W^{1,k+2}_2(ℝ^{d+1}_T)`.
* `N = N(d,κ,k)`: chosen after `d, κ, k` and before `a, λ, T, u`. The solvability part has
  its own quantifiers `a, λ > 0, T, f`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 2.2.12 (p. 56).** Let `κ > 0` and `k ≥ 0`.
(i) For every coefficient `a = a(t)` as in §2.1, `λ > 0`, `T ∈ [−∞,∞)` and
`f ∈ W^{0,k}_2(ℝ^{d+1}_T)` the equation `u_t + Lu − λu = f` has a unique solution
`u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)`.
(ii) There is `N = N(d,κ,k)` such that (10) holds for every such `a`, every `λ ≥ 0`,
`T ∈ [−∞,∞)` and `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)`. -/
theorem krylov_thm_2_2_12 (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    (∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (f : ℝ × (Fin d → ℝ) → ℂ), MemW0kp 2 k (halfSpace d T) f →
      (∃ D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
          IsW1k2pSobolev 2 k (halfSpace d T) D Dt ∧
          ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
            Dt 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (Pi.single i 1 + Pi.single j 1) z -
              (lam : ℂ) * D 0 z = f z) ∧
      ∀ D Dt D' Dt' : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ,
        IsW1k2pSobolev 2 k (halfSpace d T) D Dt →
        IsW1k2pSobolev 2 k (halfSpace d T) D' Dt' →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          Dt 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (Pi.single i 1 + Pi.single j 1) z -
            (lam : ℂ) * D 0 z = f z) →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          Dt' 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D' (Pi.single i 1 + Pi.single j 1) z -
            (lam : ℂ) * D' 0 z = f z) →
        D' 0 =ᵐ[volume.restrict (halfSpace d T)] D 0) ∧
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 ≤ lam →
      ∀ (T : WithBot ℝ) (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ),
        IsW1k2pSobolev 2 k (halfSpace d T) D Dt →
        w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => Dt α) +
            w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (c : Fin d × Fin d) =>
              D (α + Pi.single c.1 1 + Pi.single c.2 1)) +
            ENNReal.ofReal lam *
              w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => D α) ≤
          (N : ℝ≥0∞) * w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) z =>
            Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (α + Pi.single i 1 + Pi.single j 1) z -
              (lam : ℂ) * D α z) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_2_2_12 d hκ k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
