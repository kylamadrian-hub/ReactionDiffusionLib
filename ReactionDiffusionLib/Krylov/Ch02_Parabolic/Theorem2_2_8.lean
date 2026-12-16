/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
import ReactionDiffusionLib.Proof.Krylov_2_2_8

/-!
# Krylov, Theorem 2.2.8 (p. 54)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 54:
"**8. Theorem.** Let `λ > 0`. Then for any `f ∈ L_2(ℝ^{d+1}_T)` there exists a unique
`u ∈ W^{1,2}_2(ℝ^{d+1}_T)` such that `u_t + Δu − λu = f`.
Furthermore, for any `u ∈ W^{1,2}_2(ℝ^{d+1}_T)` it holds that
`‖u_t‖_{L_2(ℝ^{d+1}_T)} + ‖u_xx‖_{L_2(ℝ^{d+1}_T)} + λ‖u‖_{L_2(ℝ^{d+1}_T)}
  ≤ N‖u_t + Δu − λu‖_{L_2(ℝ^{d+1}_T)}`, (5)
where `N` is independent of `λ` and `u`."

`T ∈ [−∞,∞)` (p. 46) is fixed before the theorem. `u ∈ W^{1,2}_2(ℝ^{d+1}_T)` is
`IsW12pSobolev 2 (ℝ^{d+1}_T)` with Sobolev derivatives `ut, ux, uxx`
(`uxx i j = D_j D_i u`); `Δu = Σ_i u_{x^i x^i}`; the equation holds almost everywhere in
`ℝ^{d+1}_T` (Preface, p. xv); uniqueness is uniqueness of `u` up to a.e. equality;
`|u_xx|` is `hessNorm` (Preface, p. xiv: "any fixed norm").

Quantifiers. "`N` is independent of `λ` and `u`": `N` is chosen after `d, T` and before `λ, u`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory
open scoped NNReal ENNReal

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Krylov, Theorem 2.2.8 (p. 54).** Let `T ∈ [−∞,∞)`. For every `λ > 0` and
`f ∈ L_2(ℝ^{d+1}_T)` the equation `u_t + Δu − λu = f` has a unique solution
`u ∈ W^{1,2}_2(ℝ^{d+1}_T)`; and there is `N` such that (5) holds for every `λ > 0` and every
`u ∈ W^{1,2}_2(ℝ^{d+1}_T)`. -/
theorem krylov_thm_2_2_8 (d : ℕ) (T : WithBot ℝ) :
    (∀ lam : ℝ, 0 < lam → ∀ f : ℝ × (Fin d → ℝ) → ℂ,
      MemLp f 2 (volume.restrict (halfSpace d T)) →
      (∃ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
          (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsW12pSobolev 2 (halfSpace d T) u ut ux uxx ∧
          ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
            ut z + ∑ i, uxx i i z - (lam : ℂ) * u z = f z) ∧
      ∀ (u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ) (ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
        IsW12pSobolev 2 (halfSpace d T) u' ut' ux' uxx' →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          ut z + ∑ i, uxx i i z - (lam : ℂ) * u z = f z) →
        (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
          ut' z + ∑ i, uxx' i i z - (lam : ℂ) * u' z = f z) →
        u' =ᵐ[volume.restrict (halfSpace d T)] u) ∧
    ∃ N : ℝ≥0, ∀ lam : ℝ, 0 < lam → ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ)
      (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
      eLpNorm ut 2 (volume.restrict (halfSpace d T)) +
          eLpNorm (hessNorm uxx) 2 (volume.restrict (halfSpace d T)) +
          ENNReal.ofReal lam * eLpNorm u 2 (volume.restrict (halfSpace d T)) ≤
        (N : ℝ≥0∞) * eLpNorm (fun z => ut z + ∑ i, uxx i i z - (lam : ℂ) * u z) 2
          (volume.restrict (halfSpace d T)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.krylov_thm_2_2_8 d T
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.Krylov

end
-- FROZEN_ANCHOR_SUFFIX_END
