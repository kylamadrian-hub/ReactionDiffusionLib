/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04c.Solv

/-!
# Krylov, Theorem 4.3.8(ii) (p. 109)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Theorem 4.3.8(ii): "Assume that the coefficients of `L` are independent of `t` (that is, they
are constant). Then for any `f ∈ L_p` there is a unique `u ∈ W^2_p` such that `Lu − λu = f`.
Furthermore, for an `N = N(d,κ,p)` and any `u ∈ W^2_p` we have
`‖u_xx‖_{L_p} + λ‖u‖_{L_p} ≤ N‖Lu − λu‖_{L_p}`. (8)"

This is part (ii) of the statement `krylov_thm_4_3_8`, in the same form: the estimate is
`est8`, existence is `solv_ell`, and uniqueness follows from (8).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04c

open MeasureTheory
open scoped NNReal ENNReal

theorem constOp_sub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → Fin d → (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    constOp A (v - w) x = constOp A v x - constOp A w x := by
  simp [constOp, mul_sub, Finset.sum_sub_distrib]

/-- **Krylov, Theorem 4.3.8(ii) (p. 109).** -/
theorem krylov_thm_4_3_8_ii (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam →
        (∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
          ∃ u ux uxx, IsW2pSobolev p u ux uxx ∧
            (∀ᵐ x ∂volume, constOp A uxx x - (lam : ℂ) * u x = f x) ∧
            ∀ u' ux' uxx', IsW2pSobolev p u' ux' uxx' →
              (∀ᵐ x ∂volume, constOp A uxx' x - (lam : ℂ) * u' x = f x) →
              u' =ᵐ[volume] u) ∧
        ∀ u ux uxx, IsW2pSobolev p u ux uxx →
          eLpNorm (hessNorm uxx) p volume + ENNReal.ofReal lam * eLpNorm u p volume ≤
            (N : ℝ≥0∞) * eLpNorm (fun x => constOp A uxx x - (lam : ℂ) * u x) p volume := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨N, hN⟩ := est8 (d := d) hκ hp hp'
  refine ⟨N, fun A hA lam hlam => ⟨fun f hf => ?_, hN A hA lam hlam⟩⟩
  obtain ⟨u, ux, uxx, hu, hfu⟩ := solv_ell hκ hp hp'.ne hlam hA hf
  refine ⟨u, ux, uxx, hu, hfu, fun u' ux' uxx' hu' hfu' => ?_⟩
  have hw := isW2pSobolev_sub hu' hu
  have h := hN A hA lam hlam _ _ _ hw
  have h0 : eLpNorm (fun x => constOp A (uxx' - uxx) x - (lam : ℂ) * (u' - u) x) p volume = 0 := by
    rw [eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne']
    filter_upwards [hfu, hfu'] with x h1 h2
    rw [constOp_sub, Pi.sub_apply, Pi.zero_apply]
    linear_combination h2 - h1
  rw [h0, mul_zero] at h
  have h1 : ENNReal.ofReal lam * eLpNorm (u' - u) p volume = 0 :=
    le_antisymm (le_add_left le_rfl |>.trans h) zero_le
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (ENNReal.ofReal_pos.2 hlam).ne'
  · have := (eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne').1 h2
    filter_upwards [this] with x hx
    exact sub_eq_zero.1 hx

end ReactionDiffusionLib.Krylov.Ch04c

end
