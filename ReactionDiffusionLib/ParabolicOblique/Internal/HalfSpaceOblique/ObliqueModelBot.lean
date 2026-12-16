/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueSolv

/-!
# The constant-coefficient oblique model in the half-space (`T = −∞`)

Our own result (`halfSpaceOblique_const_bot`). Let `κ ∈ (0, 1)`, `1 < p < ∞`, `k`, and a constant
direction `ℓ` with `ℓ^k ≠ 0` (not necessarily conormal). There is `N` such that for every constant
Chapter 4 coefficient `A` and every `λ > 0`, `HalfSpaceConormalW12p p k ℓ (fun _ => A) λ ⊥ N`
holds: for every `f ∈ L_p(Q)` the problem `u_t + A^{ij} D_{ij} u − λu = f` in `Q = {x^k > 0}`,
`D_ℓ u = 0` on `{x^k = 0}` (`R_ℓ`-invariance) has a solution, unique in the invariant class, and
`‖u_t‖ + ‖D²u‖ + λ‖u‖ ≤ N ‖f‖` in `L_p(Q)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The oblique model for constant coefficients and any constant direction** (`T = −∞`). -/
theorem halfSpaceOblique_const_bot {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) {ℓ : Fin (d + 1) → ℝ} (hℓ : ℓ k ≠ 0) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam → HalfSpaceConormalW12p p k ℓ (fun _ => A) lam ⊥ N := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨N, hNt, hN⟩ := oblique_estimate_const_bot_unif hκ hp hp' k hℓ
  have hNe : ((N.toNNReal : ℝ≥0) : ℝ≥0∞) = N := ENNReal.coe_toNNReal hNt
  refine ⟨N.toNNReal, fun A hA lam hlam => ⟨fun f hf => ?_, fun u ut ux uxx hu hi => ?_⟩⟩
  · obtain ⟨u, ut, ux, uxx, hu, hi, hres⟩ := oblique_solv_const_bot hκ hp hp'.ne hℓ hlam hA hf
    refine ⟨u, ut, ux, uxx, hu, hi, hres, fun u' ut' ux' uxx' hu' hi' hres' => ?_⟩
    have hE := hN A hA lam hlam _ _ _ _ (hu'.sub hu) (hi'.sub hi)
    have h0 : eLpNorm (fun z => modelOp (fun _ => A) (uxx' - uxx) z + (ut' - ut) z -
        (lam : ℂ) * (u' - u) z) p (volume.restrict (neumannCyl k ⊥)) = 0 := by
      rw [eLpNorm_eq_zero_iff hp0]
      filter_upwards [hres, hres'] with z h1 h2
      simp only [Pi.sub_apply, HalfSpaceNeumann.modelOp_sub', Pi.zero_apply]
      rw [← sub_eq_zero.2 (h2.trans h1.symm)]
      ring
    rw [h0, mul_zero, nonpos_iff_eq_zero, add_eq_zero, mul_eq_zero] at hE
    have h3 := hE.2.resolve_left (by simpa using hlam)
    rw [eLpNorm_eq_zero_iff hp0] at h3
    filter_upwards [h3] with z hz
    simpa [sub_eq_zero] using hz
  · rw [hNe]
    exact hN A hA lam hlam u ut ux uxx hu hi

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
