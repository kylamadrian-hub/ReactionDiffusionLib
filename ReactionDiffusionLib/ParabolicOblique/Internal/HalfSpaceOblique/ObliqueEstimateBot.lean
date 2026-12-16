/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Step2

/-!
# The a-priori estimate for the oblique model (constant block-diagonal coefficients, `T = −∞`)

Our own result. Let `κ ∈ (0, 1)`, `1 < p < ∞`, `k`, and `ℓ = e_k + m` with `m^k = 0`. There is
a finite `N` such that for every constant Chapter 4 coefficient `A` with `A^{kj} = 0`
(`j ≠ k`), every `λ > 0` and every `u ∈ W^{1,2}_p(ℝ × ℝ^{d+1})` invariant under the oblique
reflection `R_ℓ` (i.e. `D_ℓ u = 0` on `{x^k = 0}`),
`‖u_t‖ + ‖D²u‖ + λ‖u‖ ≤ N ‖u_t + A^{ij} D_{ij} u − λu‖` in `L_p(Q)`, `Q = {x^k > 0}`
(`oblique_estimate_bot`). Steps 2 (`oblique_step2_bot`) and 3–5
(`oblique_estimate_of_step2`) combined. Uniqueness in the invariant class: `oblique_unique_bot`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The oblique a-priori estimate** (constant block-diagonal coefficients, `T = −∞`). -/
theorem oblique_estimate_bot {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ) (hmk : m k = 0) :
    ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → (∀ j, j ≠ k → A k j = 0) → ∀ lam : ℝ, 0 < lam →
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
        (halfSpace (d + 1) ⊥)] u →
      eLpNorm ut p (volume.restrict (neumannCyl k ⊥)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k ⊥)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k ⊥)) ≤
        N * eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k ⊥)) := by
  obtain ⟨N₂, hN₂, h2⟩ := oblique_step2_bot hκ hp hp' k m hmk
  obtain ⟨N₄, h4⟩ := oblique_estimate_of_step2 hκ hp hp' k m hmk
  refine ⟨obliqueAssemblyConst (d + 1) κ⁻¹.toNNReal m N₂ N₄,
    obliqueAssemblyConst_ne_top _ _ _ hN₂ ENNReal.coe_ne_top, ?_⟩
  intro A hA hAk lam hlam u ut ux uxx hu hinv
  exact h4 (fun _ => A) hA (fun _ j hj => hAk j hj) lam hlam ⊥ u ut ux uxx
    (isW12pSobolev_mono hu (neumannCyl_subset k ⊥)) N₂
    (h2 A hA hAk lam hlam u ut ux uxx hu hinv)

/-- **Uniqueness for the oblique model** (constant block-diagonal coefficients, `T = −∞`): two
`R_ℓ`-invariant solutions in `W^{1,2}_p(ℝ × ℝ^{d+1})` with the same right-hand side in `Q`
agree a.e. in `Q`. -/
theorem oblique_unique_bot {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ) (hmk : m k = 0)
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : IsCh4Coeff κ (fun _ => A))
    (hAk : ∀ j, j ≠ k → A k j = 0) {lam : ℝ} (hlam : 0 < lam)
    {u ut u' ut' : ℝ × (Fin (d + 1) → ℝ) → ℂ} {ux ux' : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    {uxx uxx' : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx)
    (hu' : IsW12pSobolev p (halfSpace (d + 1) ⊥) u' ut' ux' uxx')
    (hi : (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
      (halfSpace (d + 1) ⊥)] u)
    (hi' : (fun z => u' (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
      (halfSpace (d + 1) ⊥)] u')
    (heq : ∀ᵐ z ∂volume.restrict (neumannCyl k ⊥),
      modelOp (fun _ => A) uxx' z + ut' z - (lam : ℂ) * u' z =
        modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) :
    u' =ᵐ[volume.restrict (neumannCyl k ⊥)] u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨N, -, hN⟩ := oblique_estimate_bot hκ hp hp' k m hmk
  have hE := hN A hA hAk lam hlam _ _ _ _ (hu'.sub hu) (hi'.sub hi)
  have h0 : eLpNorm (fun z => modelOp (fun _ => A) (uxx' - uxx) z + (ut' - ut) z -
      (lam : ℂ) * (u' - u) z) p (volume.restrict (neumannCyl k ⊥)) = 0 := by
    rw [eLpNorm_eq_zero_iff hp0]
    filter_upwards [heq] with z hz
    simp only [Pi.sub_apply, modelOp_sub', Pi.zero_apply]
    rw [← sub_eq_zero.2 hz]
    ring
  rw [h0, mul_zero, nonpos_iff_eq_zero, add_eq_zero, mul_eq_zero] at hE
  have h3 := hE.2.resolve_left (by simpa using hlam)
  rw [eLpNorm_eq_zero_iff hp0] at h3
  filter_upwards [h3] with z hz
  simpa [sub_eq_zero] using hz

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
