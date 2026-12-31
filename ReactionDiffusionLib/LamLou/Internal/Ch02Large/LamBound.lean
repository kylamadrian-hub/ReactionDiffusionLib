/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeEst
import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.Adjoint
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeWeight

/-!
# The bound `|ℓ| ≤ max |c|` for a positive periodic solution (internal)

Lam–Lou, Remark 2.2.12 (p. 45). If `u > 0` with `PerData` solves
`u_t − d Δu − c u = ℓ u` and `|c| ≤ M` on `Ω̄ × [0, 1]`, then integrating the equation over
`Ω × (0, 1)` gives `∫∫ (c + ℓ) u = ∫∫ u_t = 0` (Neumann condition, periodicity), so `ℓ + c`
changes sign and `|ℓ| ≤ M` (`abs_ell_le`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_add_mul_eq_zero`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.abs_ell_le`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- `∫∫ (c + ℓ) u = 0`: integrate the equation over `Ω × (0, 1)`. -/
theorem integral_add_mul_eq_zero (hΩ : IsSmoothConnectedDomain Ω)
    (hu : PerData Ω O u Du uxx ut) {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    {d ℓ : ℝ} (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * u X = 0 := by
  have h1 := integral_tweight_t hΩ hu hcc heq (w := fun _ => 1) continuousOn_const
  have h2 := PerData.integral_tweight hu (G := fun _ => 1) (G' := fun _ => 0) continuousOn_const
    continuousOn_const (fun t _ => hasDerivAt_const t 1) rfl
  simp only [one_mul, zero_mul, add_zero] at h1 h2
  rw [← h1, h2]

/-- **`|ℓ| ≤ M`** for a positive periodic Neumann solution of `u_t − d Δu − c u = ℓ u` with
`|c| ≤ M` on `Ω̄ × [0, 1]`. -/
theorem abs_ell_le (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X)
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) : |ℓ| ≤ M := by
  have h0 := integral_add_mul_eq_zero hΩ hu hcc heq
  have hfc : ContinuousOn (fun X => (c X + ℓ) * u X) (closure Ω ×ˢ Icc 0 1) :=
    (hcc.add continuousOn_const).mul hu.cont
  rw [abs_le]
  constructor
  · by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hfc' : ContinuousOn (fun X => -((c X + ℓ) * u X)) (closure Ω ×ˢ Icc 0 1) := hfc.neg
    have hp := integral_pos_of_pos hΩ hfc' fun X hX => by
      have h1 := (abs_le.1 (hM X hX)).2
      have h2 := hpos X hX
      have h3 : c X + ℓ < 0 := by linarith
      exact neg_pos.2 (mul_neg_of_neg_of_pos h3 h2)
    rw [integral_neg, h0, neg_zero] at hp
    exact lt_irrefl _ hp
  · by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hp := integral_pos_of_pos hΩ hfc fun X hX => by
      have h1 := (abs_le.1 (hM X hX)).1
      exact mul_pos (by linarith) (hpos X hX)
    rw [h0] at hp
    exact lt_irrefl _ hp

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
