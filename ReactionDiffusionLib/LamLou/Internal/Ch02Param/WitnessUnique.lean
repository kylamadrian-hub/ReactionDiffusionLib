/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev

/-!
# Uniqueness of the weak derivatives of a `W^{2,1}_p` function (internal)

Two `W^{2,1}_p(Q)` tuples (`IsW21pSobolev`) whose
functions agree almost everywhere on `interior Q` have derivatives `u_t`, `D_i u`, `D_j D_i u`
agreeing almost everywhere on `interior Q` (`isW21pSobolev_ae_eq`; uniqueness of weak derivatives,
`TauCeti.HasWeakLineDerivOn.ae_eq`). This makes `Δu` a well-defined class for the periodic
resolvent.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.isW21pSobolev_ae_eq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set TauCeti ReactionDiffusionLib.ParabolicEmbedding

variable {N : ℕ}

/-- **Uniqueness of the `W^{2,1}_p` derivatives.** If two `W^{2,1}_p(Q)` tuples have functions
equal a.e. on `interior Q`, their derivatives are equal a.e. on `interior Q`. -/
theorem isW21pSobolev_ae_eq {p p' : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {u ut u' ut' : EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    {ux ux' : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    {uxx uxx' : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (h : IsW21pSobolev p Q u ut ux uxx) (h' : IsW21pSobolev p' Q u' ut' ux' uxx')
    (hu : u =ᵐ[volume.restrict (interior Q)] u') :
    ut =ᵐ[volume.restrict (interior Q)] ut' ∧
      (∀ i, ux i =ᵐ[volume.restrict (interior Q)] ux' i) ∧
      ∀ i j, uxx i j =ᵐ[volume.restrict (interior Q)] uxx' i j := by
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := h
  obtain ⟨-, -, -, -, h5', h6', h7'⟩ := h'
  have hx : ∀ i, ux i =ᵐ[volume.restrict (interior Q)] ux' i := fun i =>
    ((h5 i).congr_ae hu).ae_eq (h5' i)
  exact ⟨(h7.congr_ae hu).ae_eq h7', hx, fun i j => ((h6 i j).congr_ae (hx i)).ae_eq (h6' i j)⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
