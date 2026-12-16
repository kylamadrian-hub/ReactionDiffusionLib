/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.HessSymm
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueAlgebra
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator

/-!
# The tangential equation of the oblique half-space problem

For `u ∈ W^{1,2}_p(Ω)` (`Ω` open, `p ≥ 1`), `ℓ = e_k + m` with `m^k = 0` and any coefficients
`a = a(t)`, almost everywhere in `Ω`
`u_t + a^{ij} D_{ij} u − λu = (u_t + T^{ij} D_{ij} u − λu) + a^{kk} (V_k − ∑_j m^j V_j)`,
where `V_i = D_i D_ℓ u = ∑_j ℓ^j D_i D_j u` and `T = obliqueTanCoeff` (`ae_resid_eq_tan`). When
`a^{kj} = 0` (`j ≠ k`), `T` has zero `k`-th row and column, so `u_t + T^{ij} D_{ij} u − λu` is
a parabolic operator in `(t, x′)` only: this is the slice equation of the oblique estimate
(Krylov, GSM 96, proof of Lemma 9.3.4, parabolic version).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- `V_i = D_i D_ℓ u` for `ℓ = e_k + m`, as a function. -/
def obliqueVFun (k : Fin d) (m : Fin d → ℝ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  obliqueV k (fun j => (m j : ℂ)) (fun a b => uxx a b z) i

/-- The tangential operator `u_t + T^{ij} D_{ij} u − λu`. -/
noncomputable def obliqueTanResid (k : Fin d) (m : Fin d → ℝ)
    (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ut z + (∑ i, ∑ j, obliqueTanCoeff k (fun a' b => (a z.1 a' b : ℂ)) (fun j => (m j : ℂ)) i j *
    uxx i j z) - (lam : ℂ) * u z

/-- **The slice identity**, a.e. in `Ω`. -/
theorem ae_resid_eq_tan {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (k : Fin d) (m : Fin d → ℝ) (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    ∀ᵐ z ∂volume.restrict Ω,
      modelOp a uxx z + ut z - (lam : ℂ) * u z =
        obliqueTanResid k m a lam u ut uxx z +
          (a z.1 k k : ℂ) * (obliqueVFun k m uxx k z -
            ∑ j, (m j : ℂ) * obliqueVFun k m uxx j z) := by
  have hs : ∀ᵐ z ∂volume.restrict Ω, ∀ i j, uxx i j z = uxx j i z :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => IsW12pSobolev.uxx_symm hp hΩ hu i j
  filter_upwards [hs] with z hz
  have h := oblique_step3_identity k (fun a' b => (a z.1 a' b : ℂ)) (fun j => (m j : ℂ))
    (fun a' b => uxx a' b z) hz
  unfold modelOp obliqueTanResid obliqueVFun
  rw [h]
  ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
