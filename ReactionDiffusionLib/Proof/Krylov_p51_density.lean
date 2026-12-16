/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
import ReactionDiffusionLib.Krylov.Internal.Ch02.DensityW12p

/-!
# Provider of Krylov, p. 51 (density of `C_0^{1,2}` in `W^{1,2}_p`, `r = 1`, `k = 0`)

Registered in `frozen-manifest.json` as the provider of the theorem
`ReactionDiffusionLib.Krylov.krylov_density_C012_W12p`; it exports
`ReactionDiffusionLib.Proof.krylov_density_C012_W12p` with exactly the type of that statement.

The internal theorem `IsW12pSobolev.exists_C0_seq` gives a sequence `v n` of functions of
`C_0^{1,2}` converging to `u` in the norm (1) of Definition 2.2.1; one term of the sequence with
norm distance `< ε` is the required function.
-/

public section

namespace ReactionDiffusionLib.Proof

open ReactionDiffusionLib.Krylov MeasureTheory
open scoped ENNReal

/-- Krylov, p. 51 (density, `r = 1`, `k = 0`) (provider). -/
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
        ENNReal.ofReal ε := by
  obtain ⟨v, vt, vx, vxx, hv, hR, -, hlim⟩ := hu.exists_C0_seq hp hp'.ne
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) (ENNReal.ofReal (ε / 2))
    (by simpa using half_pos hε)).exists
  obtain ⟨R, hR⟩ := hR n
  refine ⟨v n, vt n, vx n, vxx n, hv n, ⟨R, fun z _ hz => hR z hz⟩, ?_⟩
  exact lt_of_le_of_lt hn ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))

end ReactionDiffusionLib.Proof

end
