/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.TraceModelGrad

/-!
# The half-space model in trace form, operator written as `u_t + A^{ij} D_{ij} u − λu`

`trace_model` and `trace_model_wNormH` restated with the operator in the order of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`
(`u_t + Σ_{i,j} A^{ij} D_{ij} u − λu`), in one statement (`trace_model_frozenOrder`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Theorem 4.3.8).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Assembly
open scoped ENNReal NNReal

theorem modelOp_const_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp (fun _ => A) uxx z = ∑ i, ∑ j, (A i j : ℂ) * uxx i j z := rfl

/-- **The half-space model in trace form, operator order of the target theorem** (lift as a
hypothesis). -/
theorem trace_model_frozenOrder {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {n : ℕ} (k : Fin (n + 1)) {NL : ℝ≥0} (hlift : ∀ T, HasHalfSpaceLift p k T NL) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 1 ≤ lam → ∀ T : WithBot ℝ,
      (∀ f : ℝ × (Fin (n + 1) → ℝ) → ℂ, MemLp f p (volume.restrict (neumannCyl k T)) →
        ∀ g gt gx, IsLiftClassG p (neumannCyl k T) g gt gx →
        ∃ w wt wx wxx, IsW12pSobolev p (neumannCyl k T) w wt wx wxx ∧
          (∀ᵐ z ∂volume.restrict (neumannCyl k T),
            wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = f z) ∧
          IsW01pZero p (neumannCyl k T) (fun z => wx k z - g z)) ∧
      ∀ w wt wx wxx, IsW12pSobolev p (neumannCyl k T) w wt wx wxx →
        ∀ g gt gx, IsLiftClassG p (neumannCyl k T) g gt gx →
        IsW01pZero p (neumannCyl k T) (fun z => wx k z - g z) →
        wNormH p (neumannCyl k T) lam w wt wx wxx ≤
          (N : ℝ≥0∞) * (eLpNorm (fun z => wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z -
              (lam : ℂ) * w z) p (volume.restrict (neumannCyl k T)) +
            gNormH p (neumannCyl k T) lam g gt gx) := by
  obtain ⟨N1, h1⟩ := trace_model hκ hp hp' k hlift
  obtain ⟨N2, h2⟩ := trace_model_wNormH hκ hp hp' k hlift
  refine ⟨N2, fun A hA lam hlam T => ⟨fun f hf g gt gx hg => ?_, fun w wt wx wxx hw g gt gx hg
    hB => ?_⟩⟩
  · obtain ⟨w, wt, wx, wxx, hw, hL, hB⟩ := (h1 A hA lam hlam T).1 f hf g gt gx hg
    refine ⟨w, wt, wx, wxx, hw, ?_, hB⟩
    filter_upwards [hL] with z hz
    rw [← hz, modelOp_const_eq]
    ring
  · have := h2 A hA lam hlam T w wt wx wxx hw g gt gx hg hB
    convert this using 4
    funext z
    rw [modelOp_const_eq]
    ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
