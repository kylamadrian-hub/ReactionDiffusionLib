/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Multipliers

/-!
# The finite family of kernels of the half-space lift

The derivatives of the lift `w = x_k χ(√λ x_k) P_ψ g` up to order two involve the operators
`P_φ` for the kernels `φ` in the finite set `liftKernels ψ`: the base kernels `ψ`, `s ψ`
(`sKer`), `z_l ψ` (`zKer`) (`liftBase`), and their derivative kernels
`BoundaryStraightening.spaceKernel φ e_i` and `BoundaryStraightening.scaleKernel φ`.

* `isLiftKernel_of_mem_liftKernels`: for a smooth lift kernel `ψ`, all of them are lift kernels;
* `exists_liftKernels_bound`: one finite constant `K` bounds `2 ∫ |φ|` for all of them, so that
  `‖P_φ h‖_{L_p(Q)} ≤ K ‖h‖_{L_p(Q)}` on `Q = {t > T, x_k > 0}` (`eLpNorm_liftMollify_le_K`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- The base kernels `ψ`, `s ψ`, `z_l ψ`. -/
def liftBase (ψ : ℝ × (Fin d → ℝ) → ℝ) : Set (ℝ × (Fin d → ℝ) → ℝ) :=
  {ψ, sKer ψ} ∪ range (zKer ψ)

/-- The base kernels and their derivative kernels. -/
noncomputable def liftKernels (ψ : ℝ × (Fin d → ℝ) → ℝ) : Set (ℝ × (Fin d → ℝ) → ℝ) :=
  liftBase ψ ∪ (⋃ i : Fin d, (fun φ => spaceKernel φ (Pi.single i 1)) '' liftBase ψ) ∪
    scaleKernel '' liftBase ψ

theorem finite_liftBase (ψ : ℝ × (Fin d → ℝ) → ℝ) : (liftBase ψ).Finite :=
  ((finite_singleton _).insert _).union (finite_range _)

theorem finite_liftKernels (ψ : ℝ × (Fin d → ℝ) → ℝ) : (liftKernels ψ).Finite :=
  ((finite_liftBase ψ).union (finite_iUnion fun _ => (finite_liftBase ψ).image _)).union
    ((finite_liftBase ψ).image _)

theorem mem_liftKernels_of_mem_liftBase {ψ φ : ℝ × (Fin d → ℝ) → ℝ} (h : φ ∈ liftBase ψ) :
    φ ∈ liftKernels ψ := Or.inl (Or.inl h)

theorem self_mem_liftBase (ψ : ℝ × (Fin d → ℝ) → ℝ) : ψ ∈ liftBase ψ :=
  Or.inl (mem_insert _ _)

theorem sKer_mem_liftBase (ψ : ℝ × (Fin d → ℝ) → ℝ) : sKer ψ ∈ liftBase ψ :=
  Or.inl (mem_insert_of_mem _ rfl)

theorem zKer_mem_liftBase (ψ : ℝ × (Fin d → ℝ) → ℝ) (l : Fin d) : zKer ψ l ∈ liftBase ψ :=
  Or.inr ⟨l, rfl⟩

theorem spaceKernel_mem_liftKernels {ψ φ : ℝ × (Fin d → ℝ) → ℝ} (h : φ ∈ liftBase ψ)
    (i : Fin d) : spaceKernel φ (Pi.single i 1) ∈ liftKernels ψ :=
  Or.inl (Or.inr (mem_iUnion.2 ⟨i, φ, h, rfl⟩))

theorem scaleKernel_mem_liftKernels {ψ φ : ℝ × (Fin d → ℝ) → ℝ} (h : φ ∈ liftBase ψ) :
    scaleKernel φ ∈ liftKernels ψ :=
  Or.inr ⟨φ, h, rfl⟩

theorem contDiff_of_mem_liftBase {ψ φ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (h : φ ∈ liftBase ψ) : ContDiff ℝ (⊤ : ℕ∞) φ := by
  rcases h with (h | h) | ⟨l, rfl⟩
  · rw [h]; exact hψ
  · rw [mem_singleton_iff.1 h]; exact contDiff_sKer hψ
  · exact contDiff_zKer hψ l

theorem isLiftKernel_of_mem_liftBase {k : Fin d} {ψ φ : ℝ × (Fin d → ℝ) → ℝ}
    (hψk : IsLiftKernel k ψ) (h : φ ∈ liftBase ψ) : IsLiftKernel k φ := by
  rcases h with (h | h) | ⟨l, rfl⟩
  · rw [h]; exact hψk
  · rw [mem_singleton_iff.1 h]; exact hψk.mul_left continuous_fst
  · exact hψk.mul_left ((continuous_apply l).comp continuous_snd)

theorem isLiftKernel_of_mem_liftKernels {k : Fin d} {ψ φ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ) (h : φ ∈ liftKernels ψ) :
    IsLiftKernel k φ := by
  rcases h with (h | h) | ⟨φ₀, h₀, rfl⟩
  · exact isLiftKernel_of_mem_liftBase hψk h
  · obtain ⟨i, φ₀, h₀, rfl⟩ := mem_iUnion.1 h
    exact (isLiftKernel_of_mem_liftBase hψk h₀).spaceKernel
      ((contDiff_of_mem_liftBase hψ h₀).of_le (by simp)) _
  · exact (isLiftKernel_of_mem_liftBase hψk h₀).scaleKernel
      ((contDiff_of_mem_liftBase hψ h₀).of_le (by simp))

/-- One finite constant bounds `2 ∫ |φ|` over the kernel family. -/
theorem exists_liftKernels_bound {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ φ ∈ liftKernels ψ, 2 * ∫⁻ q, ‖φ q‖ₑ ≤ K := by
  classical
  set s := (finite_liftKernels ψ).toFinset
  refine ⟨∑ φ ∈ s, 2 * ∫⁻ q, ‖φ q‖ₑ, ENNReal.sum_ne_top.2 fun φ hφ =>
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (isLiftKernel_of_mem_liftKernels hψ hψk ((finite_liftKernels ψ).mem_toFinset.1 hφ)
        |>.lintegral_ne_top), fun φ hφ => ?_⟩
  exact Finset.single_le_sum (f := fun φ => 2 * ∫⁻ q, ‖φ q‖ₑ) (fun _ _ => zero_le)
    ((finite_liftKernels ψ).mem_toFinset.2 hφ)

/-- `‖P_φ h‖_{L_p(Q)} ≤ K ‖h‖_{L_p(Q)}` for `φ` in the kernel family. -/
theorem eLpNorm_liftMollify_le_K {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin d}
    (T : WithBot ℝ) {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψk : IsLiftKernel k ψ) {K : ℝ≥0∞} (hK : ∀ φ ∈ liftKernels ψ, 2 * ∫⁻ q, ‖φ q‖ₑ ≤ K)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : φ ∈ liftKernels ψ) {h : ℝ × (Fin d → ℝ) → ℂ}
    (hh : Measurable h) :
    eLpNorm (liftMollify k φ h) p (volume.restrict (neumannCyl k T)) ≤
      K * eLpNorm h p (volume.restrict (neumannCyl k T)) := by
  have hφk := isLiftKernel_of_mem_liftKernels hψ hψk hφ
  exact (eLpNorm_liftMollify_neumannCyl_le hp1 hpt k T hφk.measurable hφk.supp hh).trans
    (mul_le_mul_left (hK φ hφ) _)

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
