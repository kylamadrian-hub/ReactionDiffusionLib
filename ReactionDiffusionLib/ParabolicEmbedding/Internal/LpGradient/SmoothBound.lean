/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.HeatRepresentation
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.KernelBounds
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.ProductPotential

/-!
# The `L^q` bounds for smooth compactly supported functions (internal)

For `w ∈ C³(ℝⁿ⁺¹)` with compact support, `1 < p` and `n ≥ 1`:

* `exists_eLpNorm_dirD_le`: `‖D_i w‖_{L^q} ≤ C ‖w_t − Δw‖_{L^p}` for `1/q = 1/p − 1/(n+2)`;
* `exists_eLpNorm_le_heatOp`: `‖w‖_{L^q} ≤ C ‖w_t − Δw‖_{L^p}` for `1/q = 1/p − 2/(n+2)`.

The proof bounds `|D_i w|` and `|w|` pointwise by the heat potentials of `|w_t − Δw|`
(`HeatRepresentation.lean`), dominates the heat kernel and its gradient by the product kernel
(`KernelBounds.lean`) and applies fractional integration with the product kernel
(`exists_eLpNorm_prodPotential_le`).

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- A space-time kernel bounded by the product kernel gives a potential bounded by
`prodPotential`. -/
theorem lintegral_kernel_le_prodPotential {k : ℝ → 𝔼 → ℝ≥0∞} {C : ℝ≥0} {γ : ℝ}
    (hk : ∀ τ : ℝ, 0 < τ → ∀ y, k τ y ≤ C * (‖τ‖ₑ ^ (γ - 1) * ‖y‖ₑ ^ (n * γ - n)))
    {g : 𝕏 → ℝ≥0∞} (hg : Measurable g) (x : 𝔼) (t : ℝ) :
    ∫⁻ τ in Ioi 0, ∫⁻ y, k τ y * g (x - y, t - τ) ≤
      C * prodPotential (n * γ) γ g (x, t) := by
  set F : 𝕏 → ℝ≥0∞ := fun z => ‖z.2‖ₑ ^ (γ - 1) * (‖z.1‖ₑ ^ (n * γ - n) * g ((x, t) - z))
  have hFm : Measurable F := by fun_prop
  calc ∫⁻ τ in Ioi 0, ∫⁻ y, k τ y * g (x - y, t - τ)
      ≤ ∫⁻ τ in Ioi 0, ∫⁻ y, C * F (y, τ) := by
        refine setLIntegral_mono' measurableSet_Ioi fun τ hτ => lintegral_mono fun y => ?_
        simp only [F, Prod.mk_sub_mk]
        calc k τ y * g (x - y, t - τ)
            ≤ C * (‖τ‖ₑ ^ (γ - 1) * ‖y‖ₑ ^ (n * γ - n)) * g (x - y, t - τ) := by
              gcongr; exact hk τ hτ y
          _ = _ := by ring
    _ ≤ ∫⁻ τ, ∫⁻ y, C * F (y, τ) := setLIntegral_le_lintegral _ _
    _ = C * ∫⁻ z, F z := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hFm.aemeasurable]
    _ = C * prodPotential (n * γ) γ g (x, t) := by
        congr 1
        have : (volume : Measure 𝕏).IsAddHaarMeasure := by
          rw [Measure.volume_eq_prod]; infer_instance
        have hmp : MeasurePreserving (fun z : 𝕏 => (x, t) - z) volume volume :=
          Measure.measurePreserving_sub_left volume (x, t)
        have hG : Measurable fun w : 𝕏 =>
            ‖t - w.2‖ₑ ^ (γ - 1) * (‖x - w.1‖ₑ ^ (n * γ - n) * g w) := by fun_prop
        rw [prodPotential, ← hmp.lintegral_comp hG]
        refine lintegral_congr fun z => ?_
        simp [F, sub_sub_cancel]

/-- **The gradient bound for smooth compactly supported functions.** For `n ≥ 1`, `1 < p` and
`1/q = 1/p − 1/(n+2)`, `‖D_i w‖_{L^q} ≤ C ‖w_t − Δw‖_{L^p}` for `w ∈ C³` with compact support. -/
theorem exists_eLpNorm_dirD_le (hn : 0 < n) {p q : ℝ≥0} (hp : 1 < p) (hq : q ≠ 0)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 1 / (n + 2 : ℝ)) :
    ∃ C : ℝ≥0, ∀ w : 𝕏 → ℂ, ContDiff ℝ 3 w → HasCompactSupport w → ∀ i : Fin n,
      eLpNorm (dirD (eX i) w) q volume ≤ C * eLpNorm (heatOp w) p volume := by
  obtain ⟨CK, hCK⟩ := exists_enorm_fderiv_heatKernel_le (n := n) hn
  obtain ⟨CP, hCP⟩ := exists_eLpNorm_prodPotential_le (n := n) hn (γ := 1 / (n + 2 : ℝ))
    (by positivity) hp hq hpq
  refine ⟨CK * CP, fun w hw hc i => ?_⟩
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  set g : 𝕏 → ℝ≥0∞ := fun z => ‖heatOp w z‖ₑ
  have hgm : Measurable g := (continuous_heatOp hw2).measurable.eNorm
  have hpt : ∀ z : 𝕏, ‖dirD (eX i) w z‖ₑ ≤
      CK * prodPotential (n * (1 / (n + 2 : ℝ))) (1 / (n + 2 : ℝ)) g z := by
    rintro ⟨x, t⟩
    refine (enorm_dirD_le_lintegral_fderiv_heatKernel hw hc i x t).trans ?_
    exact lintegral_kernel_le_prodPotential
      (k := fun τ y => ‖fderiv ℝ (heatKernel τ) y (EuclideanSpace.single i 1)‖ₑ)
      (fun τ hτ y => hCK τ hτ y _ (by simp)) hgm x t
  calc eLpNorm (dirD (eX i) w) q volume
      ≤ eLpNorm (fun z => (CK : ℝ≥0∞) *
          prodPotential (n * (1 / (n + 2 : ℝ))) (1 / (n + 2 : ℝ)) g z) q volume :=
        eLpNorm_mono_eNorm ((contDiff_dirD (m := 2) hw _).continuous.aestronglyMeasurable)
          fun z => by simpa using hpt z
    _ = CK * eLpNorm (prodPotential (n * (1 / (n + 2 : ℝ))) (1 / (n + 2 : ℝ)) g) q volume :=
        eLpNorm_const_mul_ennreal_of_pos (by exact_mod_cast pos_iff_ne_zero.2 hq)
    _ ≤ CK * (CP * eLpNorm g p volume) := by gcongr; exact hCP g hgm
    _ = (CK * CP : ℝ≥0) * eLpNorm (heatOp w) p volume := by
        rw [eLpNorm_eNorm _ (continuous_heatOp hw2).aestronglyMeasurable, ENNReal.coe_mul,
          mul_assoc]

/-- **The `L^q` bound for smooth compactly supported functions.** For `n ≥ 1`, `1 < p` and
`1/q = 1/p − 2/(n+2)`, `‖w‖_{L^q} ≤ C ‖w_t − Δw‖_{L^p}` for `w ∈ C²` with compact support. -/
theorem exists_eLpNorm_le_heatOp (hn : 0 < n) {p q : ℝ≥0} (hp : 1 < p) (hq : q ≠ 0)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2 / (n + 2 : ℝ)) :
    ∃ C : ℝ≥0, ∀ w : 𝕏 → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      eLpNorm w q volume ≤ C * eLpNorm (heatOp w) p volume := by
  obtain ⟨CK, hCK⟩ := exists_enorm_heatKernel_le (n := n) hn
  obtain ⟨CP, hCP⟩ := exists_eLpNorm_prodPotential_le (n := n) hn (γ := 2 / (n + 2 : ℝ))
    (by positivity) hp hq hpq
  refine ⟨CK * CP, fun w hw hc => ?_⟩
  set g : 𝕏 → ℝ≥0∞ := fun z => ‖heatOp w z‖ₑ
  have hgm : Measurable g := (continuous_heatOp hw).measurable.eNorm
  have hpt : ∀ z : 𝕏, ‖w z‖ₑ ≤
      CK * prodPotential (n * (2 / (n + 2 : ℝ))) (2 / (n + 2 : ℝ)) g z := by
    rintro ⟨x, t⟩
    refine (enorm_le_lintegral_heatKernel hw hc x t).trans ?_
    exact lintegral_kernel_le_prodPotential (k := fun τ y => ‖heatKernel τ y‖ₑ)
      (fun τ hτ y => hCK τ hτ y) hgm x t
  calc eLpNorm w q volume
      ≤ eLpNorm (fun z => (CK : ℝ≥0∞) *
          prodPotential (n * (2 / (n + 2 : ℝ))) (2 / (n + 2 : ℝ)) g z) q volume :=
        eLpNorm_mono_eNorm hw.continuous.aestronglyMeasurable
          fun z => by simpa using hpt z
    _ = CK * eLpNorm (prodPotential (n * (2 / (n + 2 : ℝ))) (2 / (n + 2 : ℝ)) g) q volume :=
        eLpNorm_const_mul_ennreal_of_pos (by exact_mod_cast pos_iff_ne_zero.2 hq)
    _ ≤ CK * (CP * eLpNorm g p volume) := by gcongr; exact hCP g hgm
    _ = (CK * CP : ℝ≥0) * eLpNorm (heatOp w) p volume := by
        rw [eLpNorm_eNorm _ (continuous_heatOp hw).aestronglyMeasurable, ENNReal.coe_mul,
          mul_assoc]

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
