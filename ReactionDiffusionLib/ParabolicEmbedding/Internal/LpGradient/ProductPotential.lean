/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Integral.RieszPotential
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Fractional integration with a product kernel on `ℝⁿ × ℝ` (internal)

For `0 < γ`, `1 < p` and `1/q = 1/p − γ`, the potential with the product kernel
`|x − y|^{nγ − n} |t − s|^{γ − 1}` on `ℝⁿ × ℝ` maps `L^p(ℝⁿ⁺¹)` to `L^q(ℝⁿ⁺¹)`
(`exists_eLpNorm_prodPotential_le`). The kernel dominates the parabolic Riesz kernel
`(|x| + |t|^{1/2})^{(n+2)γ − (n+2)}`, so this is the fractional integration theorem with respect
to the parabolic metric. The proof applies the Hardy–Littlewood–Sobolev inequality
(`TauCeti.exists_eLpNorm_rieszPotential_le`) in `x` on each time slice, Minkowski's integral
inequality (`TauCeti.lintegral_Lp_lintegral_le`), and the Hardy–Littlewood–Sobolev inequality in
`t`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton,
  1970, Ch. V, §1.2.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Module TauCeti
open scoped ENNReal NNReal

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The potential of `g ≥ 0` with the product kernel `|x − y|^{β − n} |t − s|^{γ − 1}`. -/
def prodPotential (β γ : ℝ) (g : 𝕏 → ℝ≥0∞) (z : 𝕏) : ℝ≥0∞ :=
  ∫⁻ w, ‖z.2 - w.2‖ₑ ^ (γ - 1) * (‖z.1 - w.1‖ₑ ^ (β - n) * g w)

theorem measurable_prodPotential (β γ : ℝ) {g : 𝕏 → ℝ≥0∞} (hg : Measurable g) :
    Measurable (prodPotential β γ g) := by
  have h : Measurable fun zw : 𝕏 × 𝕏 =>
      ‖zw.1.2 - zw.2.2‖ₑ ^ (γ - 1) * (‖zw.1.1 - zw.2.1‖ₑ ^ (β - n) * g zw.2) := by
    fun_prop
  exact h.lintegral_prod_right'

/-- The `L^r` seminorm of a nonnegative function as a lower integral. -/
theorem eLpNorm_ennreal_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) {r : ℝ≥0} (hr : r ≠ 0) :
    eLpNorm f r μ = (∫⁻ x, f x ^ (r : ℝ) ∂μ) ^ (1 / (r : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr) ENNReal.coe_ne_top
    hf.aestronglyMeasurable]
  simp

/-- The product potential on a time slice: HLS kernel in `x`, then the kernel in `t`. -/
theorem prodPotential_eq (β γ : ℝ) {g : 𝕏 → ℝ≥0∞} (hg : Measurable g) (x : 𝔼) (t : ℝ) :
    prodPotential β γ g (x, t) =
      ∫⁻ s, ‖t - s‖ₑ ^ (γ - 1) * rieszPotential volume β (fun y => g (y, s)) x := by
  unfold prodPotential
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by fun_prop)]
  refine lintegral_congr fun s => ?_
  rw [rieszPotential_def, finrank_euclideanSpace_fin, ← lintegral_const_mul _ (by fun_prop)]
  simp only [eNorm_eq_self]

theorem rpow_one_div_rpow {a : ℝ≥0∞} {r : ℝ} (hr : r ≠ 0) : (a ^ (1 / r)) ^ r = a := by
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr, ENNReal.rpow_one]

theorem rpow_rpow_one_div {a : ℝ≥0∞} {r : ℝ} (hr : r ≠ 0) : (a ^ r) ^ (1 / r) = a := by
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hr, ENNReal.rpow_one]

/-- The `L^r` norms of the time slices of a measurable function form a measurable function. -/
theorem measurable_eLpNorm_slice {g : 𝕏 → ℝ≥0∞} (hg : Measurable g) {r : ℝ≥0} (hr : r ≠ 0) :
    Measurable fun s : ℝ => eLpNorm (fun y : 𝔼 => g (y, s)) r volume := by
  have hm : Measurable fun s : ℝ => (∫⁻ y : 𝔼, g (y, s) ^ (r : ℝ)) ^ (1 / (r : ℝ)) :=
    (Measurable.lintegral_prod_left' (hg.pow_const _)).pow_const _
  convert hm using 2 with s
  exact eLpNorm_ennreal_eq (by fun_prop) hr

/-- The `L^r` norm on `ℝⁿ⁺¹` of a nonnegative measurable function through its time slices. -/
theorem eLpNorm_eq_slices {g : 𝕏 → ℝ≥0∞} (hg : Measurable g) {r : ℝ≥0} (hr : r ≠ 0) :
    eLpNorm g r volume =
      eLpNorm (fun s : ℝ => eLpNorm (fun y : 𝔼 => g (y, s)) r volume) r volume := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hs : ∀ s : ℝ, eLpNorm (fun y : 𝔼 => g (y, s)) r volume =
      (∫⁻ y, g (y, s) ^ (r : ℝ)) ^ (1 / (r : ℝ)) := fun s =>
    eLpNorm_ennreal_eq (by fun_prop) hr
  have hm : Measurable fun s : ℝ => (∫⁻ y : 𝔼, g (y, s) ^ (r : ℝ)) ^ (1 / (r : ℝ)) :=
    (Measurable.lintegral_prod_left' (hg.pow_const _)).pow_const _
  simp_rw [hs]
  rw [eLpNorm_ennreal_eq hg.aemeasurable hr, eLpNorm_ennreal_eq hm.aemeasurable hr]
  simp_rw [rpow_one_div_rpow hr0]
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by fun_prop)]

/-- **Fractional integration with the product kernel.** For `0 < γ`, `1 < p` and
`1/q = 1/p − γ`, `q ≠ 0`, the potential with kernel `|x − y|^{nγ − n} |t − s|^{γ − 1}` is
bounded from `L^p(ℝⁿ⁺¹)` to `L^q(ℝⁿ⁺¹)`. -/
theorem exists_eLpNorm_prodPotential_le (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) {p q : ℝ≥0}
    (hp : 1 < p) (hq : q ≠ 0) (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - γ) :
    ∃ C : ℝ≥0, ∀ g : 𝕏 → ℝ≥0∞, Measurable g →
      eLpNorm (prodPotential (n * γ) γ g) q volume ≤ C * eLpNorm g p volume := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_rieszPotential_le (E := 𝔼) (F := ℝ≥0∞) volume
    (α := n * γ) (q := q) (by positivity) hp
    (by rw [finrank_euclideanSpace_fin, hpq, mul_div_cancel_left₀ _ hn0])
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_rieszPotential_le (E := ℝ) (F := ℝ≥0∞) volume
    (α := γ) (q := q) hγ hp (by rw [finrank_self]; simpa using hpq)
  refine ⟨C₁ * C₂, fun g hg => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast pos_iff_ne_zero.2 hq
  have hq1 : (1 : ℝ) ≤ q := by
    have h1 : (q : ℝ)⁻¹ ≤ 1 := by
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
      linarith
    rwa [inv_le_one₀ hq0] at h1
  set P := prodPotential (n * γ) γ g
  have hPm : Measurable P := measurable_prodPotential _ _ hg
  set h : ℝ → ℝ≥0∞ := fun s => eLpNorm (fun y : 𝔼 => g (y, s)) p volume
  -- Step 1: each time slice of `P` is bounded by the potential in `t` of `h`
  have hstep : ∀ t, eLpNorm (fun x => P (x, t)) q volume ≤
      C₁ * rieszPotential volume γ h t := by
    intro t
    set f : 𝔼 → ℝ → ℝ≥0∞ := fun x s =>
      ‖t - s‖ₑ ^ (γ - 1) * rieszPotential volume (n * γ) (fun y => g (y, s)) x
    have hR : Measurable fun z : 𝔼 × ℝ =>
        rieszPotential volume (n * γ) (fun y => g (y, z.2)) z.1 := by
      have hk : Measurable fun z : (𝔼 × ℝ) × 𝔼 =>
          ‖z.1.1 - z.2‖ₑ ^ (n * γ - finrank ℝ 𝔼) * ‖g (z.2, z.1.2)‖ₑ := by fun_prop
      simp only [rieszPotential_def]
      exact hk.lintegral_prod_right'
    have hfm : Measurable (Function.uncurry f) :=
      (by fun_prop : Measurable fun z : 𝔼 × ℝ => ‖t - z.2‖ₑ ^ (γ - 1)).mul hR
    have hPt : (fun x => P (x, t)) = fun x => ∫⁻ s, f x s := by
      funext x; exact prodPotential_eq _ _ hg x t
    have hRs : ∀ s, Measurable fun x => rieszPotential volume (n * γ) (fun y => g (y, s)) x :=
      fun s => hR.comp (measurable_id.prodMk measurable_const)
    calc eLpNorm (fun x => P (x, t)) q volume
        = (∫⁻ x, (∫⁻ s, f x s) ^ (q : ℝ)) ^ (1 / (q : ℝ)) := by
          rw [hPt]; exact eLpNorm_ennreal_eq hfm.lintegral_prod_right'.aemeasurable hq
      _ ≤ ∫⁻ s, (∫⁻ x, f x s ^ (q : ℝ)) ^ (1 / (q : ℝ)) :=
          lintegral_Lp_lintegral_le hfm.aemeasurable hq1
      _ ≤ ∫⁻ s, ‖t - s‖ₑ ^ (γ - 1) * (C₁ * h s) := by
          refine lintegral_mono fun s => ?_
          simp only [f]
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
          rw [lintegral_const_mul _ ((hRs s).pow_const _),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), rpow_rpow_one_div hq0.ne',
            ← eLpNorm_ennreal_eq (hRs s).aemeasurable hq]
          gcongr
          exact hC₁ _
      _ = C₁ * rieszPotential volume γ h t := by
          rw [rieszPotential_def, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          refine lintegral_congr fun s => ?_
          simp only [finrank_self, Nat.cast_one, eNorm_eq_self]
          ring
  -- Step 2: assemble over time
  have hhm : Measurable h := measurable_eLpNorm_slice hg (zero_lt_one.trans hp).ne'
  have hIm : AEMeasurable (rieszPotential volume γ h) volume :=
    aemeasurable_rieszPotential (by simpa using hhm.aemeasurable)
  calc eLpNorm P q volume
      = eLpNorm (fun t : ℝ => eLpNorm (fun x : 𝔼 => P (x, t)) q volume) q volume :=
        eLpNorm_eq_slices hPm hq
    _ ≤ eLpNorm (fun t => (C₁ : ℝ≥0∞) * rieszPotential volume γ h t) q volume :=
        eLpNorm_mono_eNorm (measurable_eLpNorm_slice hPm hq).aestronglyMeasurable
          fun t => by simpa using hstep t
    _ = C₁ * eLpNorm (rieszPotential volume γ h) q volume := by
        rw [eLpNorm_ennreal_eq (hIm.const_mul _) hq, eLpNorm_ennreal_eq hIm hq]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        rw [lintegral_const_mul'' _ (hIm.pow_const _),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), rpow_rpow_one_div hq0.ne']
    _ ≤ C₁ * (C₂ * eLpNorm h p volume) := by gcongr; exact hC₂ h
    _ = (C₁ * C₂ : ℝ≥0) * eLpNorm g p volume := by
        rw [eLpNorm_eq_slices hg (zero_lt_one.trans hp).ne', ENNReal.coe_mul, mul_assoc]

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
