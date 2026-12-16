/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SliceFourier
public import ReactionDiffusionLib.Krylov.Internal.Ch02.ODEEnergy
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.ModelOperator
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm

/-!
# Auxiliary results for Krylov, Lemma 2.1.1

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Chapter 2,
§1. Helper statements for the proof of Lemma 2.1.1:
* the pointwise norm `|u_x|` of the gradient (`gradNorm`);
* the bound `|a^{ij}(t)| ≤ κ⁻¹` for the coefficients of `L` and the resulting bound of `|Lu|`;
* Parseval's identity on `ℝ^{d+1}_T` for the functions of the class `C_0`;
* the passage from the Fourier side to the `L_2` norms of `u`, `D_i u`, `D_j D_i u`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Real

variable {d : ℕ}

/-- The pointwise norm `|u_x| = (Σ_i |D_i u|²)^{1/2}` of the gradient (Krylov, Preface, p. xiv:
"any fixed norm"). -/
noncomputable def gradNorm {X : Type*} (ux : Fin d → X → ℂ) (z : X) : ℝ :=
  Real.sqrt (∑ i, ‖ux i z‖ ^ 2)

/-- The coefficients of `L` are bounded: `|a^{ij}(t)| ≤ κ⁻¹` (cf. Krylov, Exercise 1.4.2). -/
theorem IsCh4Coeff.abs_entry_le {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) (t : ℝ) (i j : Fin d) : |a t i j| ≤ κ⁻¹ := by
  have hsym := ha.2.1 t i j
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  by_cases hij : i = j
  · subst hij
    have h1 := ha.2.2 t (Pi.single i 1)
    simp only [Pi.single_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    rw [_root_.abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · have hp := ha.2.2 t (Pi.single i 1 + Pi.single j 1)
    have hm := ha.2.2 t (Pi.single i 1 - Pi.single j 1)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] at hp hm
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, add_sq, sub_sq, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hp hm
    simp only [Ne.symm hij, ite_false] at hp hm
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hm1, hm2⟩ := hm
    rw [_root_.abs_le]
    constructor <;> nlinarith

/-- `|Lu| ≤ κ⁻¹ d² |u_xx|`. -/
theorem norm_modelOp_le {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (hκ : 0 < κ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    ‖modelOp a uxx z‖ ≤ κ⁻¹ * d ^ 2 * hessNorm uxx z := by
  have hterm : ∀ i j, ‖uxx i j z‖ ≤ hessNorm uxx z := by
    intro i j
    have h1 : ‖uxx i j z‖ ^ 2 ≤ ∑ k, ∑ l, ‖uxx k l z‖ ^ 2 :=
      (Finset.single_le_sum (f := fun l => ‖uxx i l z‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ l, ‖uxx k l z‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    simpa [hessNorm] using Real.abs_le_sqrt h1
  calc ‖modelOp a uxx z‖ ≤ ∑ i, ∑ j, ‖(a z.1 i j : ℂ) * uxx i j z‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, κ⁻¹ * hessNorm uxx z := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (ha.abs_entry_le hκ z.1 i j) (hterm i j) (norm_nonneg _)
          (inv_pos.2 hκ).le
    _ = κ⁻¹ * d ^ 2 * hessNorm uxx z := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- If `ofReal (c²) x² ≤ y²` then `ofReal c * x ≤ y`. -/
theorem ofReal_mul_le_of_sq_le {c : ℝ} (hc : 0 ≤ c) {x y : ℝ≥0∞}
    (h : ENNReal.ofReal (c ^ 2) * x ^ 2 ≤ y ^ 2) : ENNReal.ofReal c * x ≤ y := by
  rw [ENNReal.ofReal_pow hc, ← mul_pow] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

/-- A finite family of multiples `σ_k U` with `c Σ |σ_k|² ≤ M` satisfies
`c Σ |σ_k U|² ≤ M |U|²`. -/
theorem sum_symbol_le {ι : Type*} [Fintype ι] {c M : ℝ} (hc : 0 ≤ c) (σ : ι → ℂ) (U : ℂ)
    (h : c * ∑ k, ‖σ k‖ ^ 2 ≤ M) :
    ENNReal.ofReal c * ∑ k, ‖σ k * U‖ₑ ^ 2 ≤ ENNReal.ofReal M * ‖U‖ₑ ^ 2 := by
  simp_rw [eNorm_mul, mul_pow, ← Finset.sum_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  simp_rw [eNorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _), ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/-- **Parseval's identity on `ℝ^{d+1}_T`** for a measurable `g` whose time slices are continuous
with compact support. -/
theorem lintegral_fxs_sq_eq {T : WithBot ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}
    (hgm : AEMeasurable (fun z => ‖g z‖ₑ ^ 2) (volume.restrict (halfSpace d T)))
    (hĝm : AEMeasurable (fun z => ‖fxs g z‖ₑ ^ 2) (volume.restrict (halfSpace d T)))
    (hs : ∀ t ∈ halfLine T, Continuous (fun x => g (t, x)) ∧
      HasCompactSupport (fun x => g (t, x))) :
    ∫⁻ z in halfSpace d T, ‖fxs g z‖ₑ ^ 2 = ∫⁻ z in halfSpace d T, ‖g z‖ₑ ^ 2 := by
  rw [← lintegral_fxs_sq hgm hs]
  rw [volume_restrict_halfSpace] at hĝm ⊢
  exact lintegral_prod _ hĝm

theorem IsC0On.aemeasurable_sq {T : WithBot ℝ} {R : ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsC0On (halfSpace d T) R g) :
    AEMeasurable (fun z => ‖g z‖ₑ ^ 2) (volume.restrict (halfSpace d T)) :=
  ((hg.1.aestronglyMeasurable (isOpen_halfSpace d T).measurableSet).eNorm).pow_const 2

theorem IsC0On.aemeasurable_fxs_sq {T : WithBot ℝ} {R : ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsC0On (halfSpace d T) R g) :
    AEMeasurable (fun z => ‖fxs g z‖ₑ ^ 2) (volume.restrict (halfSpace d T)) :=
  ((hg.continuousOn_fxs.aestronglyMeasurable
    (isOpen_halfSpace d T).measurableSet).eNorm).pow_const 2

/-- Parseval's identity on `ℝ^{d+1}_T` for the class `C_0`. -/
theorem IsC0On.lintegral_fxs_sq {T : WithBot ℝ} {R : ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsC0On (halfSpace d T) R g) :
    ∫⁻ z in halfSpace d T, ‖fxs g z‖ₑ ^ 2 = ∫⁻ z in halfSpace d T, ‖g z‖ₑ ^ 2 :=
  lintegral_fxs_sq_eq hg.aemeasurable_sq hg.aemeasurable_fxs_sq fun _ ht =>
    ⟨hg.slice_continuous ht, hg.slice_hasCompactSupport ht⟩

/-- **From the Fourier side to `L_2` norms.** For a finite family `g_k` of `C_0` functions with
`fxs g_k = σ_k(ξ) fxs u` on `ℝ^{d+1}_T` and `c Σ_k |σ_k(ξ)|² ≤ M(ξ)`:
`c Σ_k ‖g_k‖²_{L_2(ℝ^{d+1}_T)} ≤ ∫ M(ξ) |fxs u|²`. -/
theorem family_bound {T : WithBot ℝ} {R : ℝ} {ι : Type*} [Fintype ι]
    {g : ι → ℝ × (Fin d → ℝ) → ℂ} (hg : ∀ k, IsC0On (halfSpace d T) R (g k))
    {u : ℝ × (Fin d → ℝ) → ℂ} {c : ℝ} (hc : 0 ≤ c) {M : (Fin d → ℝ) → ℝ}
    (σ : ι → (Fin d → ℝ) → ℂ) (hσ : ∀ k, ∀ z ∈ halfSpace d T, fxs (g k) z = σ k z.2 * fxs u z)
    (hcM : ∀ ξ, c * ∑ k, ‖σ k ξ‖ ^ 2 ≤ M ξ) :
    ENNReal.ofReal c * ∑ k, ∫⁻ z in halfSpace d T, ‖g k z‖ₑ ^ 2 ≤
      ∫⁻ z in halfSpace d T, ENNReal.ofReal (M z.2) * ‖fxs u z‖ₑ ^ 2 := by
  simp_rw [← fun k => (hg k).lintegral_fxs_sq]
  rw [← lintegral_finsetSum' _ fun k _ => (hg k).aemeasurable_fxs_sq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (isOpen_halfSpace d T).measurableSet fun z hz => ?_
  simp_rw [hσ _ z hz]
  exact sum_symbol_le hc _ _ (hcM z.2)

end ReactionDiffusionLib.Krylov

end
