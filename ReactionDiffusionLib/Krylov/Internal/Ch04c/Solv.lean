/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04c.DenseE
public import ReactionDiffusionLib.Krylov.Internal.Ch04c.Est8
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Surj

/-!
# Solvability in `W^2_p(ℝ^d)` by the method of continuity

Krylov, GSM 96, Theorem 4.3.8(ii) (p. 109): "for any `f ∈ L_p` there is a unique `u ∈ W^2_p` such
that `Lu − λu = f`". As in part (i) (`Internal/Ch04b/Surj.lean`):

* `exists_norm_le_opE`: the bound `‖x‖ ≤ C‖(L − λ)x‖` on `W^2_p(ℝ^d)`, from the estimate (8)
  (`est8`) and the interpolation inequality (`eLpNorm_ux_le_W2p`);
* `surjective_opE`: `Δ − λ` is onto (closed dense range, `denseRange_opE_one`), and then `L − λ`
  by the method of continuity (`TauCeti.PDE.method_of_continuity`);
* `solv_ell`: the function form.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04c

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ}

omit [Fact (1 ≤ p)] in
theorem eLpNorm_eq_ofReal_normE (F : LpE d p) :
    eLpNorm (F : (Fin d → ℝ) → ℂ) p volume = ENNReal.ofReal ‖F‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]

/-- **The bound `‖x‖ ≤ C ‖(L − λ)x‖` on `W^2_p(ℝ^d)`.** -/
theorem exists_norm_le_opE (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ∞) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Matrix (Fin d) (Fin d) ℝ), IsCh4Coeff κ (fun _ => B) →
      ∀ x : ESub d p, ‖x‖ ≤ C * ‖opE B lam x‖ := by
  obtain ⟨N, hN⟩ := est8 (d := d) hκ hp hpt.lt_top
  set K : ℝ := (N : ℝ)
  have hK : 0 ≤ K := N.coe_nonneg
  refine ⟨K * (2 / lam + 1) + 1, by positivity, fun B hB x => ?_⟩
  obtain ⟨⟨u, ux, uxx⟩, hx⟩ := x
  change IsW2pSobolev p _ _ _ at hx
  set R := ‖opE B lam ⟨(u, ux, uxx), hx⟩‖
  have hR0 : 0 ≤ R := norm_nonneg _
  have hRe : eLpNorm (fun y => constOp B (fun i j => (uxx i j : (Fin d → ℝ) → ℂ)) y -
      (lam : ℂ) * (u : (Fin d → ℝ) → ℂ) y) p volume = ENNReal.ofReal R := by
    rw [← eLpNorm_eq_ofReal_normE]
    exact (eLpNorm_congr_ae (coeFn_opLE (p := p) B lam (u, ux, uxx))).symm
  have h8 := hN B hB lam hlam _ _ _ hx
  rw [hRe] at h8
  have hNR : (N : ℝ≥0∞) * ENNReal.ofReal R = ENNReal.ofReal (K * R) := by
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_coe_nnreal]
  rw [hNR] at h8
  have hH := le_add_right (le_refl (eLpNorm (hessNorm fun i j => (uxx i j : _ → ℂ)) p volume))
    |>.trans h8
  have hU := (le_add_left (le_refl (ENNReal.ofReal lam * eLpNorm (u : _ → ℂ) p volume))).trans h8
  rw [eLpNorm_eq_ofReal_normE, ← ENNReal.ofReal_mul hlam.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hU
  have hc : ∀ i j, ‖uxx i j‖ ≤ K * R := fun i j => by
    have h1 : eLpNorm (uxx i j : (Fin d → ℝ) → ℂ) p volume ≤
        eLpNorm (hessNorm fun i j => (uxx i j : _ → ℂ)) p volume := by
      refine eLpNorm_mono_real (Lp.aestronglyMeasurable _) fun z => ?_
      exact norm_entry_le_hessNorm (fun i j => (uxx i j : _ → ℂ)) z i j
    have h2 := h1.trans hH
    rwa [eLpNorm_eq_ofReal_normE, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have ha : ‖u‖ ≤ K * R / lam := by
    rw [le_div_iff₀ hlam]
    linarith
  have hb : ∀ i, ‖ux i‖ ≤ 2 * (K * R / lam) + K * R := fun i => by
    have h1 := eLpNorm_ux_le_W2p hp hpt hx i
    rw [eLpNorm_eq_ofReal_normE, eLpNorm_eq_ofReal_normE, eLpNorm_eq_ofReal_normE,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith [hc i i]
  have hKR : K * R / lam ≤ K * R * (2 / lam) := by
    rw [div_le_iff₀ hlam]
    have : K * R * (2 / lam) * lam = 2 * (K * R) := by field_simp
    rw [this]
    nlinarith [mul_nonneg hK hR0]
  have e : (K * (2 / lam + 1) + 1) * R = 2 * (K * R / lam) + K * R + R := by
    field_simp
  have hCR : 0 ≤ (K * (2 / lam + 1) + 1) * R := by positivity
  have hkr : 0 ≤ K * R := mul_nonneg hK hR0
  have hkr' : 0 ≤ K * R / lam := by positivity
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hCR).2 fun i => ?_,
    (pi_norm_le_iff_of_nonneg hCR).2 fun i => (pi_norm_le_iff_of_nonneg hCR).2 fun j => ?_⟩⟩
  · change ‖u‖ ≤ _
    linarith
  · change ‖ux i‖ ≤ _
    linarith [hb i]
  · change ‖uxx i j‖ ≤ _
    linarith [hc i j]

theorem constOp_combo (A : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) :
    constOp ((1 - τ) • (1 : Matrix (Fin d) (Fin d) ℝ) + τ • A) uxx y =
      ((1 - τ : ℝ) : ℂ) * constOp 1 uxx y + (τ : ℂ) * constOp A uxx y := by
  simp only [constOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem opE_combo (A : Matrix (Fin d) (Fin d) ℝ) (lam τ : ℝ) (x : ESub d p) :
    ((1 - τ) • opE (p := p) 1 lam + τ • opE A lam : ESub d p →L[ℝ] LpE d p) x =
      opE ((1 - τ) • (1 : Matrix (Fin d) (Fin d) ℝ) + τ • A) lam x := by
  refine Lp.ext ?_
  simp only [add_apply, smul_apply, opE,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  filter_upwards [Lp.coeFn_add ((1 - τ) • opLE (p := p) 1 lam x.1) (τ • opLE (p := p) A lam x.1),
    Lp.coeFn_smul (1 - τ) (opLE (p := p) 1 lam x.1), Lp.coeFn_smul τ (opLE (p := p) A lam x.1),
    coeFn_opLE (p := p) 1 lam x.1, coeFn_opLE (p := p) A lam x.1,
    coeFn_opLE (p := p) ((1 - τ) • (1 : Matrix (Fin d) (Fin d) ℝ) + τ • A) lam x.1]
    with z h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, h6]
  simp only [ellExpr, constOp_combo, Complex.real_smul]
  push_cast
  ring

/-- **Solvability in `W^2_p(ℝ^d)`**: `L − λ` is onto. -/
theorem surjective_opE (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ∞) {lam : ℝ}
    (hlam : 0 < lam) {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsCh4Coeff κ (fun _ => A)) :
    Function.Surjective (opE (d := d) (p := p) A lam) := by
  have hδ : IsCh4Coeff κ (fun _ : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    Ch04b.isCh4Coeff_const_one hκ
  have := completeSpace_ESub (d := d) (p := p)
  obtain ⟨C, hC, hbd⟩ := exists_norm_le_opE (d := d) hκ hp hpt hlam
  have hsurj₀ : Function.Surjective (opE (d := d) (p := p) 1 lam) :=
    surjective_of_bound_of_denseRange _ hC (hbd _ hδ) (denseRange_opE_one hlam hpt)
  have hmin : min κ 1 = κ := min_eq_left hκ.2.le
  refine TauCeti.PDE.method_of_continuity _ _ hC (fun τ hτ x => ?_) hsurj₀
  have hτc : IsCh4Coeff κ (fun _ : ℝ => (1 - τ) • (1 : Matrix (Fin d) (Fin d) ℝ) + τ • A) :=
    hmin ▸ isCh4Coeff_coeffHom hA hκ.1 hτ
  rw [opE_combo]
  exact hbd _ hτc x

/-- **Solvability in `W^2_p(ℝ^d)` (function form).** -/
theorem solv_ell (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ∞) {lam : ℝ} (hlam : 0 < lam)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsCh4Coeff κ (fun _ => A))
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f p volume) :
    ∃ (u : (Fin d → ℝ) → ℂ) (ux : Fin d → (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ),
      IsW2pSobolev p u ux uxx ∧ ∀ᵐ x ∂volume, constOp A uxx x - (lam : ℂ) * u x = f x := by
  obtain ⟨⟨x, hx⟩, hxf⟩ := surjective_opE hκ hp hpt hlam hA (hf.toLp f)
  refine ⟨_, _, _, hx, ?_⟩
  have h := coeFn_opLE (p := p) A lam x
  simp only [opE, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hxf
  rw [hxf] at h
  filter_upwards [h, hf.coeFn_toLp] with z h1 h2
  rw [← h2, h1]
  rfl

end ReactionDiffusionLib.Krylov.Ch04c

end
