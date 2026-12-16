/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Dense
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_1_6p
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_2_8

/-!
# Solvability in `W^{1,2}_p(ℝ^{d+1})` by the method of continuity

Krylov, GSM 96, proof of Theorem 4.3.8 (p. 109): "By Theorem 2.1.6 the set
`(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` is dense in `𝓛_p(ℝ^{d+1})`. Therefore, if we knew that the a
priori estimate (7) holds, we could first conclude that equation (6) is solvable for `L = Δ` as
in Theorems 1.3.16 and after that for arbitrary `L` under consideration by using the method of
continuity."

Given `TestEst d κ p` (the estimate for test functions):

* `exists_tendsto_testElemP`: test functions are dense in `W^{1,2}_p(ℝ^{d+1})`;
* `exists_norm_le_opXP`: the bound `‖x‖ ≤ C‖(L + ∂_t − λ)x‖` on `W^{1,2}_p(ℝ^{d+1})`;
* `surjective_opXP`: `L + ∂_t − λ` maps `W^{1,2}_p(ℝ^{d+1})` onto `L_p(ℝ^{d+1})` (Δ first, by
  closed dense range; then the method of continuity, PaperLib's `TauCeti.PDE.method_of_continuity`);
* `est7_whole`: the estimate (7) on `W^{1,2}_p(ℝ^{d+1})` with `N` independent of `λ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ}

theorem isCh4Coeff_const_one (hκ : 0 < κ ∧ κ < 1) :
    IsCh4Coeff κ (fun _ : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨fun i j => aemeasurable_const, fun t i j => ?_, fun t ξ => ?_⟩
  · simp [Matrix.one_apply, eq_comm]
  · have h : ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j = ∑ i, ξ i ^ 2 := by
      simp [Matrix.one_apply, sq]
    have h0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h]
    refine ⟨by nlinarith, ?_⟩
    have : 1 ≤ κ⁻¹ := one_le_inv_iff₀.2 ⟨hκ.1, hκ.2.le⟩
    nlinarith

/-- `(∂_t + Δ − λ)` of test elements is dense in `L_p(ℝ^{d+1})`. -/
theorem exists_testElemP_near (hκ : 0 < κ ∧ κ < 1) (hpt : p ≠ ∞) {lam : ℝ} (hlam : 0 < lam)
    (f : LpT d p ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℝ × (Fin d → ℝ) → ℂ) (hφ : IsTestC φ),
      dist (opXP (isCh4Coeff_const_one hκ) hκ.1 lam (testElemP (p := p) hφ ⊥)) f < ε := by
  have hf : MemLp (f : ℝ × (Fin d → ℝ) → ℂ) p volume :=
    (Lp.memLp f).mono_measure (le_of_eq volume_restrict_halfSpace_bot.symm)
  obtain ⟨φ, hφ1, hφ2, hlt⟩ := krylov_thm_2_1_6_lp d hlam Fact.out hpt.lt_top _ hf (ε := ε / 2)
    (by positivity)
  refine ⟨φ, ⟨hφ1, hφ2⟩, ?_⟩
  rw [Lp.dist_def]
  have hfin : eLpNorm (⇑(opXP (isCh4Coeff_const_one hκ) hκ.1 lam (testElemP (p := p)
      ⟨hφ1, hφ2⟩ ⊥)) - ⇑f) p (volume.restrict (halfSpace d ⊥)) ≠ ⊤ :=
    ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_ne_top
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_).trans_lt (half_lt_self hε)
  refine (le_of_eq (eLpNorm_congr_ae ?_)).trans ((eLpNorm_mono_measure _
    Measure.restrict_le_self).trans hlt.le)
  filter_upwards [coeFn_opXP_testElemP (p := p) (isCh4Coeff_const_one hκ) hκ.1 lam
    ⟨hφ1, hφ2⟩ ⊥] with z h1
  simp only [Pi.sub_apply, h1, modelOp_one]
  ring

/-- **Density of test functions in `W^{1,2}_p(ℝ^{d+1})`**, given `TestEst d κ p`. -/
theorem exists_tendsto_testElemP (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ∞)
    (hT : TestEst d κ p) {lam : ℝ} (hlam : 0 < lam) (y : WSubP d p ⊥) :
    ∃ (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ) (hφ : ∀ n, IsTestC (φ n)),
      Tendsto (fun n => testElemP (p := p) (hφ n) ⊥) atTop (𝓝 y) := by
  have hδ := isCh4Coeff_const_one (d := d) hκ
  obtain ⟨C, hC, hb⟩ := exists_norm_testElemP_le hκ.1 hp hpt hT hlam
  set A := opXP (p := p) (T := ⊥) hδ hκ.1 lam
  set f := A y
  have hn := fun n : ℕ => exists_testElemP_near (p := p) hκ hpt hlam f
    (Nat.one_div_pos_of_nat (n := n))
  choose φ hφ hφf using hn
  set x : ℕ → WSubP d p ⊥ := fun n => testElemP (hφ n) ⊥
  have hAx : Tendsto (fun n => A (x n)) atTop (𝓝 f) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hφf n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hxc : CauchySeq x := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hAx.cauchySeq (ε / C) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have e : x m - x n = testElemP ((hφ m).sub (hφ n)) ⊥ := (testElemP_sub _ _ _).symm
    rw [dist_eq_norm, e]
    refine (hb _ hδ _ ((hφ m).sub (hφ n))).trans_lt ?_
    rw [← e, map_sub, ← dist_eq_norm]
    calc C * dist (A (x m)) (A (x n)) < C * (ε / C) := by gcongr; exact hN m hm n hn
      _ = ε := by field_simp
  have := completeSpace_WSubP (d := d) (T := ⊥) hpt
  obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hxc
  have hA0 : A x0 = f := tendsto_nhds_unique ((A.continuous.tendsto x0).comp hx0) hAx
  have hxy : x0 = y := by
    have h0 := eq_zero_of_opXP_eq_zero hκ.1 hδ hlam hp hpt (x0 - y)
      (by rw [map_sub, hA0, sub_self])
    exact sub_eq_zero.1 h0
  exact ⟨φ, hφ, hxy ▸ hx0⟩

/-- **The bound `‖x‖ ≤ C ‖(L + ∂_t − λ)x‖` on `W^{1,2}_p(ℝ^{d+1})`**, given `TestEst d κ p`. -/
theorem exists_norm_le_opXP (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ∞)
    (hT : TestEst d κ p) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ → Matrix (Fin d) (Fin d) ℝ) (hb : IsCh4Coeff κ b)
      (y : WSubP d p ⊥), ‖y‖ ≤ C * ‖opXP hb hκ.1 lam y‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_testElemP_le hκ.1 hp hpt hT hlam
  refine ⟨C, hC, fun b hb' y => ?_⟩
  obtain ⟨φ, hφ, hlim⟩ := exists_tendsto_testElemP hκ hp hpt hT hlam y
  exact le_of_tendsto_of_tendsto' ((continuous_norm.tendsto y).comp hlim)
    ((continuous_const.mul (continuous_norm.comp (opXP hb' hκ.1 lam).continuous)).tendsto y
      |>.comp hlim) fun n => hb b hb' _ (hφ n)

/-- **Solvability in `W^{1,2}_p(ℝ^{d+1})`**, given `TestEst d κ p`: `L + ∂_t − λ` is onto. -/
theorem surjective_opXP (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ∞) (hT : TestEst d κ p)
    {lam : ℝ} (hlam : 0 < lam) {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) :
    Function.Surjective (opXP (p := p) (T := ⊥) ha hκ.1 lam) := by
  have hδ := isCh4Coeff_const_one (d := d) hκ
  have := completeSpace_WSubP (d := d) (T := ⊥) hpt
  obtain ⟨C, hC, hbd⟩ := exists_norm_le_opXP hκ hp hpt hT hlam
  have hsurj₀ : Function.Surjective (opXP (p := p) (T := ⊥) hδ hκ.1 lam) := by
    refine surjective_of_bound_of_denseRange _ hC (hbd _ hδ) ?_
    refine Metric.denseRange_iff.2 fun f ε hε => ?_
    obtain ⟨φ, hφ, h⟩ := exists_testElemP_near (p := p) hκ hpt hlam f hε
    exact ⟨_, by rw [dist_comm]; exact h⟩
  have hmin : min κ 1 = κ := min_eq_left hκ.2.le
  refine TauCeti.PDE.method_of_continuity _ _ hC (fun τ hτ x => ?_) hsurj₀
  have hτc : IsCh4Coeff κ (coeffHom a τ) := hmin ▸ isCh4Coeff_coeffHom ha hκ.1 hτ
  have e : ((1 - τ) • opXP (p := p) (T := ⊥) hδ hκ.1 lam + τ • opXP ha hκ.1 lam :
      WSubP d p ⊥ →L[ℝ] LpT d p ⊥) x = opXP hτc hκ.1 lam x := by
    refine Lp.ext ?_
    simp only [add_apply, smul_apply, opXP,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    filter_upwards [Lp.coeFn_add ((1 - τ) • opLP (p := p) (T := ⊥) hδ hκ.1 lam x.1)
        (τ • opLP (p := p) (T := ⊥) ha hκ.1 lam x.1),
      Lp.coeFn_smul (1 - τ) (opLP (p := p) (T := ⊥) hδ hκ.1 lam x.1),
      Lp.coeFn_smul τ (opLP (p := p) (T := ⊥) ha hκ.1 lam x.1),
      coeFn_opLP (p := p) (T := ⊥) hδ hκ.1 lam x.1, coeFn_opLP (p := p) (T := ⊥) ha hκ.1 lam x.1,
      coeFn_opLP (p := p) (T := ⊥) hτc hκ.1 lam x.1] with z h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, h6]
    simp only [heatExprP, modelOp_one, modelOp_coeffHom, Complex.real_smul]
    push_cast
    ring
  rw [e]
  exact hbd _ hτc x

/-- **Solvability in `W^{1,2}_p(ℝ^{d+1})` (function form)**, given `TestEst d κ p`. -/
theorem solv_whole (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p) (hpt : p ≠ ∞) (hT : TestEst d κ p)
    {lam : ℝ} (hlam : 0 < lam) {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict (halfSpace d ⊥))) :
    ∃ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev p (halfSpace d ⊥) u ut ux uxx ∧
        ∀ᵐ z ∂(volume.restrict (halfSpace d ⊥)),
          modelOp a uxx z + ut z - (lam : ℂ) * u z = f z := by
  obtain ⟨⟨x, hx⟩, hxf⟩ := surjective_opXP hκ hp hpt hT hlam ha (hf.toLp f)
  refine ⟨_, _, _, _, hx, ?_⟩
  have h := coeFn_opLP (p := p) (T := ⊥) ha hκ.1 lam x
  simp only [opXP, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hxf
  rw [hxf] at h
  filter_upwards [h, hf.coeFn_toLp] with z h1 h2
  rw [← h2, h1]
  rfl

end ReactionDiffusionLib.Krylov.Ch04b

end
