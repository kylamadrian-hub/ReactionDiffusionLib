/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Surj

/-!
# The estimate (7) on `W^{1,2}_p(ℝ^{d+1})` with `N` independent of `λ`

Krylov, GSM 96, Theorem 4.3.8 (p. 109), estimate (7): "for an `N = N(d, κ, p)` and any `u`
[...] `‖u_t‖ + ‖u_xx‖ + λ‖u‖ ≤ N ‖Lu + u_t − λu‖`". Case `p > 2` (p. 109): "By Theorem 7
`‖u_xx‖ + ‖u_t‖ ≤ N‖Lu + u_t − λu‖ + Nλ‖u‖` and it only remains to notice that by Lemma 2.2.11
`λ‖u‖ ≤ ‖Lu + u_t − λu‖` (9)." Given `TestEst d κ p`, this is proved for test functions
(`test_est7`) and extended to `W^{1,2}_p(ℝ^{d+1})` by the density of test functions
(`est7_whole`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ} {κ : ℝ}

/-- **(7) for test functions**, `N` independent of `λ`. -/
theorem test_est7 (hκ : 0 < κ) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) (hT : TestEst d κ p) :
    ∃ N : ℝ≥0, ∀ b : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ b → ∀ lam : ℝ, 0 < lam →
      ∀ φ : ℝ × (Fin d → ℝ) → ℂ, IsTestC φ →
        eLpNorm (dTcF φ) p volume + (∑ i, ∑ j, eLpNorm (dXXcF φ i j) p volume) +
            ENNReal.ofReal lam * eLpNorm φ p volume ≤
          N * eLpNorm (fun z => modelOp b (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) p volume := by
  obtain ⟨N0, hN⟩ := hT
  set K := ENNReal.ofReal (κ⁻¹ * d ^ 2)
  set cE : ℝ≥0∞ := (2 + K * 2 * N0) + (d : ℝ≥0∞) * d * (2 * N0) + 1
  have hcE : cE ≠ ∞ := by simp only [cE, K]; finiteness
  refine ⟨cE.toNNReal, fun b hb lam hlam φ hφ => ?_⟩
  rw [ENNReal.coe_toNNReal hcE]
  set g := fun z => modelOp b (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z
  set G := eLpNorm g p volume
  have hφW := hφ.isW12pSobolevP p (halfSpace d ⊥)
  have E0 : ENNReal.ofReal lam * eLpNorm φ p volume ≤ G := by
    have h := dissip_W12p hκ hb hlam hp hpt hφW
    simpa only [volume_restrict_halfSpace_bot] using h
  have hlamE : ‖(lam : ℂ)‖ₑ = ENNReal.ofReal lam := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hheat : heatF b φ = g + (lam : ℂ) • φ := by
    funext z; simp only [heatF, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have E2 : eLpNorm (heatF b φ) p volume ≤ 2 * G := by
    rw [hheat]
    refine (eLpNorm_add_le hp.le).trans ?_
    rw [eLpNorm_const_smul, hlamE, two_mul]
    exact add_le_add le_rfl E0
  have E3 : eLpNorm (hessNorm (dXXcF φ)) p volume ≤ 2 * N0 * G := by
    refine (hN b hb φ hφ).trans ?_
    calc (N0 : ℝ≥0∞) * eLpNorm (heatF b φ) p volume ≤ N0 * (2 * G) := by gcongr
      _ = 2 * N0 * G := by ring
  have E4 : ∀ i j, eLpNorm (dXXcF φ i j) p volume ≤ 2 * N0 * G := fun i j =>
    (eLpNorm_mono_real (g := hessNorm (dXXcF φ))
      ((hφ.hess i j).memLp p volume).aestronglyMeasurable fun z =>
        norm_entry_le_hessNorm _ z i j).trans E3
  have EL : eLpNorm (fun z => modelOp b (dXXcF φ) z) p volume ≤ K * (2 * N0 * G) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := hessNorm (dXXcF φ)) (c := κ⁻¹ * d ^ 2)
      (aestronglyMeasurable_modelOp_vol hb fun i j =>
        ((hφ.hess i j).memLp p volume).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_) p).trans ?_
    · exact (norm_modelOp_le hb hκ _ z).trans_eq (by
        rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ hessNorm (dXXcF φ) z from Real.sqrt_nonneg _)])
    · gcongr
  have E5 : eLpNorm (dTcF φ) p volume ≤ (2 + K * 2 * N0) * G := by
    have e : dTcF φ = g - (fun z => modelOp b (dXXcF φ) z) + (lam : ℂ) • φ := by
      funext z; simp only [g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    refine (eLpNorm_add_le hp.le).trans ?_
    rw [eLpNorm_const_smul, hlamE]
    refine (add_le_add (eLpNorm_sub_le hp.le) E0).trans ?_
    calc G + eLpNorm (fun z => modelOp b (dXXcF φ) z) p volume + G ≤
          G + K * (2 * N0 * G) + G := by gcongr
      _ = (2 + K * 2 * N0) * G := by ring
  have ES : ∑ i, ∑ j, eLpNorm (dXXcF φ i j) p volume ≤ (d : ℝ≥0∞) * d * (2 * N0) * G := by
    calc ∑ i, ∑ j, eLpNorm (dXXcF φ i j) p volume ≤ ∑ _i : Fin d, ∑ _j : Fin d, 2 * N0 * G :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => E4 i j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
  calc eLpNorm (dTcF φ) p volume + (∑ i, ∑ j, eLpNorm (dXXcF φ i j) p volume) +
        ENNReal.ofReal lam * eLpNorm φ p volume ≤
      (2 + K * 2 * N0) * G + (d : ℝ≥0∞) * d * (2 * N0) * G + 1 * G := by
        rw [one_mul]; gcongr
    _ = cE * G := by simp only [cE]; ring

/-- The element of `WSubP` given by `u ∈ W^{1,2}_p(ℝ^{d+1}_T)`. -/
noncomputable def toWSubP {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : WithBot ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) : WSubP d p T :=
  ⟨(hu.1.toLp u, hu.2.1.toLp ut, fun i => (hu.2.2.1 i).toLp _,
    fun i j => (hu.2.2.2.1 i j).toLp _),
    hu.congr_ae hu.1.coeFn_toLp.symm hu.2.1.coeFn_toLp.symm
      (fun i => (hu.2.2.1 i).coeFn_toLp.symm) fun i j => (hu.2.2.2.1 i j).coeFn_toLp.symm⟩

theorem coeFn_opXP_toWSubP {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : WithBot ℝ}
    {b : ℝ → Matrix (Fin d) (Fin d) ℝ} (hb : IsCh4Coeff κ b) (hκ : 0 < κ) (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) :
    ⇑(opXP hb hκ lam (toWSubP hu)) =ᵐ[volume.restrict (halfSpace d T)]
      fun z => modelOp b uxx z + ut z - (lam : ℂ) * u z := by
  have h4 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hu.2.2.2.1 i j).coeFn_toLp
  filter_upwards [coeFn_opLP (p := p) (T := T) hb hκ lam (toWSubP hu).1, hu.1.coeFn_toLp,
    hu.2.1.coeFn_toLp, h4] with z h1 h2 h3 h4
  simp only [opXP, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [h1]
  simp only [heatExprP, toWSubP]
  rw [h2, h3]
  simp only [modelOp, h4]

/-- **(7) on `W^{1,2}_p(ℝ^{d+1})`**, given `TestEst d κ p`; `N` is independent of `λ`. -/
theorem est7_whole (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞)
    (hT : TestEst d κ p) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev p (halfSpace d ⊥) u ut ux uxx →
        eLpNorm ut p (volume.restrict (halfSpace d ⊥)) +
            eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d ⊥)) +
            ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d ⊥)) ≤
          (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
            (volume.restrict (halfSpace d ⊥)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨N, hN⟩ := test_est7 hκ.1 hp hpt hT
  refine ⟨N, fun a ha lam hlam u ut ux uxx hu => ?_⟩
  set μ := volume.restrict (halfSpace d (⊥ : WithBot ℝ))
  set y := toWSubP hu
  set A := opXP (p := p) (T := ⊥) ha hκ.1 lam
  -- the continuous functional
  set Φ : WSubP d p ⊥ → ℝ := fun x => ‖(x : WAmbP d p ⊥).2.1‖ +
    (∑ i, ∑ j, ‖(x : WAmbP d p ⊥).2.2.2 i j‖) + lam * ‖(x : WAmbP d p ⊥).1‖
  have hΦc : Continuous Φ := by
    have hc : Continuous fun x : WSubP d p ⊥ => (x : WAmbP d p ⊥) := continuous_subtype_val
    refine ((continuous_norm.comp (continuous_fst.comp (continuous_snd.comp hc))).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_norm.comp ((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hc))))))).add
      (continuous_const.mul (continuous_norm.comp (continuous_fst.comp hc)))
  have hreal : ∀ {F : LpT d p ⊥}, eLpNorm (F : ℝ × (Fin d → ℝ) → ℂ) p μ = ENNReal.ofReal ‖F‖ :=
    fun {F} => eLpNorm_eq_ofReal_norm F
  -- the estimate for test elements
  have htest : ∀ (φ : ℝ × (Fin d → ℝ) → ℂ) (hφ : IsTestC φ),
      Φ (testElemP hφ ⊥) ≤ N * ‖A (testElemP hφ ⊥)‖ := by
    intro φ hφ
    have h := hN a ha lam hlam φ hφ
    have eG : eLpNorm (fun z => modelOp a (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) p volume =
        ENNReal.ofReal ‖A (testElemP hφ ⊥)‖ := by
      have e1 : eLpNorm (fun z => modelOp a (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) p volume =
          eLpNorm (fun z => modelOp a (dXXcF φ) z + dTcF φ z - (lam : ℂ) * φ z) p μ := by
        simp only [μ, volume_restrict_halfSpace_bot]
      rw [e1, ← hreal]
      exact (eLpNorm_congr_ae (coeFn_opXP_testElemP ha hκ.1 lam hφ ⊥)).symm
    have ec : ∀ {F : ℝ × (Fin d → ℝ) → ℂ} (hF : MemLp F p μ),
        eLpNorm F p volume = ENNReal.ofReal ‖hF.toLp F‖ := fun hF => by
      rw [← hreal, eLpNorm_congr_ae hF.coeFn_toLp]
      simp only [μ, volume_restrict_halfSpace_bot]
    have eq1 : ENNReal.ofReal (Φ (testElemP hφ ⊥)) = eLpNorm (dTcF φ) p volume +
        (∑ i, ∑ j, eLpNorm (dXXcF φ i j) p volume) + ENNReal.ofReal lam * eLpNorm φ p volume := by
      simp only [Φ]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hlam.le,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
      congr 2
      · exact (ec (F := dTcF φ) ((hφ.fderiv_apply dirT).memLp p μ)).symm
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact (ec (F := dXXcF φ i j)
          (((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).memLp p μ)).symm
      · exact (ec (hφ.memLp p μ)).symm
    rw [← eq1, eG, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg N)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  -- pass to the limit
  obtain ⟨φ, hφ, hlim⟩ := exists_tendsto_testElemP hκ hp hpt hT hlam y
  have hy : Φ y ≤ N * ‖A y‖ :=
    le_of_tendsto_of_tendsto' ((hΦc.tendsto y).comp hlim)
      ((continuous_const.mul (continuous_norm.comp A.continuous)).tendsto y |>.comp hlim)
      fun n => htest _ (hφ n)
  -- back to the functions
  have e1 : eLpNorm ut p μ = ENNReal.ofReal ‖(y : WAmbP d p ⊥).2.1‖ := by
    rw [← hreal]; exact eLpNorm_congr_ae hu.2.1.coeFn_toLp.symm
  have e2 : ∀ i j, eLpNorm (uxx i j) p μ = ENNReal.ofReal ‖(y : WAmbP d p ⊥).2.2.2 i j‖ :=
    fun i j => by rw [← hreal]; exact eLpNorm_congr_ae (hu.2.2.2.1 i j).coeFn_toLp.symm
  have e3 : eLpNorm u p μ = ENNReal.ofReal ‖(y : WAmbP d p ⊥).1‖ := by
    rw [← hreal]; exact eLpNorm_congr_ae hu.1.coeFn_toLp.symm
  have e4 : eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p μ =
      ENNReal.ofReal ‖A y‖ := by
    rw [← hreal]; exact (eLpNorm_congr_ae (coeFn_opXP_toWSubP ha hκ.1 lam hu)).symm
  have hH : eLpNorm (hessNorm uxx) p μ ≤
      ENNReal.ofReal (∑ i, ∑ j, ‖(y : WAmbP d p ⊥).2.2.2 i j‖) := by
    refine (eLpNorm_hessNorm_le hp.le fun i j => (hu.2.2.2.1 i j).aestronglyMeasurable).trans
      (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e2 i j
  calc eLpNorm ut p μ + eLpNorm (hessNorm uxx) p μ + ENNReal.ofReal lam * eLpNorm u p μ
      ≤ ENNReal.ofReal ‖(y : WAmbP d p ⊥).2.1‖ +
          ENNReal.ofReal (∑ i, ∑ j, ‖(y : WAmbP d p ⊥).2.2.2 i j‖) +
          ENNReal.ofReal lam * ENNReal.ofReal ‖(y : WAmbP d p ⊥).1‖ := by
        rw [e1, e3]; gcongr
    _ = ENNReal.ofReal (Φ y) := by
        rw [← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (N * ‖A y‖) := ENNReal.ofReal_le_ofReal hy
    _ = _ := by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg N), ENNReal.ofReal_coe_nnreal, e4]

end ReactionDiffusionLib.Krylov.Ch04b

end
