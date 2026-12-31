/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.ParabolicDist
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.HolderAtT
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.GradRep
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InitTrace
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorHolder

/-!
# Space–time Hölder bound of a `W^{2,1}_q` function on `Ω̄ × [0, 1]` (internal)

Towards the compactness of `R₀`. For `q > N + 2` and a `C²`
bounded domain `Ω`: if `u ∈ W^{2,1}_q(Ω × (0, 1])` is continuous on `Ω̄ × [0, 1]` and `u`,
`u_t`, `D_i u`, `D_{ij} u` have `L_q` norms `≤ B`, then
`|u(X) − u(Y)| ≤ K B δ(X, Y)^{2/3}` on `Ω̄ × [0, 1]`, `δ` the parabolic distance, `K`
independent of `u` (`exists_holder_w21`). This is the parabolic embedding at the exponent
`q' = 3(N + 2)/4 ≤ q` (`m = 2/3`), as in `Ch02Evol.holder_at_T`, extended from `Ω × (0, 1]` to the
closure by continuity.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_holder_w21`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal

variable {N : ℕ}

theorem continuous_parabolicDist :
    Continuous fun Z : (EuclideanSpace ℝ (Fin N) × ℝ) × (EuclideanSpace ℝ (Fin N) × ℝ) =>
      parabolicDist Z.1 Z.2 := by
  unfold parabolicDist
  fun_prop

/-- **Space–time Hölder bound from `W^{2,1}_q` bounds.** See the module docstring. -/
theorem exists_holder_w21 (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ2 : EllipticPDE.IsC2Domain hN Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ}
    (hq : (N : ℝ) + 2 < q) :
    ∃ Kh : ℝ, 0 ≤ Kh ∧ ∀ (u ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (B : ℝ), 0 ≤ B →
      IsW21pSobolev q (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
        (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) →
      ContinuousOn u (closure Ω ×ˢ Icc 0 1) →
      eLpNorm u (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤ ENNReal.ofReal B →
      eLpNorm ut (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤ ENNReal.ofReal B →
      (∀ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
        ENNReal.ofReal B) →
      (∀ i j, eLpNorm (uxx i j) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
        ENNReal.ofReal B) →
      ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 1,
        |u X - u Y| ≤ Kh * B * parabolicDist X Y ^ (2 / 3 : ℝ) := by
  -- exponents
  set q' : ℝ := 3 * ((N : ℝ) + 2) / 4 with hq'
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq'0 : 0 < q' := by positivity
  have hq'1 : 1 ≤ q' := by rw [hq']; linarith
  have hqq : q' ≤ q := by rw [hq']; linarith
  have hfr : ((N : ℝ) + 2) / q' = 4 / 3 := by rw [hq']; field_simp
  have hm : 2 - ((N : ℝ) + 2) / q' = 2 / 3 := by rw [hfr]; norm_num
  have hm0 : 0 < 2 - ((N : ℝ) + 2) / q' := by rw [hm]; norm_num
  have hm1 : 2 - ((N : ℝ) + 2) / q' < 1 := by rw [hm]; norm_num
  have hmZ : ∀ k : ℤ, 2 - ((N : ℝ) + 2) / q' ≠ k := by
    intro k hk
    rw [hm] at hk
    have h1 : (0 : ℝ) < k := by rw [← hk]; norm_num
    have h2 : (k : ℝ) < 1 := by rw [← hk]; norm_num
    have h1' : (0 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  obtain ⟨C, hC⟩ := parabolic_sobolev_embedding hN hΩ2 hq'1 hm0 hmZ one_pos
  set Q := Ω ×ˢ Ioc (0 : ℝ) 1 with hQ
  set K := closure Ω ×ˢ Icc (0 : ℝ) 1 with hK
  set μS : Measure (EuclideanSpace ℝ (Fin N) × ℝ) := volume.restrict Q with hμS
  have hfinS' : volume Q ≠ ∞ := by
    rw [hQ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  have hfinS : μS univ ≠ ∞ := by rw [hμS, Measure.restrict_apply_univ]; exact hfinS'
  set V : ℝ≥0∞ := μS univ ^ (1 / q' - 1 / q) with hV
  have hVf : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hq'0 hqq) hfinS
  set Kt : ℝ≥0∞ := (C : ℝ≥0∞) * (2 + N + N * N : ℝ≥0∞) ^ (1 / q') * V with hKt
  have hKtf : Kt ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (by exact_mod_cast ENNReal.natCast_ne_top (2 + N + N * N)))) hVf
  refine ⟨Kt.toReal, ENNReal.toReal_nonneg,
    fun u ut ux uxx B hB hW huc hbu hbt hbx hbxx => ?_⟩
  have hA := Ch02Evol.IsW21pSobolev.mono_exp hfinS' hqq hW
  obtain ⟨W, hWc, hWae, hWh, -⟩ := hC 1 le_rfl _ _ _ _ hA
  have hWh := hWh hm1
  obtain ⟨hw1, hw2, hw3, hw4, -⟩ := hW
  have hre : ∀ {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ},
      MemLp (fun X => (f X : ℂ)) (ENNReal.ofReal q) μS → AEStronglyMeasurable f μS :=
    fun hf => by simpa using Complex.continuous_re.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hcomp : ∀ {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}, AEStronglyMeasurable f μS →
      eLpNorm f (ENNReal.ofReal q) μS ≤ ENNReal.ofReal B →
      eLpNorm (fun X => (f X : ℂ)) (ENNReal.ofReal q') μS ≤ ENNReal.ofReal B * V := by
    intro f hf hle
    have e : eLpNorm (fun X => (f X : ℂ)) (ENNReal.ofReal q') μS =
        eLpNorm f (ENNReal.ofReal q') μS :=
      eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
        (Eventually.of_forall fun X => Complex.norm_real _)
    rw [e]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqq) hf).trans ?_
    rw [ENNReal.toReal_ofReal hq'0.le, ENNReal.toReal_ofReal (hq'0.le.trans hqq)]
    exact mul_le_mul_left hle _
  have hw21 := Ch01Lim.w21Norm_le μS hq'0 (B := ENNReal.ofReal B * V)
    (hcomp (hre hw1) hbu) (hcomp (hre hw4) hbt) (fun i => hcomp (hre (hw2 i)) (hbx i))
    (fun i j => hcomp (hre (hw3 i j)) (hbxx i j))
  have hBeq : ((2 + N + N * N : ℝ≥0∞) * (ENNReal.ofReal B * V) ^ q') ^ (1 / q') =
      (2 + N + N * N : ℝ≥0∞) ^ (1 / q') * (ENNReal.ofReal B * V) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq'0.ne', ENNReal.rpow_one]
  have hsem : holderSeminormOn (2 / 3) Q W ≤ Kt * ENNReal.ofReal B := by
    rw [← hm]
    refine le_add_self.trans (hWh.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hw21.trans (le_of_eq hBeq)) zero_le).trans (le_of_eq ?_)
    rw [hKt]
    ring
  have hKM : Kt * ENNReal.ofReal B ≠ ∞ := ENNReal.mul_ne_top hKtf ENNReal.ofReal_ne_top
  have hKMr : (Kt * ENNReal.ofReal B).toReal = Kt.toReal * B := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]
  -- `W = u` on `Ω̄ × [0, 1]`
  rw [closure_prod_eq, closure_Ioc zero_ne_one] at hWc
  have huc' : ContinuousOn (fun X => (u X : ℂ)) K :=
    Complex.continuous_ofReal.comp_continuousOn huc
  have hWU : W =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)] fun X => (u X : ℂ) :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self) hWae
  have hEq := Ch02Evol.eqOn_closure_of_ae_eq hΩo zero_lt_one hWc huc' hWU
  have hQK : Q ⊆ K := prod_mono subset_closure Ioc_subset_Icc_self
  -- the bound on `Q`, then on `K`
  have hQb : ∀ X ∈ Q, ∀ Y ∈ Q, |u X - u Y| ≤ Kt.toReal * B * parabolicDist X Y ^ (2 / 3 : ℝ) := by
    intro X hX Y hY
    rcases eq_or_ne X Y with rfl | hXY
    · simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hB) (Real.rpow_nonneg (by
        unfold parabolicDist; positivity) _)
    have h := Ch02Evol.norm_sub_le_of_holderSeminormOn hKM hsem hX hY hXY
    rw [hKMr, hEq (hQK hX), hEq (hQK hY), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    exact h
  have hKc : IsClosed K := isClosed_closure.prod isClosed_Icc
  have hF : ContinuousOn (fun Z : (EuclideanSpace ℝ (Fin N) × ℝ) ×
      (EuclideanSpace ℝ (Fin N) × ℝ) =>
      |u Z.1 - u Z.2| - Kt.toReal * B * parabolicDist Z.1 Z.2 ^ (2 / 3 : ℝ)) (K ×ˢ K) := by
    have h1 : MapsTo Prod.fst (K ×ˢ K) K := fun Z hZ => hZ.1
    have h2 : MapsTo Prod.snd (K ×ˢ K) K := fun Z hZ => hZ.2
    refine (((huc.comp continuousOn_fst h1).sub (huc.comp continuousOn_snd h2)).abs).sub
      (continuousOn_const.mul ?_)
    exact (continuous_parabolicDist.rpow_const fun _ => Or.inr (by norm_num)).continuousOn
  have hcl := hF.preimage_isClosed_of_isClosed (hKc.prod hKc) (isClosed_Iic (a := (0 : ℝ)))
  have hsub : Q ×ˢ Q ⊆ K ×ˢ K ∩ (fun Z : (EuclideanSpace ℝ (Fin N) × ℝ) ×
      (EuclideanSpace ℝ (Fin N) × ℝ) =>
      |u Z.1 - u Z.2| - Kt.toReal * B * parabolicDist Z.1 Z.2 ^ (2 / 3 : ℝ)) ⁻¹' Iic 0 :=
    fun Z hZ => ⟨⟨hQK hZ.1, hQK hZ.2⟩, by
      simp only [mem_preimage, mem_Iic, sub_nonpos]; exact hQb _ hZ.1 _ hZ.2⟩
  have hclQ : closure (Q ×ˢ Q) = K ×ˢ K := by
    rw [closure_prod_eq, hQ, closure_prod_eq, closure_Ioc zero_ne_one]
  intro X hX Y hY
  have hXY : ((X, Y) : (EuclideanSpace ℝ (Fin N) × ℝ) × (EuclideanSpace ℝ (Fin N) × ℝ)) ∈
      closure (Q ×ˢ Q) := by
    rw [hclQ]; exact ⟨hX, hY⟩
  have hmem := hcl.closure_subset_iff.2 hsub hXY
  simpa only [mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos] using hmem.2

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
