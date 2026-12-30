/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcExist
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.HolderAtT
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.GradRep
import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinIVP
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InitTrace
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.CrossQ
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorHolder
import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Zero-initial source solutions with a Hölder bound at the final time (internal)

Under the hypotheses of the sealed IVP theorem (B) on `(0, T)` (bundled in `EvolSetting`), there
is a constant `K` such that every source `F` continuous on `Ω̄ × [0, T]` with `|F| ≤ G` has a
zero-initial source solution `z` (`IsSrcSol … 0 T F z`, `z(·, 0) = 0`) with
`|z(x, T) − z(y, T)| ≤ K G |x − y|^{2/3}` on `Ω̄` (`exists_isSrcSol_zero_holder`).

Proof: the IVP solution with the zero lift satisfies the a priori bound
`‖u‖_{W^{1,2}_q} ≤ N ‖f‖_{L_q} ≤ N |Q_T|^{1/q} G`; as in `Ch02Evol.holder_at_T` (no time
cut-off is needed here, the initial value being `0`), Hölder's inequality passes to
`q' = 3(N + 2)/4`, and the parabolic Sobolev embedding with `2 − (N + 2)/q' = 2/3` bounds the
Hölder seminorm of the continuous representative.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_isSrcSol_zero_holder`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal

variable {N : ℕ}

/-- **Zero-initial source solutions with a Hölder bound at `T`.** See the module docstring. -/
theorem exists_isSrcSol_zero_holder {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {α : ℝ≥0} {κ K δ θ : ℝ} {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
    {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ} {q T lam Λ k : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0) :
    ∃ Kc : ℝ, ∀ (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (G : ℝ),
      ContinuousOn F (closure Ω ×ˢ Icc 0 T) → 0 ≤ G →
      (∀ X ∈ closure Ω ×ˢ Icc 0 T, |F X| ≤ G) →
      ∃ z : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsSrcSol Ω a b p c p0 0 T F z ∧
        (∀ x ∈ closure Ω, z (x, 0) = 0) ∧
        ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          |z (x, T) - z (y, T)| ≤ Kc * G * dist x y ^ (2 / 3 : ℝ) := by
  have H := S.ivp
  have hΩ := S.hΩ
  have hΩb := S.hΩb
  have hΩ2 := S.hΩ2
  have hq := S.hq
  have hT := S.hT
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
  have hp : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.2 (by linarith)
  obtain ⟨Nc, hNc⟩ := parabolic_obliqueRobin_ivp N hN hp ENNReal.ofReal_lt_top H.hΩ H.hκ H.hK
    H.hδ H.hθ aK bK cK β γ H.ha_symm H.ha_ell H.ha_uc H.hb_meas H.hb_bdd H.hc_meas H.hc_bdd
    H.hβ_lipx H.hβ_holt H.hβ_bdd H.hγ_lipx H.hγ_holt H.hγ_bdd H.hobl T hT
  obtain ⟨C, hC⟩ := parabolic_sobolev_embedding hN hΩ2 hq'1 hm0 hmZ hT
  set μS : Measure (EuclideanSpace ℝ (Fin N) × ℝ) := volume.restrict (Ω ×ˢ Ioc 0 T) with hμS
  have hfinS : μS univ ≠ ∞ := by
    rw [hμS, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQdef
  have hQ : MeasurableSet Q := measurableSet_cyl hΩ T
  set VQ : ℝ≥0∞ := volume Q ^ (ENNReal.ofReal q).toReal⁻¹ with hVQ
  have hVQf : VQ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (volume_cyl_ne_top hΩ hΩb T)
  set V : ℝ≥0∞ := μS univ ^ (1 / q' - 1 / q) with hV
  have hVf : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hq'0 hqq) hfinS
  set B₀ : ℝ≥0∞ := V * ((Nc : ℝ≥0∞) * VQ) with hB₀
  set Kt : ℝ≥0∞ := (C : ℝ≥0∞) * (2 + N + N * N : ℝ≥0∞) ^ (1 / q') * B₀ with hKt
  have hKtf : Kt ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (by exact_mod_cast ENNReal.natCast_ne_top (2 + N + N * N)))) ?_
    exact ENNReal.mul_ne_top hVf (ENNReal.mul_ne_top ENNReal.coe_ne_top hVQf)
  refine ⟨Kt.toReal, fun F G hF hG hFG => ?_⟩
  -- the IVP solution with the zero lift
  set f : ℝ × (Fin N → ℝ) → ℂ := srcOf F with hf
  have hfm := memLp_srcOf hΩ hΩb hF (ENNReal.ofReal q)
  have hBv : IsW01pZero (ENNReal.ofReal q) Q
      (fun z => ∑ i, (β i z : ℂ) * (0 : Fin N → ℝ × (Fin N → ℝ) → ℂ) i z +
        (γ z : ℂ) * (0 : ℝ × (Fin N → ℝ) → ℂ) z - (fun _ => (0 : ℂ)) z) := by
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    exact isW01pZero_zero _
  obtain ⟨u, ut, ux, uxx, hu, hpde, hbc, hzi, hest, -⟩ :=
    hNc f hfm (fun _ => 0) 0 0 0 0 (IsW12pSobolev.zero _ _) hBv
  obtain ⟨U, hUc, hUae, hsol, -⟩ := isSrcSol_of_krylov hN hΩ2 S.hΩα hΩ hΩb hq hT S.ha S.hb
    S.hc S.hβ S.hγ S.hpc S.hp0c hu hpde (Gt := fun _ => 0) continuousOn_const
    (fun _ _ => rfl) (ae_of_all _ fun _ => rfl) hbc
  have hzi' : IsW12pZeroInitial (ENNReal.ofReal q) Ω T u ut ux uxx := by
    simpa only [sub_zero] using hzi
  have hU0 : ∀ x ∈ closure Ω, U (x, 0) = 0 :=
    eq_zero_of_isW12pZeroInitial hΩ2 hΩ hΩb hq hT hzi' hUc
      (ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self) hUae)
  refine ⟨fun X => (U X).re, by simpa only [hf, srcOf_toTimeFirst_re] using hsol,
    fun x hx => by simp [hU0 x hx], ?_⟩
  -- the a priori bound
  have hfb : eLpNorm f (ENNReal.ofReal q) (volume.restrict Q) ≤ VQ * ENNReal.ofReal G := by
    have hbd : ∀ᵐ z ∂(volume.restrict Q), ‖f z‖ ≤ G := by
      refine (ae_restrict_mem hQ).mono fun z hz => ?_
      have hz' : toSpaceFirst z ∈ toTimeFirst ⁻¹' Q := hz
      rw [hQdef, preimage_toTimeFirst_cyl] at hz'
      rw [hf, norm_srcOf]
      exact hFG _ ⟨subset_closure hz'.1, Ioo_subset_Icc_self hz'.2⟩
    refine (eLpNorm_le_of_ae_bound hfm.aestronglyMeasurable hbd).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ, hVQ, mul_comm]
  have hg0 : ParabolicOblique.gradNorm (0 : Fin N → ℝ × (Fin N → ℝ) → ℂ) = 0 := by
    funext z; simp [ParabolicOblique.gradNorm]
  have hh0 : Krylov.hessNorm (0 : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) = 0 := by
    funext z; simp [Krylov.hessNorm]
  rw [hg0, hh0] at hest
  simp only [eLpNorm_zero, add_zero] at hest
  set B : ℝ≥0∞ := V * ((Nc : ℝ≥0∞) * (VQ * ENNReal.ofReal G)) with hB
  have hSb := hest.trans (mul_le_mul_right hfb _)
  have hcomp : ∀ {g : ℝ × (Fin N → ℝ) → ℂ}, AEStronglyMeasurable g (volume.restrict Q) →
      eLpNorm g (ENNReal.ofReal q) (volume.restrict Q) ≤
        (Nc : ℝ≥0∞) * (VQ * ENNReal.ofReal G) →
      eLpNorm (g ∘ toTimeFirst) (ENNReal.ofReal q') μS ≤ B := fun hg hle => by
    refine (eLpNorm_space_le hΩ hq'0 hqq hg).trans ?_
    rw [hB, mul_comm V]
    exact mul_le_mul_of_nonneg_right hle zero_le
  have hA := isW21pSobolev_of_isW12pSobolev_cyl hΩ hΩb (by linarith : (1 : ℝ) ≤ q) hu
  have hfinS' : volume (Ω ×ˢ Ioc (0 : ℝ) T) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  obtain ⟨W, hWc, hWae, hWh, -⟩ := hC T le_rfl _ _ _ _ (IsW21pSobolev.mono_exp hfinS' hqq hA)
  have hWh := hWh hm1
  obtain ⟨hw1, hw2, hw3, hw4, -⟩ := hu
  have hw21 := Ch01Lim.w21Norm_le μS hq'0 (B := B)
    (hcomp hw1.aestronglyMeasurable (le_add_self.trans hSb))
    (hcomp hw2.aestronglyMeasurable
      ((le_self_add.trans (le_self_add.trans le_self_add)).trans hSb))
    (fun i => hcomp (hw3 i).aestronglyMeasurable (le_trans (le_trans
      (eLpNorm_mono_real (hw3 i).aestronglyMeasurable
        fun z => Assembly.norm_le_gradNorm ux z i)
      (le_add_self.trans le_self_add)) hSb))
    (fun i j => hcomp (hw4 i j).aestronglyMeasurable (le_trans (le_trans
      (eLpNorm_mono_real (hw4 i j).aestronglyMeasurable
        fun z => Ch01Lim.norm_le_hessNorm uxx i j z)
      (le_add_self.trans (le_self_add.trans le_self_add))) hSb))
  -- the Hölder seminorm of `W`
  have hBeq : ((2 + N + N * N : ℝ≥0∞) * B ^ q') ^ (1 / q') =
      (2 + N + N * N : ℝ≥0∞) ^ (1 / q') * B := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq'0.ne', ENNReal.rpow_one]
  have hsem : holderSeminormOn (2 / 3) (Ω ×ˢ Ioc 0 T) W ≤ Kt * ENNReal.ofReal G := by
    rw [← hm]
    refine le_add_self.trans (hWh.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hw21.trans (le_of_eq hBeq)) zero_le).trans (le_of_eq ?_)
    rw [hKt, hB₀, hB]
    ring
  have hKM : Kt * ENNReal.ofReal G ≠ ∞ := ENNReal.mul_ne_top hKtf ENNReal.ofReal_ne_top
  have hKMr : (Kt * ENNReal.ofReal G).toReal = Kt.toReal * G := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hG]
  -- `W = U` on `Ω̄ × [0, T]`
  rw [closure_prod_eq, closure_Ioc hT.ne] at hWc
  have hWU : W =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] U := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self)
      hWae
    have h2 := ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self)
      hUae
    filter_upwards [h1, h2] with X hX1 hX2
    rw [hX1, hX2]
  have hEq := eqOn_closure_of_ae_eq hΩ hT hWc hUc hWU
  have hWT : ∀ x ∈ closure Ω, W (x, T) = U (x, T) := fun x hx => hEq ⟨hx, hT.le, le_rfl⟩
  -- Hölder bound on `Ω`, then on `Ω̄`
  have hUTc : ContinuousOn (fun x => (U (x, T)).re) (closure Ω) :=
    Complex.continuous_re.comp_continuousOn (hUc.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, hT.le, le_rfl⟩)
  refine PrincipalEigen.holder_on_closure (by norm_num) hUTc fun x hx y hy => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hne : (x, T) ≠ (y, T) := fun h => hxy (congrArg Prod.fst h)
  have h := norm_sub_le_of_holderSeminormOn hKM hsem (⟨hx, hT, le_rfl⟩ :
    (x, T) ∈ Ω ×ˢ Ioc 0 T) ⟨hy, hT, le_rfl⟩ hne
  rw [PrincipalEigen.parabolicDist_same_time, hKMr, hWT x (subset_closure hx),
    hWT y (subset_closure hy)] at h
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
