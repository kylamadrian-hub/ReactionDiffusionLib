/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InteriorKrylov
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.GradRep
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorHolder
import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Hölder bound at the final time (internal)

For the Krylov solution `u` of the homogeneous problem on `(0, T) × Ω` (boundary datum vanishing
for `t > T/4`, `q > N + 2`) with continuous representative `U`, `|U| ≤ M` on `Ω × (0, T]`:
`|Re U(x, T) − Re U(y, T)| ≤ K M |x − y|^{2/3}` on `Ω̄`, with `K` independent of `u` and `M`
(`holder_at_T`). Proof: the interior bound (`interior_bound`) for `w = m(t) u`, the exponent
`q' = 3(N + 2)/4 < q` (Hölder's inequality on the bounded cylinder) and the parabolic Sobolev
embedding with `2 − (N + 2)/q' = 2/3`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.holder_at_T`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal

variable {N : ℕ}

/-- Chen's class passes to smaller exponents on a set of finite measure. -/
theorem IsW21pSobolev.mono_exp {q q' : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hfin : volume Q ≠ ∞) (hqq : q' ≤ q) {u ut : EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    {ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    {uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (h : IsW21pSobolev q Q u ut ux uxx) : IsW21pSobolev q' Q u ut ux uxx := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hfin
  have hle : ENNReal.ofReal q' ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hqq
  exact ⟨h1.mono_exponent hle, fun i => (h2 i).mono_exponent hle,
    fun i j => (h3 i j).mono_exponent hle, h4.mono_exponent hle, h5, h6, h7⟩

/-- `L_{q'}` norms in space-first coordinates on `Ω × (0, T]` are bounded by `L_q` norms on
Krylov's cylinder, `q' ≤ q`. -/
theorem eLpNorm_space_le {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T q q' : ℝ}
    (hq' : 0 < q') (hqq : q' ≤ q) {f : ℝ × (Fin N → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) :
    eLpNorm (f ∘ toTimeFirst) (ENNReal.ofReal q') (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
      eLpNorm f (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) *
        (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) T)) univ ^ (1 / q' - 1 / q) := by
  have hQ := measurableSet_cyl hΩ T
  have hmeas : (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)).restrict (Ω ×ˢ Ioc 0 T) =
      volume.restrict (toTimeFirst ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
    rw [restrict_prod_Ioc_eq_Ioo, preimage_toTimeFirst_cyl]
  have hfa : AEStronglyMeasurable (f ∘ toTimeFirst) (volume.restrict (Ω ×ˢ Ioc 0 T)) := by
    rw [hmeas]
    exact hf.comp_measurePreserving (measurePreserving_toTimeFirst_restrict hQ)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hqq) hfa
  rw [ENNReal.toReal_ofReal hq'.le, ENNReal.toReal_ofReal (hq'.le.trans hqq)] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [hmeas, eLpNorm_comp_toTimeFirst hQ hf]

/-- **Hölder bound at the final time.** See the module docstring. -/
theorem holder_at_T {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {κ K δ θ : ℝ} {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
    {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
    (H : IVPHyp hN Ω κ K δ θ aK bK cK β γ) (hΩ2 : EllipticPDE.IsC2Domain hN Ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : (N : ℝ) + 2 < q) {T : ℝ}
    (hT : 0 < T) :
    ∃ Kc : ℝ, ∀ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (g : ℝ × (Fin N → ℝ) → ℂ)
      (U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ) (M : ℝ), 0 ≤ M →
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx →
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
        ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
          (cK z : ℂ) * u z + 0) →
      IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      (∀ z : ℝ × (Fin N → ℝ), T / 4 < z.1 → g z = 0) →
      ContinuousOn U (closure Ω ×ˢ Icc 0 T) →
      U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∘ toTimeFirst →
      (∀ X ∈ Ω ×ˢ Ioc 0 T, ‖U X‖ ≤ M) →
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |(U (x, T)).re - (U (y, T)).re| ≤ Kc * M * dist x y ^ (2 / 3 : ℝ) := by
  -- exponents
  set q' : ℝ := 3 * ((N : ℝ) + 2) / 4 with hq'
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq'0 : 0 < q' := by positivity
  have hq'1 : 1 ≤ q' := by rw [hq']; linarith
  have hqq : q' ≤ q := by rw [hq']; linarith
  have hq1 : 1 < q := by linarith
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
  obtain ⟨Nc, hNc⟩ := interior_bound H hΩ hq1 hT
  obtain ⟨C, hC⟩ := parabolic_sobolev_embedding hN hΩ2 hq'1 hm0 hmZ hT
  have hab : T / 4 < T / 2 := by linarith
  obtain ⟨C₁, hC₁⟩ := exists_cutUp_bound hab
  set μS : Measure (EuclideanSpace ℝ (Fin N) × ℝ) := volume.restrict (Ω ×ˢ Ioc 0 T) with hμS
  have hfinS : μS univ ≠ ∞ := by
    rw [hμS, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  set V : ℝ≥0∞ := μS univ ^ (1 / q' - 1 / q) with hV
  set VQ : ℝ≥0∞ := μS univ ^ (ENNReal.ofReal q).toReal⁻¹ with hVQ
  have hVf : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hq'0 hqq) hfinS
  have hVQf : VQ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfinS
  set B₀ : ℝ≥0∞ := V * ((Nc : ℝ≥0∞) * (ENNReal.ofReal C₁ * VQ)) with hB₀
  set Kt : ℝ≥0∞ := (C : ℝ≥0∞) * (2 + N + N * N : ℝ≥0∞) ^ (1 / q') * B₀ with hKt
  have hKtf : Kt ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (by exact_mod_cast ENNReal.natCast_ne_top (2 + N + N * N)))) ?_
    exact ENNReal.mul_ne_top hVf (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVQf))
  refine ⟨Kt.toReal, fun u ut ux uxx g U M hM hu hpde hbc hg hUc hUae hUb => ?_⟩
  have hQ := measurableSet_cyl hΩ T
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQdef
  have hcm := contDiff_cutUp (T / 4) (T / 2)
  have hw := IVP.IsW12pSobolev.timeMul hQ hcm (fun z _ => hC₁ z.1) hu
  have hA := isW21pSobolev_of_isW12pSobolev_cyl hΩ hΩb (by linarith : (1 : ℝ) ≤ q) hw
  have hfinS' : volume (Ω ×ˢ Ioc (0 : ℝ) T) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  obtain ⟨W, hWc, hWae, hWh, -⟩ := hC T le_rfl _ _ _ _ (IsW21pSobolev.mono_exp hfinS' hqq hA)
  have hWh := hWh hm1
  obtain ⟨hw1, hw2, hw3, hw4, -⟩ := hw
  -- the interior bound and the sup bound
  have hS := hNc u ut ux uxx g hu hpde hbc hg
  have hsrc : eLpNorm (fun z => ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z)
      (ENNReal.ofReal q) (volume.restrict Q) ≤
      ENNReal.ofReal C₁ * eLpNorm u (ENNReal.ofReal q) (volume.restrict Q) :=
    IVP.eLpNorm_timeMul_le hQ (hcm.continuous_deriv (by simp)) (fun z _ => (hC₁ z.1).2)
      hu.1.aestronglyMeasurable
  have hUm : AEStronglyMeasurable U μS :=
    (hUc.mono (prod_mono subset_closure Ioc_subset_Icc_self)).aestronglyMeasurable
      (hΩ.measurableSet.prod measurableSet_Ioc)
  have hub : eLpNorm u (ENNReal.ofReal q) (volume.restrict Q) ≤ VQ * ENNReal.ofReal M := by
    have e : eLpNorm u (ENNReal.ofReal q) (volume.restrict Q) =
        eLpNorm (u ∘ toTimeFirst) (ENNReal.ofReal q) μS := by
      rw [hμS, restrict_prod_Ioc_eq_Ioo, ← preimage_toTimeFirst_cyl,
        eLpNorm_comp_toTimeFirst hQ hu.1.aestronglyMeasurable]
    rw [e, ← eLpNorm_congr_ae hUae]
    refine eLpNorm_le_of_ae_bound hUm ?_
    filter_upwards [ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioc)] with X hX
    exact hUb X hX
  set B : ℝ≥0∞ := V * ((Nc : ℝ≥0∞) * (ENNReal.ofReal C₁ * (VQ * ENNReal.ofReal M))) with hB
  have hSb := hS.trans (mul_le_mul_right (hsrc.trans (mul_le_mul_right hub _)) _)
  have hcomp : ∀ {f : ℝ × (Fin N → ℝ) → ℂ}, AEStronglyMeasurable f (volume.restrict Q) →
      eLpNorm f (ENNReal.ofReal q) (volume.restrict Q) ≤
        (Nc : ℝ≥0∞) * (ENNReal.ofReal C₁ * (VQ * ENNReal.ofReal M)) →
      eLpNorm (f ∘ toTimeFirst) (ENNReal.ofReal q') μS ≤ B := fun hf hle => by
    refine (eLpNorm_space_le hΩ hq'0 hqq hf).trans ?_
    rw [hB, mul_comm V]
    exact mul_le_mul_of_nonneg_right hle zero_le
  have hw21 := Ch01Lim.w21Norm_le μS hq'0 (B := B)
    (hcomp hw1.aestronglyMeasurable (le_trans (le_self_add.trans (le_self_add.trans
      le_self_add)) hSb))
    (hcomp hw2.aestronglyMeasurable (le_trans le_add_self hSb))
    (fun i => hcomp (hw3 i).aestronglyMeasurable (le_trans (le_trans
      (eLpNorm_mono_real (hw3 i).aestronglyMeasurable
        fun z => Assembly.norm_le_gradNorm
          (fun i z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) z i)
      (le_add_self.trans (le_self_add.trans le_self_add))) hSb))
    (fun i j => hcomp (hw4 i j).aestronglyMeasurable (le_trans (le_trans
      (eLpNorm_mono_real (hw4 i j).aestronglyMeasurable
        fun z => Ch01Lim.norm_le_hessNorm
          (fun i j z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z) i j z)
      (le_add_self.trans le_self_add)) hSb))
  -- the Hölder seminorm of `W`
  have hBeq : ((2 + N + N * N : ℝ≥0∞) * B ^ q') ^ (1 / q') =
      (2 + N + N * N : ℝ≥0∞) ^ (1 / q') * B := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq'0.ne', ENNReal.rpow_one]
  have hsem : holderSeminormOn (2 / 3) (Ω ×ˢ Ioc 0 T) W ≤ Kt * ENNReal.ofReal M := by
    rw [← hm]
    refine le_add_self.trans (hWh.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hw21.trans (le_of_eq hBeq)) zero_le).trans (le_of_eq ?_)
    rw [hKt, hB₀, hB]
    ring
  have hKM : Kt * ENNReal.ofReal M ≠ ∞ := ENNReal.mul_ne_top hKtf ENNReal.ofReal_ne_top
  have hKMr : (Kt * ENNReal.ofReal M).toReal = Kt.toReal * M := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
  -- `W = m U` on `Ω̄ × [0, T]`
  rw [closure_prod_eq, closure_Ioc hT.ne] at hWc
  have hmU : ContinuousOn (fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
      (cutUp (T / 4) (T / 2) X.2 : ℂ) * U X) (closure Ω ×ˢ Icc 0 T) :=
    (Complex.continuous_ofReal.comp (hcm.continuous.comp continuous_snd)).continuousOn.mul hUc
  have hWU : W =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)]
      fun X => (cutUp (T / 4) (T / 2) X.2 : ℂ) * U X := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self)
      hWae
    have h2 := ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self)
      hUae
    filter_upwards [h1, h2] with X hX1 hX2
    rw [hX1, hX2]
    rfl
  have hEq := eqOn_closure_of_ae_eq hΩ hT hWc hmU hWU
  have hWT : ∀ x ∈ closure Ω, W (x, T) = U (x, T) := fun x hx => by
    rw [hEq ⟨hx, hT.le, le_rfl⟩]
    simp [cutUp_of_ge hab (by linarith : T / 2 ≤ T)]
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

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
