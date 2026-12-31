/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.PeriodicSol
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.SupBound
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ShiftWitness
import ReactionDiffusionLib.LamLou.Internal.Ch03Per.ShiftStrong
import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ShiftSource
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.GradBound
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces

/-!
# The periodic resolvent with `L_q` bounds of the derivatives (internal)

`exists_periodic_resolvent_bd` extends
`exists_periodic_resolvent` (same setting, same solution `u`, the time-`1` translate of
`Re (V + W)`) by the bound

`‖u_t‖_{L_q}, ‖D_i u‖_{L_q}, ‖D_{ij} u‖_{L_q} ≤ D ‖f‖_{L_q}` (on `Ω × (0, 1]`)

with `D` independent of `f`, for **every** `W^{2,1}` tuple `(u_t, D_i u, D_{ij} u)` of `u`
(any exponent `q'`): the derivatives are unique a.e. (`isW21pSobolev_ae_eq`), and for the
translated Krylov derivatives of `v + w` the bound is `shift_bound_source` (datum `gV`, vanishing
for `t > 1/2`; source `perSrc f`), with `‖v + w‖_{L_q((0, 2) × Ω)}` controlled by the sup bound.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_periodic_resolvent_bd`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
  ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {hN : 0 < N} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q lam Λ k : ℝ} [CompactSpace (closure Ω)]

/-- **The periodic resolvent in the Lam–Lou form, with the sup bound and the `L_q` bounds of
`u_t` and `D²u`.** See the module docstring. -/
theorem exists_periodic_resolvent_bd
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q 1 lam Λ k a b p c p0)
    (S₂ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q 2 lam Λ k a b p c p0)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + 1, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + 1, y) = γ (s, y))
    (hco : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), a (X + tshift N) = a X ∧ b (X + tshift N) = b X ∧
      c (X + tshift N) = c X)
    (hpb : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), p (X + tshift N) = p X ∧
      p0 (X + tshift N) = p0 X)
    {μ : ℝ} (hμ : 0 < μ) (hcμ : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ -μ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, Measurable f →
      MemLp f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) →
      ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ContinuousOn u (closure Ω ×ˢ Icc 0 1) ∧
        (∀ x ∈ closure Ω, u (x, 0) = u (x, 1)) ∧
        LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 1) a b c f u ∧
        (∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
          ContinuousOn Du (closure Ω ×ˢ Icc 0 1) ∧
          (∀ X ∈ Ω ×ˢ Icc 0 1, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
          ∀ X ∈ frontier Ω ×ˢ Icc 0 1, Du X (p X) + p0 X * u X = 0) ∧
        (∀ X ∈ closure Ω ×ˢ Icc 0 1,
          |u X| ≤ C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal) ∧
        ∀ (q' : ℝ) (ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
          (ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
          (uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
          IsW21pSobolev q' (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
            (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) →
          eLpNorm ut (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
            ENNReal.ofReal
              (D * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal) ∧
          (∀ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
            ENNReal.ofReal
              (D * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal)) ∧
          ∀ i j, eLpNorm (uxx i j) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) ≤
            ENNReal.ofReal
              (D * (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1))).toReal) := by
  have S₂' : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q (2 * 1) lam Λ k a b p c p0 := by
    rw [mul_one]; exact S₂
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 (by
    linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  obtain ⟨Na, hP⟩ := exists_periodic_source_sol S S₂ hβper hγper hco hpb hμ hcμ
  obtain ⟨Cs, hCs, hsupK⟩ := exists_sup_bound_krylov hN S₂.hΩ2 S₂.hΩ S₂.hΩb S₂.hq two_pos
  set r : ℝ := (1 - Real.exp (-μ))⁻¹ with hr
  have hr0 : 0 ≤ r := inv_nonneg.2 (by
    linarith [Real.exp_lt_one_iff.2 (by linarith : -μ < 0)])
  obtain ⟨A, hA, hAb⟩ := shift_bound_source S.ivp S.hΩ (q := q) (by
    linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) one_pos
  set Vol : ℝ≥0∞ := volume (Ω ×ˢ Ioc (0 : ℝ) 2) ^ (ENNReal.ofReal q).toReal⁻¹ with hVol
  have hVolf : Vol ≠ ∞ := by
    have hbd : Bornology.IsBounded (Ω ×ˢ Ioc (0 : ℝ) 2) :=
      S.hΩb.prod (Metric.isBounded_Icc 0 2 |>.subset Ioc_subset_Icc_self)
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hbd.measure_lt_top.ne
  set D : ℝ := A.toReal * (2 + Vol.toReal * ((r + 1) * (Cs.toReal * (Na * 2)))) with hD
  refine ⟨(r + 1) * (Cs.toReal * (Na * 2)), D, by positivity, by positivity,
    fun f hf hfq => ?_⟩
  obtain ⟨v, vt, vx, vxx, gV, UV, w, wt, wx, wxx, W, hv, hpdeV, hbcV, hgV, hUVc, hUVae, hUVim,
    hsolV, hzi, hpdeW, hbcW, hWc, hWae, hW0, hWim, hstrW, ⟨DuW, hDuWc, hDdW, hBW⟩, hest, hsupV,
    hper⟩ := hP f hf hfq
  set h := tshift N with hh
  set E := eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 1)) with hE
  have hEf : E ≠ ∞ := hfq.ne
  -- the sup bound of `W`
  set Mw : ℝ := Cs.toReal * (Na * (2 * E.toReal)) with hMw
  have hW : ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 2, |(W Y).re| ≤ Mw := by
    intro Y hY
    have h1 := (hsupK w wt wx wxx W hzi.1 hWc hWae Y hY).trans
      (by gcongr; exact hest.trans (by gcongr; exact eLpNorm_perSrc_le S.hΩ hq1 hf) :
        _ ≤ Cs * (Na * (2 * E)))
    have hB : Cs * (Na * (2 * E)) ≠ ∞ :=
      ENNReal.mul_ne_top hCs (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEf))
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hB] at h1
    refine (Complex.abs_re_le_norm _).trans (h1.trans_eq ?_)
    rw [hMw, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    norm_num
  have hMw0 : 0 ≤ Mw := by positivity
  have hV : ∀ Y ∈ closure Ω ×ˢ Icc (0 : ℝ) 2, |(UV Y).re| ≤ r * Mw :=
    hsupV Mw hMw0 fun x hx => hW (x, 1) ⟨hx, by norm_num, by norm_num⟩
  -- the solution
  set Vr : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => (UV X).re + (W X).re with hVr
  have hmapsI : ∀ {I J : Set ℝ}, (∀ t ∈ I, t + 1 ∈ J) → ∀ {A : Set (EuclideanSpace ℝ (Fin N))},
      MapsTo (· + h) (A ×ˢ I) (A ×ˢ J) := fun hIJ A X hX =>
    ⟨by simpa [hh] using hX.1, by simpa [hh] using hIJ _ hX.2⟩
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t + 1 ∈ Icc (0 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI' : ∀ t ∈ Icc (0 : ℝ) 1, t + 1 ∈ Ioc (0 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hadd : ∀ (X : EuclideanSpace ℝ (Fin N) × ℝ), X + h = (X.1, X.2 + 1) := fun X => by
    ext <;> simp [hh]
  have hpde : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * 1})),
      (vt + wt) z = ∑ i, ∑ j, (aK z i j : ℂ) * (vxx + wxx) i j z +
        ∑ i, (bK i z : ℂ) * (vx + wx) i z + (cK z : ℂ) * (v + w) z + perSrc f z := by
    rw [mul_one]
    filter_upwards [hpdeV, hpdeW] with z h1 h2
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2]
    ring
  have hae : (fun X => (((v + w) (toTimeFirst X)).re : ℂ))
      =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 (2 * 1))] fun X => (Vr X : ℂ) := by
    rw [mul_one]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl
      Ioo_subset_Ioc_self) hUVae, ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl
      Ioo_subset_Ioc_self) hWae] with X h1 h2
    simp only [Function.comp_apply] at h1 h2
    simp [hVr, h1, h2]
  have hvw : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * 1})
      (v + w) (vt + wt) (vx + wx) (vxx + wxx) := by
    rw [mul_one]; exact hv.add hzi.1
  -- the `L_q` bounds of the derivatives
  have hderiv : A * (eLpNorm (perSrc f) (ENNReal.ofReal q)
        (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * 1})) +
      eLpNorm (v + w) (ENNReal.ofReal q)
        (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * 1}))) ≤
      ENNReal.ofReal (D * E.toReal) := by
    have hm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 2) := S.hΩ.measurableSet.prod measurableSet_Ioc
    have hsub2 : Ω ×ˢ Ioc (0 : ℝ) 2 ⊆ closure Ω ×ˢ Icc 0 2 :=
      prod_mono subset_closure Ioc_subset_Icc_self
    have hVw : eLpNorm (v + w) (ENNReal.ofReal q)
        (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * 1})) ≤
        Vol * ENNReal.ofReal (r * Mw + Mw) := by
      rw [mul_one,
        ← Ch02Eig.eLpNorm_comp_toTimeFirst_Ioc S.hΩ (hv.add hzi.1).1.aestronglyMeasurable]
      have hae2 : (v + w) ∘ toTimeFirst =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 2)]
          fun X => UV X + W X := by
        filter_upwards [hUVae, hWae] with X h1 h2
        simp [h1, h2]
      rw [eLpNorm_congr_ae hae2]
      refine (eLpNorm_le_of_ae_bound (C := r * Mw + Mw)
        (((hUVc.add hWc).mono hsub2).aestronglyMeasurable hm) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem hm] with X hX
        have hX' := hsub2 hX
        have e1 : ‖UV X‖ = |(UV X).re| := (Complex.abs_re_eq_norm.2 (hUVim X hX')).symm
        have e2 : ‖W X‖ = |(W X).re| := (Complex.abs_re_eq_norm.2 (hWim X hX')).symm
        exact (norm_add_le _ _).trans (by rw [e1, e2]; exact add_le_add (hV X hX') (hW X hX'))
      · rw [Measure.restrict_apply_univ]
    have hP : eLpNorm (perSrc f) (ENNReal.ofReal q)
        (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * 1})) ≤ 2 * E := by
      rw [mul_one]; exact eLpNorm_perSrc_le S.hΩ hq1 hf
    have hM : 0 ≤ r * Mw + Mw := by positivity
    have hfin : A * (2 * E + Vol * ENNReal.ofReal (r * Mw + Mw)) ≠ ∞ :=
      ENNReal.mul_ne_top hA (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEf,
        ENNReal.mul_ne_top hVolf ENNReal.ofReal_ne_top⟩)
    calc _ ≤ A * (2 * E + Vol * ENNReal.ofReal (r * Mw + Mw)) := by gcongr
      _ ≤ ENNReal.ofReal (D * E.toReal) := by
        refine (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).2 (le_of_eq ?_)
        rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEf)
          (ENNReal.mul_ne_top hVolf ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, hD, hMw]
        norm_num
        ring
  refine ⟨fun X => Vr (X + h), ?_, fun x hx => ?_, ?_, ?_, fun X hX => ?_, ?_⟩
  · exact ((Complex.continuous_re.comp_continuousOn hUVc).add
      (Complex.continuous_re.comp_continuousOn hWc)).comp
      (continuous_id.add continuous_const).continuousOn (hmapsI hI)
  · have := hper x hx 1 ⟨zero_le_one, le_rfl⟩
    simp only [hadd, hVr, zero_add]
    linarith
  · -- the strong form
    have hs := Ch03Per.strong_shift_of_krylov (q := q) (T := 1) S.hΩ S.hΩb
      (show (1 : ℝ) ≤ q by linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) one_pos S₂'.ha
      S₂'.hb S₂'.hc hco (by rw [mul_one]; exact hv.add hzi.1) hpde hae
    obtain ⟨ut, ux, uxx, hWs, heq⟩ := hs
    refine ⟨ut, ux, uxx, hWs, ?_⟩
    filter_upwards [heq, ae_restrict_mem (S.hΩ.measurableSet.prod measurableSet_Ioc)] with X h1 hX
    rw [h1, perSrc_toTimeFirst_re, hadd, perExt_add_one, perExt_of_mem f hX.2]
  · -- the gradient and the boundary condition
    obtain ⟨DuV, hDuVc, hDdV, hBV⟩ := hsolV.grad
    have hsub : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, X + h ∈ closure Ω ×ˢ Ioc 0 2 :=
      fun X hX => hmapsI hI' hX
    refine ⟨fun X => DuV (X + h) + DuW (X + h), ?_, fun X hX => ?_, fun X hX => ?_⟩
    · exact (hDuVc.comp (continuous_id.add continuous_const).continuousOn hsub).add
        (hDuWc.comp (continuous_id.add continuous_const).continuousOn
          fun X hX => prod_mono subset_rfl Ioc_subset_Icc_self (hsub X hX))
    · have hXh : X + h ∈ Ω ×ˢ Ioc 0 2 := hmapsI hI' hX
      have h1 := hDdV (X + h) hXh
      have h2 := hDdW (X + h) hXh
      have e : (X + h).1 = X.1 := by simp [hh]
      rw [e] at h1 h2
      refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [hVr, hadd, Pi.add_apply]
    · have hXh : X + h ∈ frontier Ω ×ˢ Ioc 0 2 := hmapsI hI' hX
      have h1 := hBV (X + h) hXh
      have h2 := hBW (X + h) hXh
      obtain ⟨hp1, hp2⟩ := hpb X ⟨hX.1, mem_univ _⟩
      rw [hp1, hp2] at h1 h2
      simp only [add_apply, hVr]
      linear_combination h1 + h2
  · -- the sup bound
    have hXh : X + h ∈ closure Ω ×ˢ Icc (0 : ℝ) 2 := hmapsI hI hX
    have h1 := hV _ hXh
    have h2 := hW _ hXh
    have hC : (r + 1) * (Cs.toReal * (Na * 2)) * E.toReal = r * Mw + Mw := by
      rw [hMw]; ring
    rw [hC]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · -- the `L_q` bounds of the derivatives
    intro q' ut ux uxx hwit
    obtain ⟨ht, hx, hxx⟩ := eLpNorm_witness_le_shift (T := 1) S.hΩ S.hΩb
      (show (1 : ℝ) ≤ q by linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hvw hae hwit
    have hbc : IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * 1})
        (fun z => ∑ i, (β i z : ℂ) * (vx + wx) i z + (γ z : ℂ) * (v + w) z - gV z) := by
      rw [mul_one]
      convert IsW01pZero.add' hbcV hbcW using 1
      funext z
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    obtain ⟨-, hb2, hb3, hb4⟩ := hAb (v + w) (vt + wt) (vx + wx) (vxx + wxx) gV (perSrc f) hvw hpde
      hbc (fun z hz => hgV z (by linarith)) (by
        rw [mul_one]; exact (measurable_perSrc hf).aestronglyMeasurable)
    exact ⟨ht.trans (hb2.trans hderiv), fun i => (hx i).trans ((hb3 i).trans hderiv),
      fun i j => (hxx i j).trans ((hb4 i j).trans hderiv)⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
