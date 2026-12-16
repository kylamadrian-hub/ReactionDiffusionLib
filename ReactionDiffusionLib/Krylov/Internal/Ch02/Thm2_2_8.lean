/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvSpace
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_1_6

/-!
# Krylov, Theorem 2.2.8 (p. 54)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 54:

"**8. Theorem.** Let `λ > 0`. Then for any `f ∈ L_2(ℝ^{d+1}_T)` there exists a unique
`u ∈ W^{1,2}_2(ℝ^{d+1}_T)` such that `u_t + Δu − λu = f`. Furthermore, for any
`u ∈ W^{1,2}_2(ℝ^{d+1}_T)` it holds that
`‖u_t‖_{L_2(ℝ^{d+1}_T)} + ‖u_xx‖_{L_2(ℝ^{d+1}_T)} + λ‖u‖_{L_2(ℝ^{d+1}_T)}`
`≤ N ‖u_t + Δu − λu‖_{L_2(ℝ^{d+1}_T)}`, (5) where `N` is independent of `λ` and `u`."

Proof (as in Krylov: Lemma 2.1.1, Theorem 2.1.6, restriction to `{t > T}`). In the Banach space
`W^{1,2}_2(ℝ^{d+1}_T)` (`W12Sub`) the a priori estimate makes the range of `∂_t + Δ − λ` closed;
the restrictions of `C_0^∞(ℝ^{d+1})` functions and Theorem 2.1.6 make it dense.

General tools used again for Theorem 2.2.12: the estimate `‖x‖ ≤ C ‖(∂_t + L − λ)x‖` on
`W12Sub` (`exists_norm_le_opL`), surjectivity from closed dense range, and uniqueness.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ}

theorem norm_le_of_eLpNorm_le {F : L2T d T} {r : ℝ} (hr : 0 ≤ r)
    (h : eLpNorm (F : ℝ × (Fin d → ℝ) → ℂ) 2 (volume.restrict (halfSpace d T)) ≤
      ENNReal.ofReal r) : ‖F‖ ≤ r := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hr h

theorem norm_entry_le_hessNorm {X : Type*} (v : Fin d → Fin d → X → ℂ) (z : X) (i j : Fin d) :
    ‖v i j z‖ ≤ hessNorm v z := by
  refine Real.le_sqrt_of_sq_le ?_
  exact (Finset.single_le_sum (f := fun l => ‖v i l z‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ l, ‖v k l z‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- `(∂_t + L − λ)` on `W^{1,2}_2(ℝ^{d+1}_T)`. -/
noncomputable def opX {κ : ℝ} {b : ℝ → Matrix (Fin d) (Fin d) ℝ} (hb : IsCh4Coeff κ b)
    (hκ : 0 < κ) (lam : ℝ) : W12Sub d T →L[ℝ] L2T d T :=
  (opL hb hκ lam).comp (W12Sub d T).subtypeL

/-- **The a priori estimate on `W12Sub`**: for `κ > 0`, `λ > 0` there is `C` such that
`‖x‖ ≤ C ‖(∂_t + L − λ)x‖` for every admissible `L`. -/
theorem exists_norm_le_opL {κ : ℝ} (hκ : 0 < κ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ → Matrix (Fin d) (Fin d) ℝ) (hb : IsCh4Coeff κ b)
      (x : W12Sub d T), ‖x‖ ≤ C * ‖opX (T := T) hb hκ lam x‖ := by
  obtain ⟨N, hN⟩ := krylov_thm_2_2_12_estimate d hκ
  obtain ⟨N1, hN1⟩ := krylov_lemma_2_1_1_c12 d hκ
  set C : ℝ := N + N / lam + N1 / Real.sqrt lam + 1
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  refine ⟨C, by positivity, fun b hb x => ?_⟩
  obtain ⟨x, hx⟩ := x
  set ν := volume.restrict (halfSpace d T)
  set R := ‖opX (T := T) hb hκ lam ⟨x, hx⟩‖
  have hR0 : 0 ≤ R := norm_nonneg _
  have he : eLpNorm (heatExpr b lam x) 2 ν = ENNReal.ofReal R := by
    simp only [R, opX, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, opL,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal (memLp_heatExpr hb hκ lam x).eLpNorm_ne_top]
  have hE := hN b hb lam hlam.le T _ _ _ _ hx
  have hU := fun i => eLpNorm_ux_le hκ hN1 hb hlam hx i
  change _ ≤ (N : ℝ≥0∞) * eLpNorm (heatExpr b lam x) 2 ν at hE
  change ∀ i, _ ≤ (N1 : ℝ≥0∞) * eLpNorm (heatExpr b lam x) 2 ν at hU
  have hNR : ∀ M : ℝ≥0, (M : ℝ≥0∞) * ENNReal.ofReal R = ENNReal.ofReal (M * R) := fun M => by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg M), ENNReal.ofReal_coe_nnreal]
  rw [he, hNR] at hE
  simp only [he, hNR] at hU
  have hCR : ∀ c : ℝ, 0 ≤ c → c ≤ C → c * R ≤ C * R := fun c _ h =>
    mul_le_mul_of_nonneg_right h hR0
  have hN0 : (0 : ℝ) ≤ N := N.2
  have hN10 : (0 : ℝ) ≤ N1 := N1.2
  -- the components
  have b1 : ‖x.1‖ ≤ C * R := by
    refine (norm_le_of_eLpNorm_le (by positivity) ?_).trans
      (hCR (N / lam) (by positivity) (by simp only [C]; linarith [div_nonneg hN10 hs.le]))
    have h1 : ENNReal.ofReal lam * eLpNorm (x.1 : _ → ℂ) 2 ν ≤
        ENNReal.ofReal lam * ENNReal.ofReal (N / lam * R) := by
      rw [← ENNReal.ofReal_mul hlam.le, show lam * (N / lam * R) = N * R by
        field_simp]
      exact le_add_self.trans hE
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hlam) ENNReal.ofReal_ne_top).1 h1
  have b2 : ‖x.2.1‖ ≤ C * R := by
    refine (norm_le_of_eLpNorm_le (by positivity) ?_).trans
      (hCR N hN0 (by simp only [C]; linarith [div_nonneg hN0 hlam.le, div_nonneg hN10 hs.le]))
    exact le_self_add.trans (le_self_add.trans hE)
  have b3 : ∀ i, ‖x.2.2.1 i‖ ≤ C * R := fun i => by
    refine (norm_le_of_eLpNorm_le (by positivity) ?_).trans
      (hCR (N1 / Real.sqrt lam) (by positivity)
        (by simp only [C]; linarith [div_nonneg hN0 hlam.le]))
    have h1 : ENNReal.ofReal (Real.sqrt lam) * eLpNorm (x.2.2.1 i : _ → ℂ) 2 ν ≤
        ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal (N1 / Real.sqrt lam * R) := by
      rw [← ENNReal.ofReal_mul hs.le, show Real.sqrt lam * (N1 / Real.sqrt lam * R) = N1 * R by
        field_simp]
      exact hU i
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hs) ENNReal.ofReal_ne_top).1 h1
  have b4 : ∀ i j, ‖x.2.2.2 i j‖ ≤ C * R := fun i j => by
    refine (norm_le_of_eLpNorm_le (by positivity) ?_).trans
      (hCR N hN0 (by simp only [C]; linarith [div_nonneg hN0 hlam.le, div_nonneg hN10 hs.le]))
    refine (eLpNorm_mono_real (Lp.memLp _).aestronglyMeasurable fun z =>
      norm_entry_le_hessNorm (fun i j => (x.2.2.2 i j : _ → ℂ)) z i j).trans ?_
    exact le_add_self.trans (le_self_add.trans hE)
  have hCR0 : 0 ≤ C * R := by positivity
  change ‖x‖ ≤ C * R
  refine norm_prod_le_iff.2 ⟨b1, norm_prod_le_iff.2 ⟨b2, norm_prod_le_iff.2
    ⟨(pi_norm_le_iff_of_nonneg hCR0).2 b3, (pi_norm_le_iff_of_nonneg hCR0).2 fun i =>
      (pi_norm_le_iff_of_nonneg hCR0).2 (b4 i)⟩⟩⟩

/-- A bounded-below operator on a Banach space with dense range is surjective. -/
theorem surjective_of_bound_of_denseRange {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {C : ℝ}
    (hC : 0 < C) (hb : ∀ x, ‖x‖ ≤ C * ‖L x‖) (hd : DenseRange L) : Function.Surjective L := by
  have ha := L.antilipschitz_of_bound (K := C.toNNReal) fun x => by
    rw [Real.coe_toNNReal _ hC.le]; exact hb x
  have hc := ha.isClosed_range L.uniformContinuous
  intro y
  have : y ∈ closure (range L) := hd y
  rwa [hc.closure_eq] at this

/-- A complex `C_0^∞(ℝ^{d+1})` function is in `W^{1,2}_2(Ω)` with its classical derivatives. -/
theorem IsTestC.isW12pSobolev {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ)
    (Ω : Set (ℝ × (Fin d → ℝ))) : IsW12pSobolev 2 Ω φ (dTcF φ) (dXcF φ) (dXXcF φ) := by
  have hL := fun ψ (hψ : IsTestC ψ) => hψ.memLp 2 (volume.restrict Ω)
  have h1 := hL _ (hφ.fderiv_apply dirT)
  have h2 := fun i => hL _ (hφ.fderiv_apply (dirX i))
  have h3 := fun i j => hL _ ((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j))
  refine ⟨hL _ hφ, h1, h2, h3, fun _ => φ, fun _ => dTcF φ, fun _ => dXcF φ, fun _ => dXXcF φ,
    fun _ => hφ.isC12BarWitness Ω, fun _ => ⟨hL _ hφ, h1, h2, h3⟩, ?_, ?_, fun i => ?_,
    fun i j => ?_⟩ <;> simp

/-- The restriction of `φ ∈ C_0^∞(ℝ^{d+1})` as an element of `W12Sub`. -/
noncomputable def testElem {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) : W12Sub d T :=
  ⟨((hφ.memLp 2 _).toLp φ, ((hφ.fderiv_apply dirT).memLp 2 _).toLp _,
    fun i => ((hφ.fderiv_apply (dirX i)).memLp 2 _).toLp _,
    fun i j => (((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).memLp 2 _).toLp _),
    (hφ.isW12pSobolev (halfSpace d T)).congr_ae (MemLp.coeFn_toLp (hφ.memLp 2 _)).symm
      (MemLp.coeFn_toLp ((hφ.fderiv_apply dirT).memLp 2 _)).symm
      (fun i => (MemLp.coeFn_toLp ((hφ.fderiv_apply (dirX i)).memLp 2 _)).symm)
      (fun i j => (MemLp.coeFn_toLp
        (((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).memLp 2 _)).symm)⟩

theorem coeFn_opX_testElem {lam : ℝ} {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) :
    ⇑(opX (T := T) isCh4Coeff_one (by norm_num) lam (testElem hφ)) =ᵐ[volume.restrict
      (halfSpace d T)] heatOpC lam φ := by
  have h4 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => MemLp.coeFn_toLp
    (((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).memLp 2 (volume.restrict
      (halfSpace d T)))
  filter_upwards [coeFn_opL (T := T) isCh4Coeff_one (by norm_num) lam (testElem hφ).1,
    MemLp.coeFn_toLp (hφ.memLp 2 (volume.restrict (halfSpace d T))),
    MemLp.coeFn_toLp ((hφ.fderiv_apply dirT).memLp 2 (volume.restrict (halfSpace d T))), h4]
    with z h1 h2 h3 h4
  simp only [opX, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [h1]
  simp only [heatExpr, modelOp_one, heatOpC, testElem]
  rw [h2, h3]
  simp only [h4]
  rfl

/-- `(∂_t + Δ − λ)` has dense range in `L_2(ℝ^{d+1}_T)` on `W12Sub` (Theorem 2.1.6 and
restriction). -/
theorem denseRange_opX_heat {lam : ℝ} (hlam : 0 < lam) :
    DenseRange (opX (T := T) (d := d) isCh4Coeff_one (by norm_num) lam) := by
  refine Metric.denseRange_iff.2 fun f ε hε => ?_
  have hms := (isOpen_halfSpace d T).measurableSet
  have hF : MemLp ((halfSpace d T).indicator (f : ℝ × (Fin d → ℝ) → ℂ)) 2 volume :=
    (memLp_indicator_iff_restrict hms.nullMeasurableSet).2 (Lp.memLp f)
  obtain ⟨φ, hφ, hlt⟩ := exists_isTestC_heatOpC_near hlam hF hε
  refine ⟨testElem hφ, ?_⟩
  rw [dist_comm, Lp.dist_def]
  have hfin : eLpNorm (⇑(opX (T := T) isCh4Coeff_one (by norm_num) lam (testElem hφ)) - ⇑f) 2
      (volume.restrict (halfSpace d T)) ≠ ⊤ := ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_ne_top
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin]
  have hmono : eLpNorm (heatOpC lam φ - (halfSpace d T).indicator (f : _ → ℂ)) 2
      (volume.restrict (halfSpace d T)) ≤
      eLpNorm (heatOpC lam φ - (halfSpace d T).indicator (f : _ → ℂ)) 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have heq : eLpNorm (⇑(opX (T := T) isCh4Coeff_one (by norm_num) lam (testElem hφ)) - ⇑f) 2
      (volume.restrict (halfSpace d T)) = eLpNorm (heatOpC lam φ -
        (halfSpace d T).indicator (f : _ → ℂ)) 2 (volume.restrict (halfSpace d T)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [coeFn_opX_testElem (T := T) (lam := lam) hφ, ae_restrict_mem hms]
      with z h1 h2
    simp only [Pi.sub_apply, indicator_of_mem h2]
    rw [← h1]
  rw [heq]
  exact hmono.trans_lt hlt

/-- **Uniqueness** (from the estimate (10) of Theorem 2.2.12): two solutions in
`W^{1,2}_2(ℝ^{d+1}_T)` of `u_t + Lu − λu = f`, `λ > 0`, coincide almost everywhere. -/
theorem ae_eq_of_solutions {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam) {f : ℝ × (Fin d → ℝ) → ℂ}
    {u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ} {ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev 2 (halfSpace d T) u ut ux uxx)
    (hu' : IsW12pSobolev 2 (halfSpace d T) u' ut' ux' uxx')
    (hf : (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)]
      f)
    (hf' : (fun z => ut' z + modelOp a uxx' z - (lam : ℂ) * u' z)
      =ᵐ[volume.restrict (halfSpace d T)] f) :
    u =ᵐ[volume.restrict (halfSpace d T)] u' := by
  obtain ⟨N, hN⟩ := krylov_thm_2_2_12_estimate d hκ
  have hE := hN a ha lam hlam.le T _ _ _ _ (hu.sub hu')
  have h0 : eLpNorm (fun z => (ut - ut') z + modelOp a (uxx - uxx') z - (lam : ℂ) * (u - u') z) 2
      (volume.restrict (halfSpace d T)) = 0 := by
    rw [eLpNorm_eq_zero_iff two_ne_zero]
    filter_upwards [hf, hf'] with z h1 h2
    simp only [Pi.sub_apply, modelOp_sub] at h1 h2 ⊢
    rw [Pi.zero_apply, ← sub_eq_zero.2 (h1.trans h2.symm)]
    ring
  rw [h0, mul_zero, nonpos_iff_eq_zero, add_eq_zero, mul_eq_zero] at hE
  have h3 := hE.2.resolve_left (by simpa using hlam)
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h3
  filter_upwards [h3] with z hz
  simpa [sub_eq_zero] using hz

/-- **Krylov, Theorem 2.2.8 (p. 54), solvability and uniqueness.** Let `λ > 0` and
`T ∈ [−∞, ∞)`. For every `f ∈ L_2(ℝ^{d+1}_T)` there is `u ∈ W^{1,2}_2(ℝ^{d+1}_T)` (with Sobolev
derivatives `u_t`, `u_x`, `u_xx`) such that `u_t + Δu − λu = f` a.e. in `ℝ^{d+1}_T`; any two
such `u` coincide a.e. -/
theorem krylov_thm_2_2_8_core (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (T : WithBot ℝ)
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (halfSpace d T))) :
    (∃ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev 2 (halfSpace d T) u ut ux uxx ∧
        (fun z => ut z + ∑ i, uxx i i z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)]
          f) ∧
    ∀ (u ut u' ut' : ℝ × (Fin d → ℝ) → ℂ) (ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
      IsW12pSobolev 2 (halfSpace d T) u' ut' ux' uxx' →
      (fun z => ut z + ∑ i, uxx i i z - (lam : ℂ) * u z) =ᵐ[volume.restrict (halfSpace d T)] f →
      (fun z => ut' z + ∑ i, uxx' i i z - (lam : ℂ) * u' z)
        =ᵐ[volume.restrict (halfSpace d T)] f →
      u =ᵐ[volume.restrict (halfSpace d T)] u' := by
  have hκ : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨?_, fun u ut u' ut' ux ux' uxx uxx' hu hu' h1 h2 => ?_⟩
  · obtain ⟨C, hC, hb⟩ := exists_norm_le_opL (d := d) (T := T) hκ hlam
    have := completeSpace_W12Sub (d := d) (T := T)
    obtain ⟨⟨x, hx⟩, hxf⟩ := surjective_of_bound_of_denseRange _ hC (hb _ isCh4Coeff_one)
      (denseRange_opX_heat hlam) (hf.toLp f)
    refine ⟨_, _, _, _, hx, ?_⟩
    have h := coeFn_opL (T := T) isCh4Coeff_one hκ lam x
    simp only [opX, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hxf
    rw [hxf] at h
    filter_upwards [h, hf.coeFn_toLp] with z h1 h2
    rw [← h2, h1]
    simp only [heatExpr, modelOp_one]
  · refine ae_eq_of_solutions (f := f) hκ isCh4Coeff_one hlam hu hu' ?_ ?_
    · simpa only [modelOp_one] using h1
    · simpa only [modelOp_one] using h2

/-- **Krylov, Theorem 2.2.8 (p. 54), estimate (5)**: `N` is independent of `λ` and `u`. -/
theorem krylov_thm_2_2_8_estimate (d : ℕ) :
    ∃ N : ℝ≥0, ∀ lam : ℝ, 0 ≤ lam → ∀ (T : WithBot ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
      (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev 2 (halfSpace d T) u ut ux uxx →
      eLpNorm ut 2 (volume.restrict (halfSpace d T)) +
          eLpNorm (hessNorm uxx) 2 (volume.restrict (halfSpace d T)) +
          ENNReal.ofReal lam * eLpNorm u 2 (volume.restrict (halfSpace d T)) ≤
        (N : ℝ≥0∞) * eLpNorm (fun z => ut z + ∑ i, uxx i i z - (lam : ℂ) * u z) 2
          (volume.restrict (halfSpace d T)) := by
  obtain ⟨N, hN⟩ := krylov_thm_2_2_12_estimate d (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨N, fun lam hlam T u ut ux uxx hu => ?_⟩
  simpa only [modelOp_one] using hN _ isCh4Coeff_one lam hlam T u ut ux uxx hu

end ReactionDiffusionLib.Krylov

end
