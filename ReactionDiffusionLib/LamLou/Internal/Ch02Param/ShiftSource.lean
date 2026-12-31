/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.SmoothBound
import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinIVPZeroInitial

/-!
# Interior-in-time `W^{1,2}_q` estimates with a source (internal)

For the estimate of the periodic resolvent: the versions of
`Ch02Evol.interior_bound` and `Ch02Eig.shift_bound` for the inhomogeneous oblique problem
`u_t = A u + f` in Krylov form.

* `interior_bound_source`: on `(0, T) × Ω`, with the boundary datum `g` vanishing for `t > T/4`
  and the cut-off `m = cutUp (T/4) (T/2)`, `w = m(t) u` has zero initial value and solves
  `w_t − A w = m f + m' u`, `B w ∈ W̊^{0,1}_q`; the zero-initial estimate (A)(ii) gives
  `‖w_t‖ + ‖D²w‖ + ‖Dw‖ + ‖w‖ ≤ N (‖m f‖ + ‖m' u‖)` in `L_q((0, T) × Ω)`, `N` independent of
  `u` and `f`.
* `shift_bound_source`: on `(0, 2T) × Ω` (`g = 0` for `t > T/2`), the `L_q((0, T) × Ω)` norms of
  the time-`T` translates of `u, ∂_t u, D_i u, D_j D_i u` are at most
  `A (‖f‖ + ‖u‖)` (norms in `L_q((0, 2T) × Ω)`), `A` independent of `u` and `f`. For the
  periodic resolvent this is applied to the periodic solution on two periods, so that the
  translate is the solution itself on `(0, T)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.interior_bound_source`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.shift_bound_source`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
  ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}

/-- **Interior-in-time bound with a source.** See the module docstring. -/
theorem interior_bound_source (H : IVPHyp hN Ω κ K δ θ aK bK cK β γ) (hΩ : IsOpen Ω) {q : ℝ}
    (hq : 1 < q) {T : ℝ} (hT : 0 < T) :
    ∃ Nc : ℝ≥0, ∀ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (g f : ℝ × (Fin N → ℝ) → ℂ),
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx →
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
        ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
          (cK z : ℂ) * u z + f z) →
      IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      (∀ z : ℝ × (Fin N → ℝ), T / 4 < z.1 → g z = 0) →
      eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * u z) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
        eLpNorm (gradNorm fun i z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z)
          (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
        eLpNorm (hessNorm fun i j z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z)
          (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
        eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ut z +
            ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
        Nc * (eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * f z) (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
          eLpNorm (fun z => ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z)
            (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) := by
  have hp : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.2 hq
  obtain ⟨Na, -, hest⟩ := parabolic_obliqueRobin_ivp_zeroInitial N hN hp ENNReal.ofReal_lt_top
    H.hΩ H.hκ H.hK H.hδ H.hθ aK bK cK β γ H.ha_symm H.ha_ell H.ha_uc H.hb_meas H.hb_bdd
    H.hc_meas H.hc_bdd H.hβ_lipx H.hβ_holt H.hβ_bdd H.hγ_lipx H.hγ_holt H.hγ_bdd H.hobl T hT
  refine ⟨Na, fun u ut ux uxx g f hu hpde hbc hg => ?_⟩
  have hab : T / 4 < T / 2 := by linarith
  obtain ⟨C, hC⟩ := exists_cutUp_bound hab
  have hm := contDiff_cutUp (T / 4) (T / 2)
  have hm0 : ∀ t < T / 4, cutUp (T / 4) (T / 2) t = 0 := fun t ht => cutUp_of_le hab ht.le
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQ
  have hQm : MeasurableSet Q := by
    rw [hQ, cyl_eq_cylST]; exact measurableSet_cylST hΩ 0 T
  have hzi := isW12pZeroInitial_timeMul (T := T) hΩ (by linarith : (0 : ℝ) < T / 4) hm hm0 hC hu
  -- boundary condition of `w`
  have hbw : IsW01pZero (ENNReal.ofReal q) Q (fun z => ∑ i, (β i z : ℂ) *
      ((cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) +
        (γ z : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * u z) - (fun _ => (0 : ℂ)) z) := by
    have h := IVP.IsW01pZero.timeMul hQm hm (fun z _ => (hC z.1).1) hbc
    convert h using 1
    ext z
    have hmg : (cutUp (T / 4) (T / 2) z.1 : ℂ) * g z = 0 := by
      rcases le_or_gt z.1 (T / 4) with h1 | h1
      · rw [cutUp_of_le hab h1]; simp
      · rw [hg z h1, mul_zero]
    beta_reduce
    rw [mul_sub, hmg, sub_zero, sub_zero, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have h := hest _ _ _ _ hzi (fun _ => 0) (fun _ => 0) (fun _ => fun _ => 0)
    (isLiftClassG_zero _) hbw
  -- the source of `w`
  have hsrc : (fun z => ((cutUp (T / 4) (T / 2) z.1 : ℂ) * ut z +
      ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z) -
      (∑ i, ∑ j, (aK z i j : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z) +
        ∑ i, (bK i z : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) +
        (cK z : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * u z)))
      =ᵐ[volume.restrict Q] (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * f z) +
        fun z => ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z := by
    filter_upwards [hpde] with z hz
    rw [hz]
    have e1 : ∑ i, ∑ j, (aK z i j : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z) =
        (cutUp (T / 4) (T / 2) z.1 : ℂ) * ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, (bK i z : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) =
        (cutUp (T / 4) (T / 2) z.1 : ℂ) * ∑ i, (bK i z : ℂ) * ux i z := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, Pi.add_apply]
    ring
  rw [eLpNorm_congr_ae hsrc] at h
  have hg0 : eLpNorm (gradNorm fun (_ : Fin N) (_ : ℝ × (Fin N → ℝ)) => (0 : ℂ))
      (ENNReal.ofReal q) (volume.restrict Q) = 0 := by
    rw [show (gradNorm fun (_ : Fin N) (_ : ℝ × (Fin N → ℝ)) => (0 : ℂ)) = 0 from
      funext fun z => by simp [gradNorm]]
    simp
  simp only [hg0, eLpNorm_fun_zero, add_zero] at h
  calc _ = eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ut z +
          ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z)
          (ENNReal.ofReal q) (volume.restrict Q) +
        eLpNorm (hessNorm fun i j z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z)
          (ENNReal.ofReal q)
          (volume.restrict Q) +
        eLpNorm (gradNorm fun i z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) (ENNReal.ofReal q)
          (volume.restrict Q) +
        eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * u z) (ENNReal.ofReal q)
          (volume.restrict Q) := by ring
    _ ≤ _ := h.trans (by gcongr; exact eLpNorm_add_le hp.le)

/-- **The second half-period is controlled by the source and the `L_q` norm** (see the module
docstring). -/
theorem shift_bound_source (H : IVPHyp hN Ω κ K δ θ aK bK cK β γ) (hΩ : IsOpen Ω) {q : ℝ}
    (hq : 1 < q) {T : ℝ} (hT : 0 < T) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (g f : ℝ × (Fin N → ℝ) → ℂ),
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})
        u ut ux uxx →
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})),
        ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
          (cK z : ℂ) * u z + f z) →
      IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      (∀ z : ℝ × (Fin N → ℝ), 2 * T / 4 < z.1 → g z = 0) →
      AEStronglyMeasurable f (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})) →
      eLpNorm (fun z => u (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
        A * (eLpNorm f (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})) +
          eLpNorm u (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T}))) ∧
      eLpNorm (fun z => ut (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
        A * (eLpNorm f (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})) +
          eLpNorm u (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T}))) ∧
      (∀ i, eLpNorm (fun z => ux i (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
        A * (eLpNorm f (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})) +
          eLpNorm u (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})))) ∧
      ∀ i j, eLpNorm (fun z => uxx i j (z + ((T : ℝ), (0 : Fin N → ℝ)))) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
        A * (eLpNorm f (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T})) +
          eLpNorm u (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < 2 * T}))) := by
  have h2T : 0 < 2 * T := by linarith
  obtain ⟨Nc, hNc⟩ := interior_bound_source H hΩ hq h2T
  have hab : 2 * T / 4 < 2 * T / 2 := by linarith
  obtain ⟨Cc, hCc⟩ := exists_cutUp_bound hab
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < 2 * T} with hQ
  set A : ℝ≥0∞ := (Nc : ℝ≥0∞) * (1 + ENNReal.ofReal Cc) with hA
  refine ⟨A, ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩),
    fun u ut ux uxx g f hu hpde hbc hg hfm => ?_⟩
  have hmain := hNc u ut ux uxx g f hu hpde hbc hg
  set m := cutUp (2 * T / 4) (2 * T / 2) with hm
  set F := eLpNorm f (ENNReal.ofReal q) (volume.restrict Q) with hF
  set Un := eLpNorm u (ENNReal.ofReal q) (volume.restrict Q) with hUn
  -- the source terms
  have hRf : eLpNorm (fun z => (m z.1 : ℂ) * f z) (ENNReal.ofReal q) (volume.restrict Q) ≤ F :=
    eLpNorm_mono (((Complex.continuous_ofReal.comp
      ((contDiff_cutUp (2 * T / 4) (2 * T / 2)).continuous.comp
        continuous_fst)).aestronglyMeasurable).mul hfm) fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_cutUp_le _)
  have hRu : eLpNorm (fun z => ((deriv m z.1 : ℝ) : ℂ) * u z) (ENNReal.ofReal q)
      (volume.restrict Q) ≤ ENNReal.ofReal Cc * Un := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ fun z => ?_) _
    · have hdm : Continuous (deriv m) :=
        (contDiff_cutUp (2 * T / 4) (2 * T / 2)).continuous_deriv (by simp)
      exact ((Complex.continuous_ofReal.comp (hdm.comp continuous_fst)).aestronglyMeasurable).mul
        hu.1.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hCc z.1).2 (norm_nonneg _)
  have hsum : eLpNorm (fun z => (m z.1 : ℂ) * f z) (ENNReal.ofReal q) (volume.restrict Q) +
      eLpNorm (fun z => ((deriv m z.1 : ℝ) : ℂ) * u z) (ENNReal.ofReal q)
        (volume.restrict Q) ≤ (1 + ENNReal.ofReal Cc) * (F + Un) := by
    rw [mul_add]
    gcongr
    · exact hRf.trans (le_mul_of_one_le_left (zero_le) le_self_add)
    · exact hRu.trans (mul_le_mul_left le_add_self _)
  have htot : ∀ x, x ≤ eLpNorm (fun z => (m z.1 : ℂ) * u z) (ENNReal.ofReal q)
        (volume.restrict Q) +
      eLpNorm (gradNorm fun i z => (m z.1 : ℂ) * ux i z) (ENNReal.ofReal q)
        (volume.restrict Q) +
      eLpNorm (hessNorm fun i j z => (m z.1 : ℂ) * uxx i j z) (ENNReal.ofReal q)
        (volume.restrict Q) +
      eLpNorm (fun z => (m z.1 : ℂ) * ut z + ((deriv m z.1 : ℝ) : ℂ) * u z)
        (ENNReal.ofReal q) (volume.restrict Q) → x ≤ A * (F + Un) := by
    intro x hx
    refine (hx.trans hmain).trans ?_
    rw [hA, mul_assoc]
    gcongr
  -- on `(T, 2T) × Ω` the cut-off is `1`
  have hQ' : cylST Ω T (2 * T) ⊆ Q := by
    rw [hQ, cyl_eq_cylST]
    exact fun z hz => ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩
  have hm1 : ∀ z ∈ cylST Ω T (2 * T), m z.1 = 1 := fun z hz =>
    cutUp_of_ge hab (by linarith [hz.1])
  have hdm0 : ∀ z ∈ cylST Ω T (2 * T), deriv m z.1 = 0 := by
    intro z hz
    have hev : m =ᶠ[𝓝 z.1] fun _ => 1 := by
      filter_upwards [lt_mem_nhds (show 2 * T / 2 < z.1 by linarith [hz.1])] with t ht
      exact cutUp_of_ge hab ht.le
    rw [hev.deriv_eq, deriv_const]
  have hmS := measurableSet_cylST hΩ T (2 * T)
  have hmono : ∀ {f : ℝ × (Fin N → ℝ) → ℂ} {G : ℝ × (Fin N → ℝ) → ℝ},
      AEStronglyMeasurable f (volume.restrict Q) →
      (∀ z ∈ cylST Ω T (2 * T), ‖f z‖ ≤ G z) →
      eLpNorm f (ENNReal.ofReal q) (volume.restrict (cylST Ω T (2 * T))) ≤
        eLpNorm G (ENNReal.ofReal q) (volume.restrict Q) := fun hf hfG =>
    (eLpNorm_mono_ae_real (hf.mono_measure (Measure.restrict_mono hQ' le_rfl))
      ((ae_restrict_mem hmS).mono fun z hz => hfG z hz)).trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono hQ' le_rfl))
  have hmonoC : ∀ {f F : ℝ × (Fin N → ℝ) → ℂ},
      (∀ z ∈ cylST Ω T (2 * T), f z = F z) →
      eLpNorm f (ENNReal.ofReal q) (volume.restrict (cylST Ω T (2 * T))) ≤
        eLpNorm F (ENNReal.ofReal q) (volume.restrict Q) := fun hfF =>
    (eLpNorm_congr_ae ((ae_restrict_mem hmS).mono fun z hz => hfF z hz)).le.trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono hQ' le_rfl))
  refine ⟨?_, ?_, fun i => ?_, fun i j => ?_⟩
  · rw [eLpNorm_shift]
    refine htot _ ((hmonoC (F := fun z => (m z.1 : ℂ) * u z) fun z hz => ?_).trans
      (le_self_add.trans (le_self_add.trans le_self_add)))
    rw [hm1 z hz]; simp
  · rw [eLpNorm_shift]
    refine htot _ ((hmonoC (F := fun z => (m z.1 : ℂ) * ut z + ((deriv m z.1 : ℝ) : ℂ) * u z)
      fun z hz => ?_).trans le_add_self)
    rw [hm1 z hz, hdm0 z hz]; simp
  · rw [eLpNorm_shift]
    refine htot _ ((hmono (hu.2.2.1 i).aestronglyMeasurable fun z hz => ?_).trans
      (le_add_self.trans (le_self_add.trans le_self_add)))
    have := norm_le_gradNorm (fun i z => (m z.1 : ℂ) * ux i z) i z
    simpa [hm1 z hz] using this
  · rw [eLpNorm_shift]
    refine htot _ ((hmono (hu.2.2.2.1 i j).aestronglyMeasurable fun z hz => ?_).trans
      (le_add_self.trans le_self_add))
    have := norm_le_hessNorm (fun i j z => (m z.1 : ℂ) * uxx i j z) i j z
    simpa [hm1 z hz] using this

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
