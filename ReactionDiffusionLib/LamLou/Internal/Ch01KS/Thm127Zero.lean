/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ODECore
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongMollify
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Lam–Lou, Theorem 1.2.7, in dimension zero (internal)

For `N = 0` the space `EuclideanSpace ℝ (Fin 0)` is a point and Lebesgue measure on it is the
unit Dirac mass, so `ℝ⁰ × ℝ` is `ℝ` through the measure-preserving linear equivalence
`eE : t ↦ (0, t)`. A strong subsolution of `u_t + L u ≤ f` becomes `φ' − c φ ≤ f` for
`φ = u ∘ eE ∈ W^{1,1}`, and `ode_core` gives `φ(t) ≤ e^{|Λ|R²} (φ(s)⁺ + ‖f‖_{L¹})`; averaging
over `s` in the lower part `J` of the time interval gives the `L^p` form.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.vol_E0`, `eE`, `mp_eE`
* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.hasWeakLineDerivOn_comp_eE`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.7, p. 13.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti

local notation "E₀" => EuclideanSpace ℝ (Fin 0)

theorem vol_univ_E0 : volume (univ : Set E₀) = 1 := by
  have h := (PiLp.volume_preserving_ofLp (ι := Fin 0)).measure_preimage
    (s := (univ : Set (Fin 0 → ℝ))) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  rw [h, volume_pi, Measure.pi_univ]
  simp

/-- Lebesgue measure on `ℝ⁰` is the unit Dirac mass. -/
theorem vol_E0 : (volume : Measure E₀) = Measure.dirac 0 := by
  ext s hs
  rcases (Set.subsingleton_of_subsingleton (s := s)).eq_empty_or_singleton with h | ⟨x, rfl⟩
  · simp [h]
  · have : ({x} : Set E₀) = univ := eq_univ_of_forall fun y => Subsingleton.elim _ _
    rw [this, Measure.dirac_apply_of_mem (mem_univ _), vol_univ_E0]

/-- `t ↦ (0, t) : ℝ ≃L ℝ⁰ × ℝ`. -/
@[expose] def eE : ℝ ≃L[ℝ] E₀ × ℝ :=
  (LinearEquiv.mk ⟨⟨fun t => ((0 : E₀), t), fun s t => by simp⟩, fun c t => by simp⟩
    (fun X => X.2) (fun t => rfl) (fun X => by
      ext1
      · exact Subsingleton.elim _ _
      · rfl)).toContinuousLinearEquiv

theorem eE_apply (t : ℝ) : eE t = ((0 : E₀), t) := rfl

theorem mp_eE : MeasurePreserving eE volume volume := by
  refine ⟨eE.continuous.measurable, ?_⟩
  rw [Measure.volume_eq_prod, vol_E0, Measure.dirac_prod]
  rfl

theorem measurableEmbedding_eE : MeasurableEmbedding eE :=
  eE.toHomeomorph.toMeasurableEquiv.measurableEmbedding

/-- **Transfer of a time derivative.** A weak derivative in the direction `(0, 1)` on an open
`Ω ⊆ ℝ⁰ × ℝ` gives a weak derivative of `u ∘ eE` on `eE ⁻¹' Ω`. -/
theorem hasWeakLineDerivOn_comp_eE {Ω : TopologicalSpace.Opens (E₀ × ℝ)}
    {U : TopologicalSpace.Opens ℝ} (hU : (U : Set ℝ) = eE ⁻¹' Ω) {u u' : E₀ × ℝ → ℝ}
    (h : HasWeakLineDerivOn volume Ω u u' ((0 : E₀), (1 : ℝ))) :
    HasWeakLineDerivOn volume U (u ∘ eE) (u' ∘ eE) 1 := by
  set D : E₀ × ℝ → E₀ × ℝ →L[ℝ] ℝ := fun X =>
    (ContinuousLinearMap.snd ℝ E₀ ℝ).smulRight (u' X) with hD
  have hF : HasWeakFDerivOn volume Ω u D := by
    rw [hasWeakFDerivOn_iff]
    intro v
    have hv : v = v.2 • ((0 : E₀), (1 : ℝ)) := by
      ext1
      · exact Subsingleton.elim _ _
      · simp
    have h2 := h.smul_direction v.2
    rw [← hv] at h2
    refine h2.congr_ae_deriv (Eventually.of_forall fun X => ?_)
    simp [hD]
  have h3 := (eE.hasWeakFDerivOn_comp_iff (D := D) (U := U) (V := Ω) mp_eE hU).2 hF
  have h4 := (hasWeakFDerivOn_iff.1 h3) 1
  refine h4.congr_ae_deriv (Eventually.of_forall fun t => ?_)
  simp [hD, eE_apply]

/-- **Lam–Lou, Theorem 1.2.7, for `N = 0`**: the statement of
`ReactionDiffusionLib.LamLou.lamlou_thm_1_2_7` under the extra hypothesis `N = 0`. -/
theorem lamlou_thm_1_2_7_zero {N : ℕ} (hN : N = 0) (p : ℝ) (hp : 0 < p) (r : ℝ) (hr₀ : 0 < r)
    (hr₁ : r < 1) (R₀ : ℝ) (_hR₀ : 0 < R₀) (lam0 Λ : ℝ) (_hlam0 : 0 < lam0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → R ≤ R₀ → ∀ (X₀ : EuclideanSpace ℝ (Fin N) × ℝ)
      (Q Qr : Set (EuclideanSpace ℝ (Fin N) × ℝ)),
      Q = {X | ‖X.1 - X₀.1‖ < R ∧ X₀.2 - R ^ 2 < X.2 ∧ X.2 < X₀.2} →
      Qr = {X | ‖X.1 - X₀.1‖ < r * R ∧ X₀.2 - (r * R) ^ 2 < X.2 ∧ X.2 < X₀.2} →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ContinuousOn a (closure Q) →
      ContinuousOn b (closure Q) →
      ContinuousOn c (closure Q) →
      (∀ X ∈ Q, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ Q, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q a b c f u →
      ∀ᵐ X ∂(volume.restrict Qr),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (R ^ (-((N : ℝ) + 2) / p)) *
              eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p)
                (volume.restrict Q) +
            ENNReal.ofReal (R ^ ((N : ℝ) / ((N : ℝ) + 1))) *
              eLpNorm f (ENNReal.ofReal ((N : ℝ) + 1))
                (volume.restrict Q)) := by
  subst hN
  set K : ℝ := Real.exp (|Λ| * R₀ ^ 2) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  set C : ℝ := K * ((1 - r ^ 2) ^ (-1 / p) + 1) with hC
  refine ⟨C, by positivity, ?_⟩
  intro R hR hRR₀ X₀ Q Qr hQ hQr a b c f u ha hb hc hell hbd hsub
  obtain ⟨ut, ux, uxx, hW, hineq⟩ := hsub
  obtain ⟨hu, -, -, hut, -, -, hdt⟩ := isW21pSobolev_re hW
  set t₀ := X₀.2 with ht₀
  set A := t₀ - R ^ 2 with hA
  have hX0 : ∀ X : E₀ × ℝ, ‖X.1 - X₀.1‖ = 0 := fun X => by
    rw [Subsingleton.elim (X.1 - X₀.1) 0, norm_zero]
  have hpre : eE ⁻¹' Q = Ioo A t₀ := by
    ext t
    simp only [mem_preimage, hQ, Set.mem_ofPred_eq, hX0, mem_Ioo, eE_apply]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨hR, h1, h2⟩
  have hpreR : eE ⁻¹' Qr = Ioo (t₀ - (r * R) ^ 2) t₀ := by
    ext t
    simp only [mem_preimage, hQr, Set.mem_ofPred_eq, hX0, mem_Ioo, eE_apply]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by positivity, h1, h2⟩
  have hQo : IsOpen Q := by
    rw [hQ]
    exact (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hQm : MeasurableSet Q := hQo.measurableSet
  have hQrm : MeasurableSet Qr := by
    rw [hQr]
    exact ((isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))).measurableSet
  have hQi : interior Q = Q := hQo.interior_eq
  have mpQ : MeasurePreserving eE (volume.restrict (Ioo A t₀)) (volume.restrict Q) := by
    have := mp_eE.restrict_preimage hQm; rwa [hpre] at this
  have mpQr : MeasurePreserving eE (volume.restrict (Ioo (t₀ - (r * R) ^ 2) t₀))
      (volume.restrict Qr) := by
    have := mp_eE.restrict_preimage hQrm; rwa [hpreR] at this
  -- the one-dimensional data
  have h1 : (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) = 1 := by simp
  rw [h1] at hu hut
  have hφw : HasWeakLineDerivOn volume ⟨Ioo A t₀, isOpen_Ioo⟩ (u ∘ eE) (ut ∘ eE) 1 :=
    hasWeakLineDerivOn_comp_eE (Ω := ⟨interior Q, isOpen_interior⟩)
      (by simp only [TopologicalSpace.Opens.coe_mk, hQi, hpre]) hdt
  have hφi : IntegrableOn (u ∘ eE) (Ioo A t₀) :=
    memLp_one_iff_integrable.mp (hu.comp_measurePreserving mpQ)
  have hφ'i : IntegrableOn (ut ∘ eE) (Ioo A t₀) :=
    memLp_one_iff_integrable.mp (hut.comp_measurePreserving mpQ)
  have hcb : ∀ t ∈ Ioo A t₀, (c ∘ eE) t ≤ |Λ| := fun t ht => by
    have hmem : eE t ∈ Q := by rw [← mem_preimage, hpre]; exact ht
    exact (le_abs_self _).trans ((hbd _ hmem).2.2.trans (le_abs_self Λ))
  have hineq' : ∀ᵐ t ∂(volume.restrict (Ioo A t₀)),
      (ut ∘ eE) t - (c ∘ eE) t * (u ∘ eE) t ≤ (f ∘ eE) t := by
    have := mpQ.quasiMeasurePreserving.ae hineq
    filter_upwards [this] with t ht
    simpa using ht
  -- the case of an infinite `L¹` norm of `f`
  have hR0 : R ^ (((0 : ℕ) : ℝ) / (((0 : ℕ) : ℝ) + 1)) = 1 := by simp
  by_cases hfi : Integrable f (volume.restrict Q)
  swap
  · have htop : eLpNorm f (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) (volume.restrict Q) = ⊤ := by
      rw [h1]
      by_contra hne
      exact hfi (memLp_one_iff_integrable.mp (lt_top_iff_ne_top.mpr hne))
    refine Eventually.of_forall fun X => ?_
    rw [htop, hR0, ENNReal.ofReal_one, one_mul, add_top,
      ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)]
    exact le_top
  have hfi' : IntegrableOn (f ∘ eE) (Ioo A t₀) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hfi).comp_measurePreserving mpQ)
  have hAt : A ≤ t₀ := by rw [hA]; nlinarith [sq_nonneg R]
  obtain ⟨v, hvc, hae, hvb⟩ := ode_core hAt (abs_nonneg Λ) hφw hφ'i hφi hcb hineq' hfi'
  set F : ℝ := ∫ τ in A..t₀, |(f ∘ eE) τ| with hF
  have hexp : Real.exp (|Λ| * (t₀ - A)) ≤ K := by
    rw [hK]; refine Real.exp_le_exp.mpr ?_
    rw [hA, show t₀ - (t₀ - R ^ 2) = R ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRR₀ 2) (abs_nonneg _)
  -- `ofReal F ≤ ‖f‖_{L¹(Q)}`
  have hFle : ENNReal.ofReal F ≤ eLpNorm f (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1))
      (volume.restrict Q) := by
    rw [h1]
    have e1 : eLpNorm f 1 (volume.restrict Q) = eLpNorm (f ∘ eE) 1 (volume.restrict (Ioo A t₀)) :=
      (eLpNorm_comp_measurePreserving hfi.aestronglyMeasurable mpQ).symm
    have e2 : F = ∫ τ in Ioo A t₀, |(f ∘ eE) τ| := by
      rw [hF, intervalIntegral.integral_of_le hAt, integral_Ioc_eq_integral_Ioo]
    rw [e1, eLpNorm_one_eq_lintegral_eNorm hfi'.aestronglyMeasurable, e2,
      ofReal_integral_eq_lintegral_ofReal hfi'.abs
      (Eventually.of_forall fun τ => abs_nonneg _)]
    refine lintegral_mono fun τ => ?_
    rw [Real.eNorm_eq_ofReal_abs]
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg hAt fun τ _ => abs_nonneg _
  -- the average over the lower part `J`
  set J := Ioo A (t₀ - (r * R) ^ 2) with hJ
  have hJsub : J ⊆ Ioo A t₀ :=
    Ioo_subset_Ioo_right (show t₀ - (r * R) ^ 2 ≤ t₀ by nlinarith [sq_nonneg (r * R)])
  have hvolJ : volume J = ENNReal.ofReal ((1 - r ^ 2) * R ^ 2) := by
    rw [hJ, Real.volume_Ioo]; congr 1; rw [hA]; ring
  -- the a.e. conclusion on `Qr`
  rw [← mpQr.map_eq, measurableEmbedding_eE.ae_map_iff]
  have hAle : A ≤ t₀ - (r * R) ^ 2 := by
    rw [hA]
    have : r * R < R := by nlinarith
    have : 0 < r * R := by positivity
    nlinarith
  have hae' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hAle) hae
  filter_upwards [hae', ae_restrict_mem measurableSet_Ioo] with t ht htI
  simp only [Function.comp_apply] at ht
  rw [ht]
  have hbound : ∀ s ∈ J, v t - K * F ≤ K * max (v s) 0 := by
    intro s hs
    have := hvb s t hs.1.le (hs.2.le.trans htI.1.le) htI.2.le
    have h2 : Real.exp (|Λ| * (t₀ - A)) * (max (v s) 0 + F) ≤ K * (max (v s) 0 + F) :=
      mul_le_mul_of_nonneg_right hexp (by positivity)
    nlinarith
  -- `ofReal (v t) ≤ ofReal (K F) + ofReal ((v t − K F)⁺)`
  have hsplit : ENNReal.ofReal (v t) ≤ ENNReal.ofReal (max (v t - K * F) 0) +
      ENNReal.ofReal K * ENNReal.ofReal F := by
    rw [← ENNReal.ofReal_mul hK0.le, ← ENNReal.ofReal_add (le_max_right _ _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (v t - K * F) 0])
  -- the averaged bound for `(v t − K F)⁺`
  set y := max (v t - K * F) 0 with hy
  have hy0 : 0 ≤ y := le_max_right _ _
  have hyJ : ∀ s ∈ J, y ≤ K * max (v s) 0 := fun s hs =>
    max_le (hbound s hs) (by positivity)
  have hUp : eLpNorm (fun s => max (v s) 0) (ENNReal.ofReal p) (volume.restrict J) ≤
      eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) := by
    have hm : AEStronglyMeasurable (fun X => max (u X) 0) (volume.restrict Q) :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable hu.aestronglyMeasurable
    rw [← eLpNorm_comp_measurePreserving hm mpQ]
    calc eLpNorm (fun s => max (v s) 0) (ENNReal.ofReal p) (volume.restrict J)
        = eLpNorm ((fun X => max (u X) 0) ∘ eE) (ENNReal.ofReal p) (volume.restrict J) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hJsub hae] with s hs
          simp only [Function.comp_apply] at hs ⊢
          rw [hs]
      _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hJsub le_rfl)
  have hyB : ENNReal.ofReal y ≤ ENNReal.ofReal (K * ((1 - r ^ 2) ^ (-1 / p) *
      R ^ (-2 / p))) * eLpNorm (fun s => max (v s) 0) (ENNReal.ofReal p) (volume.restrict J) := by
    have hvm : AEStronglyMeasurable (fun s => max (v s) 0) (volume.restrict J) :=
      (((continuous_id.max continuous_const).comp_continuousOn (hvc.mono
        (hJsub.trans Ioo_subset_Icc_self))).aestronglyMeasurable measurableSet_Ioo)
    set I := ∫⁻ s in J, ENNReal.ofReal (max (v s) 0 ^ p) with hI
    have hE : eLpNorm (fun s => max (v s) 0) (ENNReal.ofReal p) (volume.restrict J) =
        I ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hvm,
        ENNReal.toReal_ofReal hp.le, hI]
      congr 1
      refine lintegral_congr fun s => ?_
      rw [Real.eNorm_eq_ofReal (le_max_right _ _),
        ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hp.le]
    have hint : ENNReal.ofReal (y ^ p) * volume J ≤ ENNReal.ofReal (K ^ p) * I := by
      rw [← setLIntegral_const, hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.mul_rpow hK0.le (le_max_right _ _)]
      exact Real.rpow_le_rpow hy0 (hyJ s hs) hp.le
    have hpow := ENNReal.rpow_le_rpow hint (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul hy0, ← Real.rpow_mul hK0.le, mul_one_div_cancel hp.ne',
      Real.rpow_one, Real.rpow_one, hvolJ,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← hE] at hpow
    set x : ℝ := ((1 - r ^ 2) * R ^ 2) ^ (1 / p) with hx
    have hx0 : 0 < x := by positivity
    have hxinv : (1 - r ^ 2) ^ (-1 / p) * R ^ (-2 / p) = x⁻¹ := by
      rw [hx, ← Real.rpow_neg (by positivity), Real.mul_rpow hr2.le (by positivity),
        ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      congr 1 <;> [ring_nf; (congr 1; push_cast; ring)]
    rw [hxinv]
    calc ENNReal.ofReal y = ENNReal.ofReal y * ENNReal.ofReal x * ENNReal.ofReal x⁻¹ := by
          rw [mul_assoc, ← ENNReal.ofReal_mul hx0.le, mul_inv_cancel₀ hx0.ne', ENNReal.ofReal_one,
            mul_one]
      _ ≤ ENNReal.ofReal K * eLpNorm (fun s => max (v s) 0) (ENNReal.ofReal p)
            (volume.restrict J) * ENNReal.ofReal x⁻¹ := mul_le_mul_left hpow _
      _ = _ := by rw [ENNReal.ofReal_mul hK0.le]; ring
  -- conclusion
  have hR2 : R ^ (-(((0 : ℕ) : ℝ) + 2) / p) = R ^ (-2 / p) := by norm_num
  rw [hR2, hR0, ENNReal.ofReal_one, one_mul]
  refine hsplit.trans ?_
  have hCa : K * ((1 - r ^ 2) ^ (-1 / p) * R ^ (-2 / p)) ≤ C * R ^ (-2 / p) := by
    rw [hC]
    have := Real.rpow_pos_of_pos hR (-2 / p)
    have := Real.rpow_pos_of_pos hr2 (-1 / p)
    nlinarith
  have hCb : K ≤ C := by
    rw [hC]; have := Real.rpow_pos_of_pos hr2 (-1 / p); nlinarith
  calc ENNReal.ofReal y + ENNReal.ofReal K * ENNReal.ofReal F
      ≤ ENNReal.ofReal (K * ((1 - r ^ 2) ^ (-1 / p) * R ^ (-2 / p))) *
          eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) +
        ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) (volume.restrict Q) :=
        add_le_add (hyB.trans (mul_le_mul_right hUp _)) (mul_le_mul_right hFle _)
    _ ≤ ENNReal.ofReal (C * R ^ (-2 / p)) *
          eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) +
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal (((0 : ℕ) : ℝ) + 1)) (volume.restrict Q) :=
        add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCa) _)
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCb) _)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C), mul_add, mul_assoc]

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
