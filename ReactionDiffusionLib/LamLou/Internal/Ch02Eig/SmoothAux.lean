/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.LpLimit
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.BoundaryBridge
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Existence
public import Mathlib.Topology.UniformSpace.UniformConvergence
import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Gauge
import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCBoundary
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WeakToStrong
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift

/-!
# Auxiliary lemmas for the smoothing property of the period map (internal)

* `exists_unif_lim`: a sequence of continuous functions with
  `‖F n − F m‖ ≤ B (2^{−n} + 2^{−m})` on `S` converges uniformly on `S` to a continuous limit.
* `diff_pde`, `diff_bc`: the difference of two solutions of the homogeneous oblique problem in
  Krylov form is a solution (boundary datum `g − g'`).
* `ae_bound_of_sup`: a sup bound of a continuous representative gives an a.e. bound of the
  Krylov function.
* `ae_shift_Ioc`, `ae_shift_Ioo`: a.e. identities on `Ω × (0, 2T)` restrict to the time-`T`
  translates on `Ω × (0, T)`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ}

/-- **Uniform limits of geometric Cauchy sequences** (see the module docstring). -/
theorem exists_unif_lim {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [CompleteSpace E] {S : Set X} {F : ℕ → X → E} {B : ℝ} (hF : ∀ n, ContinuousOn (F n) S)
    (hB : ∀ n m, ∀ x ∈ S, ‖F n x - F m x‖ ≤ B * ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m)) :
    ∃ G : X → E, ContinuousOn G S ∧ ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
  have hg : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hB0 : ∀ x ∈ S, 0 ≤ B := fun x hx => by
    have h := hB 0 0 x hx
    simp only [sub_self, norm_zero, pow_zero] at h
    linarith
  have hcs : ∀ x ∈ S, CauchySeq fun n => F n x := fun x hx => by
    refine cauchySeq_of_le_tendsto_0 (fun N => B * (2 * (1 / 2 : ℝ) ^ N)) (fun n m K hn hm => ?_)
      (by simpa using (hg.const_mul 2).const_mul B)
    rw [dist_eq_norm]
    exact (hB n m x hx).trans (mul_le_mul_of_nonneg_left (geom_le K n m hn hm) (hB0 x hx))
  set G : X → E := fun x => limUnder atTop fun n => F n x with hG
  have hlim : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := fun x hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcs x hx))
  have hbd : ∀ n, ∀ x ∈ S, ‖F n x - G x‖ ≤ B * (1 / 2 : ℝ) ^ n := by
    intro n x hx
    have h1 : Tendsto (fun m => ‖F n x - F m x‖) atTop (𝓝 ‖F n x - G x‖) :=
      (tendsto_const_nhds.sub (hlim x hx)).norm
    have h2 : Tendsto (fun m => B * ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m)) atTop
        (𝓝 (B * ((1 / 2 : ℝ) ^ n + 0))) := (tendsto_const_nhds.add hg).const_mul B
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun m => hB n m x hx
  refine ⟨G, ?_, hlim⟩
  have hU : TendstoUniformlyOn F G atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev : ∀ᶠ n in atTop, B * (1 / 2 : ℝ) ^ n < ε := by
      have : Tendsto (fun n => B * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using hg.const_mul B
      exact this.eventually (gt_mem_nhds hε)
    filter_upwards [hev] with n hn x hx
    rw [dist_eq_norm, norm_sub_rev]
    exact (hbd n x hx).trans_lt hn
  exact hU.continuousOn (Frequently.of_forall hF)

/-- Two complex numbers with zero imaginary part. -/
theorem norm_sub_of_im_eq_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    ‖z - w‖ = |z.re - w.re| := by
  have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
  have hw' : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw])
  rw [hz', hw', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp

/-- The PDE of a difference. -/
theorem diff_pde {μ : Measure (ℝ × (Fin N → ℝ))} {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
    {u ut u' ut' : ℝ × (Fin N → ℝ) → ℂ} {ux ux' : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {uxx uxx' : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ}
    (h : ∀ᵐ z ∂μ, ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
      (cK z : ℂ) * u z + 0)
    (h' : ∀ᵐ z ∂μ, ut' z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx' i j z + ∑ i, (bK i z : ℂ) * ux' i z +
      (cK z : ℂ) * u' z + 0) :
    ∀ᵐ z ∂μ, (ut - ut') z = ∑ i, ∑ j, (aK z i j : ℂ) * (uxx - uxx') i j z +
      ∑ i, (bK i z : ℂ) * (ux - ux') i z + (cK z : ℂ) * (u - u') z + 0 := by
  filter_upwards [h, h'] with z h1 h2
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2]
  ring

/-- The boundary condition of a difference. -/
theorem diff_bc {p : ℝ≥0∞} {Q : Set (ℝ × (Fin N → ℝ))} (hQ : MeasurableSet Q)
    {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
    {u u' g g' : ℝ × (Fin N → ℝ) → ℂ} {ux ux' : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    (h : IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z))
    (h' : IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g' z)) :
    IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * (ux - ux') i z + (γ z : ℂ) * (u - u') z -
      (g - g') z) := by
  have hneg := IVP.IsW01pZero.timeMul hQ (m := fun _ => -1) (C := 1) contDiff_const
    (fun _ _ => by norm_num) h'
  have hs := BoundaryStraightening.IsW01pZero.add h hneg
  convert hs using 1
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  push_cast
  ring

/-- **A sup bound of a representative is an a.e. bound** of the Krylov function. -/
theorem ae_bound_of_sup {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T : ℝ}
    {u : ℝ × (Fin N → ℝ) → ℂ} {U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} {M : ℝ}
    (hUae : U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∘ toTimeFirst)
    (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ‖U X‖ ≤ M) :
    ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})), ‖u z‖ ≤ M := by
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQ
  have hQm : MeasurableSet Q := measurableSet_cyl hΩ T
  have hpre : toTimeFirst ⁻¹' Q = Ω ×ˢ Ioo 0 T := preimage_toTimeFirst_cyl Ω T
  have h1 : u ∘ toTimeFirst =ᵐ[volume.restrict (toTimeFirst ⁻¹' Q)]
      (fun z => U (ParabolicEmbedding.Bounded.toSpaceFirst z)) ∘ toTimeFirst := by
    rw [hpre]
    have := ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self) hUae
    filter_upwards [this] with X hX
    simp only [Function.comp_apply] at hX ⊢
    rw [← hX]
    rfl
  have h2 := ae_eq_of_comp_toTimeFirst hQm h1
  filter_upwards [h2, ae_restrict_mem hQm] with z hz hzQ
  rw [hz]
  have hz' : toTimeFirst (ParabolicEmbedding.Bounded.toSpaceFirst z) ∈ Q := by
    simpa [ParabolicEmbedding.Bounded.toSpaceFirst, toTimeFirst] using hzQ
  rw [← mem_preimage, hpre] at hz'
  exact hM _ ⟨subset_closure hz'.1, Ioo_subset_Icc_self hz'.2⟩

/-- The time-`T` translation `X ↦ X + (0, T)` maps `Ω × (0, T)` onto `Ω × (T, 2T)`. -/
theorem preimage_add_time_Ioo (Ω : Set (EuclideanSpace ℝ (Fin N))) (T : ℝ) :
    (· + ((0 : EuclideanSpace ℝ (Fin N)), T)) ⁻¹' (Ω ×ˢ Ioo T (2 * T)) = Ω ×ˢ Ioo 0 T := by
  ext X
  simp only [mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith

/-- **Translation of an a.e. identity on `Ω × (0, 2T)`** to `Ω × (0, T)`. -/
theorem ae_shift {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) {T : ℝ} {I : Set ℝ}
    (hI : Ioo T (2 * T) ⊆ I) {F G : EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (h : F =ᵐ[volume.restrict (Ω ×ˢ I)] G) :
    (fun X => F (X + ((0 : EuclideanSpace ℝ (Fin N)), T))) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)]
      fun X => G (X + ((0 : EuclideanSpace ℝ (Fin N)), T)) := by
  have hmp := (measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) ((0 : EuclideanSpace ℝ (Fin N)), T)
      ).restrict_preimage (hΩ.measurableSet.prod measurableSet_Ioo :
        MeasurableSet (Ω ×ˢ Ioo T (2 * T)))
  rw [preimage_add_time_Ioo] at hmp
  exact hmp.quasiMeasurePreserving.ae_eq_comp
    (ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl hI) h)

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
