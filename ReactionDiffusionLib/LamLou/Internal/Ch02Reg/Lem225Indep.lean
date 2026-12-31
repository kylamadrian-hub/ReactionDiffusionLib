/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Eq
import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Lam–Lou, Lemma 2.2.5, equality case: `c − ĉ` is independent of `x` (internal)

Lam–Lou, proof of Lemma 2.2.5 (p. 39). Suppose `Dᵢφ/φ (x, t) = G1ᵢ(x)` for `x ∈ Ω`, `t ∈ (0, 1)`
and `φ_t / φ = c − ĉ` almost everywhere in `Ω × (0, 1)`. For a test function `χ` on `(0, 1)`,
`Λ(x) = ∫_0^1 χ'(t) log φ(x, t) dt` has zero line derivatives (`∫_0^1 χ' = 0`), so it is
constant on the connected set `Ω` (`eq_of_hasLineDerivAt_zero`). Testing the weak time
derivative of `log φ` with `ζ(x) χ(t)` then shows that `x ↦ ∫_0^1 χ(t) (c(x, t) − ĉ(x)) dt` is
constant on `Ω`; since `χ` is arbitrary, `c(x, t) − ĉ(x)` does not depend on `x` for
`t ∈ (0, 1)`, hence for all `t` by continuity and periodicity (`LogAvgHyp.indep_of_dt_log`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TopologicalSpace
open scoped ENNReal NNReal Distributions

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **Zero line derivatives on a connected open set**: the function is constant. -/
theorem eq_of_hasLineDerivAt_zero {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {f : E → ℝ} (hf : ∀ x ∈ Ω, ∀ v : E, HasLineDerivAt ℝ f 0 x v) {x y : E} (hx : x ∈ Ω)
    (hy : y ∈ Ω) : f x = f y := by
  have hloc : ∀ x ∈ Ω, f =ᶠ[𝓝 x] fun _ => f x := by
    intro x hx
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩo x hx
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    set g : ℝ → ℝ := fun s => f (x + s • (y - x)) with hg
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ∈ Metric.ball x r := fun s hs => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      calc s * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ < r := by simpa using hy
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 s := fun s hs => by
      have h1 := hf _ (hrΩ (hseg s hs)) (y - x)
      unfold HasLineDerivAt at h1
      have h2 : HasDerivAt (fun u => f (x + s • (y - x) + u • (y - x))) 0 (s - s) := by
        rwa [sub_self]
      refine (h2.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp only [hg]
      congr 1
      rw [sub_smul]
      abel
    have hc : ContinuousOn g (Icc 0 1) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
    have h3 := constant_of_has_deriv_right_zero hc
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
    simpa [hg] using h3
  have hdiff : DifferentiableOn ℝ f Ω := fun z hz =>
    ((hasFDerivAt_const (f z) z).congr_of_eventuallyEq (hloc z hz)).differentiableAt
      |>.differentiableWithinAt
  have hfd : EqOn (fderiv ℝ f) 0 Ω := fun z hz => by
    rw [(hloc z hz).fderiv_eq]
    simp
  exact hΩo.is_const_of_fderiv_eq_zero hΩc hdiff hfd hx hy

/-- A function vanishing off `(0, 1)` times any function: the integral over `ℝ` is over
`[0, 1]`. -/
theorem integral_eq_of_vanish {ψ : ℝ → ℝ} (hψ : ∀ t ∉ Ioo (0 : ℝ) 1, ψ t = 0) (g : ℝ → ℝ) :
    ∫ t, ψ t * g t = ∫ t in (0 : ℝ)..1, ψ t * g t := by
  rw [intervalIntegral_eq_Ioo]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  simp [hψ t ht]

theorem testFun_vanish (χ : 𝓓(unitIoo, ℝ)) : ∀ t ∉ Ioo (0 : ℝ) 1, χ t = 0 :=
  fun _ ht => image_eq_zero_of_notMem_tsupport fun h' => ht (χ.tsupport_subset h')

theorem deriv_testFun_vanish (χ : 𝓓(unitIoo, ℝ)) :
    ∀ t ∉ Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t = 0 :=
  fun _ ht => Function.notMem_support.1 fun h' => ht (χ.tsupport_subset (support_deriv_subset h'))

/-- The derivative of a test function on `(0, 1)` integrates to zero over `[0, 1]`. -/
theorem integral_deriv_testFun (χ : 𝓓(unitIoo, ℝ)) :
    ∫ t in (0 : ℝ)..1, deriv (χ : ℝ → ℝ) t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ((χ.contDiff.differentiable (by simp)) t).hasDerivAt)
    ((χ.contDiff.continuous_deriv (by simp)).intervalIntegrable 0 1),
    testFun_vanish χ 0 (by simp), testFun_vanish χ 1 (by simp), sub_self]

/-- Fubini for a tensor product, with the spatial integral outside. -/
theorem integral_tensor_mul' {F : E → ℝ} {G : ℝ → ℝ} {V : E × ℝ → ℝ}
    (h : Integrable (fun X => F X.1 * G X.2 * V X)) :
    ∫ X, F X.1 * G X.2 * V X = ∫ x, F x * ∫ t, G t * V (x, t) := by
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

namespace LogAvgHyp

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- **`Λ(x) = ∫_0^1 χ'(t) log φ(x, t) dt` is constant on `Ω`.** -/
theorem timeTest_log_const (h : LogAvgHyp Ω O φ Du uxx ut) (hΩc : IsPreconnected Ω)
    (hG : ∀ i, ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, dlog φ Du i (x, t) = G1 φ Du i x)
    (χ : 𝓓(unitIoo, ℝ)) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∫ t in (0 : ℝ)..1, deriv (χ : ℝ → ℝ) t * Real.log (φ (x, t)) =
      ∫ t in (0 : ℝ)..1, deriv (χ : ℝ → ℝ) t * Real.log (φ (y, t)) := by
  set χ' := deriv (χ : ℝ → ℝ) with hχ'
  refine eq_of_hasLineDerivAt_zero (f := fun x => ∫ t in (0 : ℝ)..1, χ' t * Real.log (φ (x, t)))
    h.isOpen hΩc (fun x hx v => ?_) hx hy
  have hχc : ContinuousOn (fun X : E × ℝ => χ' X.2) (Ω ×ˢ Icc 0 1) :=
    ((χ.contDiff.continuous_deriv (by simp)).comp continuous_snd).continuousOn
  have h1 := hasLineDerivAt_timeInt (f := fun X => χ' X.2 * Real.log (φ X))
    (f' := fun X => χ' X.2 * (Du X v / φ X)) (v := v) h.isOpen
    (hχc.mul (h.cont_log.mono h.subset_closure_Icc))
    (hχc.mul (((h.contD.clm_apply continuousOn_const).div h.cont fun X hX =>
      (h.pos X hX).ne').mono h.subset_closure_Icc)) (fun X hX => ?_) hx
  · have hval : ∫ t in (0 : ℝ)..1, χ' t * (Du (x, t) v / φ (x, t)) = 0 := by
      have e : ∀ t ∈ Ioo (0 : ℝ) 1, Du (x, t) v / φ (x, t) = ∑ i, v i * G1 φ Du i x :=
        fun t ht => by
          rw [← Comparison.sum_mul_apply_single (Du (x, t)) v, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by rw [← hG i x hx t ht, dlog, mul_div_assoc]
      rw [intervalIntegral_eq_Ioo, setIntegral_congr_fun measurableSet_Ioo
        (g := fun t => χ' t * ∑ i, v i * G1 φ Du i x) fun t ht => by simp only [e t ht],
        integral_mul_const, ← intervalIntegral_eq_Ioo, integral_deriv_testFun, zero_mul]
    simpa only [hval] using h1
  · have h2 := (h.hasFDeriv X hX).hasLineDerivAt v
    unfold HasLineDerivAt at h2 ⊢
    have hne : φ (X.1 + (0 : ℝ) • v, X.2) ≠ 0 := by
      simpa using (h.pos X (h.subset_closure_Icc hX)).ne'
    convert (h2.log hne).const_mul (χ' X.2) using 1
    simp [div_eq_mul_inv]

/-- **`c − ĉ` is independent of `x`**, from `Dᵢφ/φ = G1ᵢ` and `φ_t / φ = c − ĉ`. -/
theorem indep_of_dt_log (h : LogAvgHyp Ω O φ Du uxx ut) (hΩc : IsPreconnected Ω)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hG : ∀ i, ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, dlog φ Du i (x, t) = G1 φ Du i x)
    (hB : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X / φ X = c X - ∫ t in (0 : ℝ)..1, c (X.1, t)) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ,
      c (x, t) - (∫ s in (0 : ℝ)..1, c (x, s)) = c (y, t) - ∫ s in (0 : ℝ)..1, c (y, s) := by
  have hΩo := h.isOpen
  set ĉ : E → ℝ := fun x => ∫ s in (0 : ℝ)..1, c (x, s) with hĉdef
  set F : E × ℝ → ℝ := fun X => c X - ĉ X.1 with hFdef
  have hcc' : ContinuousOn c (closure Ω ×ˢ Icc 0 1) := hcc.mono (prod_mono subset_rfl
    (subset_univ _))
  have hĉ : ContinuousOn ĉ (closure Ω) := continuousOn_timeInt h.bdd.isCompact_closure hcc'
  have hFc : ContinuousOn F (closure Ω ×ˢ univ) :=
    hcc.sub (hĉ.comp continuousOn_fst fun X hX => hX.1)
  have hFslice : ∀ x ∈ closure Ω, Continuous fun t => F (x, t) := fun x hx =>
    continuousOn_univ.1 (hFc.comp (continuousOn_const.prodMk continuousOn_id)
      fun t _ => ⟨hx, mem_univ t⟩)
  -- the weak time derivative of `log φ` is `F`
  have hres : volume.restrict (O : Set (E × ℝ)) = volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1) := by
    rw [h.hO]
  have hw : HasWeakLineDerivOn volume O (fun X => Real.log (φ X)) F (0, 1) :=
    h.weak_log_t.congr_ae_deriv (by rw [hres]; exact hB)
  have hIoo : ((⟨Ω, hΩo⟩ : Opens E) : Set E) ×ˢ (unitIoo : Set ℝ) ⊆ O := h.hO.ge
  -- for each `χ`, `x ↦ ∫_0^1 χ F(x, ·)` is constant on `Ω`
  have key : ∀ χ : 𝓓(unitIoo, ℝ), ∀ x ∈ Ω, ∀ y ∈ Ω,
      ∫ t in (0 : ℝ)..1, χ t * F (x, t) = ∫ t in (0 : ℝ)..1, χ t * F (y, t) := by
    intro χ x₀ hx₀
    set χ' := deriv (χ : ℝ → ℝ) with hχ'
    have hχ'a : ∀ t, lineDeriv ℝ (χ : ℝ → ℝ) t 1 = χ' t := fun t => by
      rw [((χ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv,
        fderiv_apply_one_eq_deriv]
    set K := ∫ t in (0 : ℝ)..1, χ' t * Real.log (φ (x₀, t)) with hK
    set γ : E → ℝ := fun x => ∫ t in (0 : ℝ)..1, χ t * F (x, t) with hγ
    have hγc : ContinuousOn γ (closure Ω) :=
      continuousOn_timeInt h.bdd.isCompact_closure ((χ.continuous.comp
        continuous_snd).continuousOn.mul (hFc.mono (prod_mono subset_rfl (subset_univ _))))
    -- `∫ ζ (γ + K) = 0` for every test function `ζ` on `Ω`
    have htest : ∀ ζ : 𝓓(⟨Ω, hΩo⟩, ℝ), ∫ x, ζ x * (γ x + K) = 0 := by
      intro ζ
      have h1 := hw.integral_lineDeriv_smul_eq_neg_integral_smul (tensorTest hIoo ζ χ)
      have hi1 := integrable_lineDeriv_smul_of_locallyIntegrableOn hw.locallyIntegrableOn
        (tensorTest hIoo ζ χ) (0, 1)
      have hi2 := (tensorTest hIoo ζ χ).integrable_smul hw.locallyIntegrableOn_deriv
      simp only [lineDeriv_tensorTest_snd, tensorTest_apply, smul_eq_mul, hχ'a] at h1 hi1 hi2
      rw [integral_tensor_mul' hi1, integral_tensor_mul' hi2] at h1
      have e1 : ∫ x, ζ x * ∫ t, χ' t * Real.log (φ (x, t)) = ∫ x, ζ x * K := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Ω
        · simp only
          rw [integral_eq_of_vanish (deriv_testFun_vanish χ), timeTest_log_const h hΩc hG χ hx hx₀]
        · have : ζ x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h' => hx (ζ.tsupport_subset h')
          simp [this]
      have e2 : ∫ x, ζ x * ∫ t, χ t * F (x, t) = ∫ x, ζ x * γ x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hγ]
        rw [integral_eq_of_vanish (testFun_vanish χ)]
      rw [e1, e2] at h1
      have hζγ : Integrable fun x => ζ x * γ x :=
        (continuous_testFun_mul ζ (hγc.mono subset_closure)).integrable_of_hasCompactSupport
          (ζ.hasCompactSupport.mul_right)
      have hζK : Integrable fun x => ζ x * K :=
        (ζ.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport).mul_const K
      simp only [mul_add]
      rw [integral_add hζγ hζK]
      linarith
    have hae := hΩo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => γ x + K)
      (μ := volume) (((hγc.mono subset_closure).add continuousOn_const).locallyIntegrableOn
        hΩo.measurableSet) fun g hg hgc hgs => by
        simpa [smul_eq_mul] using htest ⟨g, hg, hgc, hgs⟩
    have hae' : (fun x => γ x + K) =ᵐ[volume.restrict Ω] fun _ => 0 :=
      (ae_restrict_iff' hΩo.measurableSet).2 hae
    have hEq := Measure.eqOn_open_of_ae_eq hae' hΩo
      ((hγc.mono subset_closure).add continuousOn_const) continuousOn_const
    intro y hy
    have e1 := hEq hy
    have e2 := hEq hx₀
    simp only at e1 e2
    change γ x₀ = γ y
    linarith
  intro x hx y hy t
  set H : ℝ → ℝ := fun s => F (x, s) - F (y, s) with hH
  have hHc : Continuous H := (hFslice x (subset_closure hx)).sub (hFslice y (subset_closure hy))
  have hHtest : ∀ χ : 𝓓(unitIoo, ℝ), ∫ s, χ s * H s = 0 := fun χ => by
    have hi : ∀ z ∈ closure Ω, IntervalIntegrable (fun s => χ s * F (z, s)) volume 0 1 :=
      fun z hz => (χ.continuous.mul (hFslice z hz)).intervalIntegrable 0 1
    rw [integral_eq_of_vanish (testFun_vanish χ)]
    simp only [hH, mul_sub]
    rw [intervalIntegral.integral_sub (hi x (subset_closure hx)) (hi y (subset_closure hy)),
      key χ x hx y hy, sub_self]
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := H) (μ := volume)
    (hHc.locallyIntegrable.locallyIntegrableOn _) fun g hg hgc hgs => by
      simpa [smul_eq_mul] using hHtest ⟨g, hg, hgc, hgs⟩
  have hIoo0 : EqOn H 0 (Ioo 0 1) := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' measurableSet_Ioo).2 hae) isOpen_Ioo hHc.continuousOn continuousOn_const
  have hIcc0 : EqOn H 0 (Icc 0 1) := hIoo0.of_subset_closure hHc.continuousOn
    continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have hper : Function.Periodic H 1 := fun s => by
    simp only [hH, hFdef]
    rw [hcper x (subset_closure hx), hcper y (subset_closure hy)]
  have h1 := hper.sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one, ← Int.fract] at h1
  have h2 := hIcc0 ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rw [h1] at h2
  simp only [hH, hFdef, Pi.zero_apply] at h2
  linarith

end LogAvgHyp

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
