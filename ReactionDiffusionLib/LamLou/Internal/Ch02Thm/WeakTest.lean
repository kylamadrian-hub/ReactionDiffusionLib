/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.FreqMono
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Indep

/-!
# Testing periodic solutions with tensor test functions (internal, Theorem 2.2.13 (ii))

For `ζ` a test function on `Ω` and `χ` a test function on `(0, 1)`:

* (`integral_tensor_time`) if `f` is continuous on `Ω̄ × [0, 1]` with weak time derivative
  `f'`, then
  `∫_0^1 χ'(t) ∫_Ω ζ f(·, t) dt = −∫∫ ζ(x) χ(t) f'`;
* (`PerData.integral_tensor_eq`) for a solution of `φ_t − d Δφ − c φ = l φ` a.e.,
  `∫_0^1 χ' m = −∫_0^1 χ R` with `m(t) = ∫_Ω ζ φ(·, t)` and
  `R(t) = ∫_Ω ζ (c + l) φ(·, t) − d ∫_Ω ∇ζ · ∇φ(·, t)` (the weak form of the equation).

These are the tensor-test computations of the separation argument in the proof of Lam–Lou,
Theorem 2.2.13 (p. 49), carried out in the weak setting.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal Distributions ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- A tensor product of test functions vanishes off `Ω × (0, 1)`. -/
theorem tensor_vanish {Ω : Set E} {hΩ : IsOpen Ω} (ζ : 𝓓(⟨Ω, hΩ⟩, ℝ)) (g : ℝ → ℝ)
    (hg : ∀ t ∉ Ioo (0 : ℝ) 1, g t = 0) (f : E × ℝ → ℝ) :
    ∀ X ∉ Ω ×ˢ Ioo (0 : ℝ) 1, ζ X.1 * g X.2 * f X = 0 := by
  intro X hX
  by_cases h : X.1 ∈ Ω
  · have h2 : X.2 ∉ Ioo (0 : ℝ) 1 := fun h2 => hX ⟨h, h2⟩
    simp [hg X.2 h2]
  · have : ζ X.1 = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (ζ.tsupport_subset h')
    simp [this]

/-- The whole-space integral of a tensor-weighted function is the integral over the cylinder. -/
theorem integral_tensor_eq_cyl {Ω : Set E} {hΩ : IsOpen Ω} (ζ : 𝓓(⟨Ω, hΩ⟩, ℝ)) (g : ℝ → ℝ)
    (hg : ∀ t ∉ Ioo (0 : ℝ) 1, g t = 0) (f : E × ℝ → ℝ) :
    ∫ X, ζ X.1 * g X.2 * f X = ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ζ X.1 * g X.2 * f X :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (tensor_vanish ζ g hg f)).symm

/-- Fubini for a tensor-weighted function on the cylinder, time outside. -/
theorem integral_cyl_tensor {Ω : Set E} {ζ : E → ℝ} {g : ℝ → ℝ} {f : E × ℝ → ℝ}
    (h : IntegrableOn (fun X => ζ X.1 * g X.2 * f X) (Ω ×ˢ Ioo (0 : ℝ) 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ζ X.1 * g X.2 * f X =
      ∫ t in Ioo (0 : ℝ) 1, g t * ∫ x in Ω, ζ x * f (x, t) := by
  rw [integral_cyl_time h]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)

theorem hasDerivAt_testFun (χ : 𝓓(unitIoo, ℝ)) (t : ℝ) :
    lineDeriv ℝ (χ : ℝ → ℝ) t 1 = deriv (χ : ℝ → ℝ) t := by
  rw [((χ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- **Tensor test of a weak time derivative.** -/
theorem integral_tensor_time {Ω : Set E} {O : Opens (E × ℝ)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hO : (O : Set (E × ℝ)) = Ω ×ˢ Ioo 0 1) {f f' : E × ℝ → ℝ}
    (hfc : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) (hf : HasWeakLineDerivOn volume O f f' (0, 1))
    (ζ : 𝓓(⟨Ω, hΩo⟩, ℝ)) (χ : 𝓓(unitIoo, ℝ)) :
    ∫ t in Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t * ∫ x in Ω, ζ x * f (x, t) =
      -∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ζ X.1 * χ X.2 * f' X := by
  have hIoo : ((⟨Ω, hΩo⟩ : Opens E) : Set E) ×ˢ (unitIoo : Set ℝ) ⊆ O := hO.ge
  have h1 := hf.integral_lineDeriv_smul_eq_neg_integral_smul (tensorTest hIoo ζ χ)
  simp only [lineDeriv_tensorTest_snd, tensorTest_apply, smul_eq_mul, hasDerivAt_testFun] at h1
  rw [integral_tensor_eq_cyl ζ _ (deriv_testFun_vanish χ),
    integral_tensor_eq_cyl ζ _ (testFun_vanish χ)] at h1
  rw [← h1]
  have hζc : Continuous (ζ : E → ℝ) := ζ.continuous
  have hχc : Continuous (deriv (χ : ℝ → ℝ)) := χ.contDiff.continuous_deriv (by simp)
  refine (integral_cyl_tensor ?_).symm
  exact integrableOn_cyl_of_continuousOn hΩb (((hζc.comp continuous_fst).mul
    (hχc.comp continuous_snd)).continuousOn.mul hfc)

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- **The weak form of the equation** `u_t − d Δu − c u = l u`, tested with `ζ(x) χ(t)`. -/
theorem integral_tensor_eq (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d l : ℝ}
    (hueq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = l * u X)
    (ζ : 𝓓(⟨Ω, hu.isOpen⟩, ℝ)) (χ : 𝓓(unitIoo, ℝ)) :
    ∫ t in Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t * ∫ x in Ω, ζ x * u (x, t) =
      -∫ t in Ioo (0 : ℝ) 1, χ t * ((∫ x in Ω, ζ x * ((c (x, t) + l) * u (x, t))) -
        d * ∫ x in Ω, ∑ i, fderiv ℝ (ζ : E → ℝ) x (EuclideanSpace.single i 1) *
          Du (x, t) (EuclideanSpace.single i 1)) := by
  have hQm := hu.measurableSet
  have hζc : Continuous (ζ : E → ℝ) := ζ.continuous
  have hχc : Continuous (χ : ℝ → ℝ) := χ.continuous
  have hDζ : Continuous (fderiv ℝ (ζ : E → ℝ)) := ζ.contDiff.continuous_fderiv (by simp)
  rw [integral_tensor_time hu.isOpen hu.bdd hu.hO hu.cont hu.weak_t ζ χ, neg_inj]
  -- the multiplier `v = ζ χ`
  set v : E × ℝ → ℝ := fun X => ζ X.1 * χ X.2 with hv
  set Dv : E × ℝ → E →L[ℝ] ℝ := fun X => χ X.2 • fderiv ℝ (ζ : E → ℝ) X.1 with hDv
  have hvc : Continuous v := (hζc.comp continuous_fst).mul (hχc.comp continuous_snd)
  have hDvc : Continuous Dv := (hχc.comp continuous_snd).smul (hDζ.comp continuous_fst)
  have hvF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1 :=
    fun X _ => ((ζ.contDiff.differentiable (by simp)) X.1).hasFDerivAt.mul_const (χ X.2)
  have hlap := hu.integral_mul_lap_eq hΩ hvc.continuousOn hDvc.continuousOn hvF
  have I1 := hu.integrableOn_mul_lap (f := v) hvc.continuousOn
  have I2 : IntegrableOn (fun X => v X * ((c X + l) * u X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (hvc.continuousOn.mul
      ((hc.add continuousOn_const).mul hu.cont))
  have I3 : IntegrableOn (fun X => ∑ i, Dv X (EuclideanSpace.single i 1) *
      Du X (EuclideanSpace.single i 1)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (continuousOn_finsetSum _ fun i _ =>
      (hDvc.continuousOn.clm_apply continuousOn_const).mul (hu.contDi i))
  have hae : (fun X => ζ X.1 * χ X.2 * ut X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)]
      fun X => d * (v X * ∑ i, uxx i i X) + v X * ((c X + l) * u X) := by
    filter_upwards [hueq] with X h
    rw [← Finset.mul_sum] at h
    simp only [hv]
    linear_combination ζ X.1 * χ X.2 * h
  rw [integral_congr_ae hae, integral_add (I1.const_mul d) I2, integral_const_mul, hlap]
  set F : E × ℝ → ℝ := fun X => ζ X.1 * ((c X + l) * u X) - d * ∑ i,
    fderiv ℝ (ζ : E → ℝ) X.1 (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)
    with hF
  have hFc : ContinuousOn F (closure Ω ×ˢ Icc 0 1) :=
    ((hζc.comp continuous_fst).continuousOn.mul ((hc.add continuousOn_const).mul hu.cont)).sub
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        ((hDζ.comp continuous_fst).continuousOn.clm_apply continuousOn_const).mul (hu.contDi i)))
  have hL : d * -(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, Dv X (EuclideanSpace.single i 1) *
      Du X (EuclideanSpace.single i 1)) +
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, v X * ((c X + l) * u X) =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (fun _ => (1 : ℝ)) X.1 * χ X.2 * F X := by
    rw [mul_neg, ← integral_const_mul, neg_add_eq_sub, ← integral_sub I2 (I3.const_mul d)]
    refine setIntegral_congr_fun hQm fun X _ => ?_
    simp only [hv, hDv, hF, smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [hL, integral_cyl_tensor (ζ := fun _ => (1 : ℝ)) (g := (χ : ℝ → ℝ)) (f := F)]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hsl : ∀ {g : E × ℝ → ℝ}, ContinuousOn g (closure Ω ×ˢ Icc 0 1) →
        IntegrableOn (fun x => g (x, t)) Ω := fun {g} hg =>
      ((hg.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
        ⟨hx, Ioo_subset_Icc_self ht⟩).integrableOn_compact hu.bdd.isCompact_closure).mono_set
        subset_closure
    simp only [hF, one_mul]
    rw [integral_sub, integral_const_mul]
    · exact hsl ((hζc.comp continuous_fst).continuousOn.mul
        ((hc.add continuousOn_const).mul hu.cont))
    · exact (hsl (continuousOn_finsetSum _ fun i _ =>
        ((hDζ.comp continuous_fst).continuousOn.clm_apply continuousOn_const).mul
          (hu.contDi i))).const_mul d
  · exact integrableOn_cyl_of_continuousOn hu.bdd
      ((continuousOn_const.mul (hχc.comp continuous_snd).continuousOn).mul hFc)

end PerData

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm

end
