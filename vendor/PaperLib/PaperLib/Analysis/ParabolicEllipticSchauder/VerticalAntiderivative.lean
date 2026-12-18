module

public import PaperLib.Analysis.ParabolicEllipticSchauder.EvenReflection

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Vertical Antiderivatives and Weak-PDE Localization Helpers

This module provides reusable analytic primitives for the concentric-ball $C^{1,\theta}$ bootstrap
in `LocalGradientHolder`:
* Metric thickening inclusions for concentric balls and Hölder exponent downgrading.
* Extension of divergence-form weak PDEs from test functions to $W^{1,2}_0(\Omega)$ and restriction
  to open subballs.
* Pointwise $L^\infty$ bounds for Hölder vector fields from $L^2$ bounds on a ball.
* The vertical antiderivative $G(y) = -\left(\int_{t_0}^{y_m} f(y' + s e_m)\,ds\right) e_m$ on a
  Euclidean ball $B(x_0, R)$, together with its sharp $\alpha$-Hölder estimate and weak divergence
  identity $\int_{B(x_0, R)} \langle G, \nabla \varphi \rangle = \int_{B(x_0, R)} f \varphi$.

## Main declarations

* `TauCeti.PDE.cthickening_closedBall_subset_ball`,
  `TauCeti.PDE.thickening_closedBall_subset_ball`, `TauCeti.PDE.thickening_ball_subset_ball`:
  thickening inclusions for concentric balls.
* `TauCeti.PDE.holderOnWith_of_le_exponent`, `TauCeti.PDE.holderOnWith_sub_mul`: quantitative
  Hölder downgrading and algebraic bounds.
* `TauCeti.PDE.abs_le_of_ae_le_of_continuousOn_ball`,
  `TauCeti.PDE.abs_le_of_ae_le_of_continuousOn_closedBall`: pointwise bounds from a.e. bounds and
  continuity.
* `TauCeti.PDE.weakPDE_w1p0_of_testFunction`,
  `TauCeti.PDE.energyFormH1_restrictL_ofTestFunction`,
  `TauCeti.PDE.norm_le_of_holderOnWith_and_l2`: Sobolev weak-PDE localization tools.
* `TauCeti.PDE.verticalAntiderivative`, `TauCeti.PDE.holderOnWith_verticalAntiderivative`,
  `TauCeti.PDE.setIntegral_inner_verticalAntiderivative_gradient`: vertical antiderivative on a
  ball, its $\alpha$-Hölder bound, and its weak divergence identity.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Metric, Hölder, and Pointwise Bound Helpers -/

section MetricHolderHelpers

/-- Closed `R`-thickening of `closedBall x₀ r` lies in `ball x₀ r'` whenever `r + R < r'`. -/
theorem cthickening_closedBall_subset_ball {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {r R r' : ℝ} (hR : 0 ≤ R) (hsum : r + R < r') :
    cthickening R (closedBall x₀ r) ⊆ ball x₀ r' := by
  intro y hy
  set ε : ℝ := (r' - (r + R)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hlt : infEDist y (closedBall x₀ r) < ENNReal.ofReal (R + ε) :=
    lt_of_le_of_lt (mem_cthickening_iff.mp hy)
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨z, hz, hdz⟩ := infEDist_lt_iff.mp hlt
  have hdz' : dist y z < R + ε := by
    rw [edist_dist] at hdz
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hdz
  rw [mem_ball]
  rw [mem_closedBall] at hz
  calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
    _ < (R + ε) + r := add_lt_add_of_lt_of_le hdz' hz
    _ < r' := by dsimp only [ε]; linarith

/-- Open `R`-thickening of `closedBall x₀ r` lies in `ball x₀ r'` whenever `r + R ≤ r'`. -/
theorem thickening_closedBall_subset_ball {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {r R r' : ℝ} (hsum : r + R ≤ r') :
    thickening R (closedBall x₀ r) ⊆ ball x₀ r' := by
  intro y hy
  obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.mp hy
  rw [mem_ball]
  rw [mem_closedBall] at hz
  calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
    _ < R + r := add_lt_add_of_lt_of_le hdz hz
    _ ≤ r' := by linarith

/-- Open `R`-thickening of `ball x₀ r` lies in `ball x₀ r'` whenever `r + R ≤ r'`. -/
theorem thickening_ball_subset_ball {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {r R r' : ℝ} (hsum : r + R ≤ r') :
    thickening R (ball x₀ r) ⊆ ball x₀ r' := by
  intro y hy
  obtain ⟨z, hz, hdz⟩ := mem_thickening_iff.mp hy
  rw [mem_ball] at hz ⊢
  calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
    _ < R + r := add_lt_add hdz hz
    _ ≤ r' := by linarith

/-- Downgrading a Hölder exponent on a subset of a ball of radius `R`. -/
theorem holderOnWith_of_le_exponent {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {K α₁ α₂ : ℝ≥0} {f : X → Y} {s : Set X} {x₀ : X} {R : ℝ}
    (hR : 0 < R) (hs : s ⊆ closedBall x₀ R) (hα : α₁ ≤ α₂)
    (hf : HolderOnWith K α₂ f s) :
    HolderOnWith ((K : ℝ) * (2 * R) ^ ((α₂ : ℝ) - (α₁ : ℝ))).toNNReal α₁ f s := by
  have hdiff : 0 ≤ (α₂ : ℝ) - (α₁ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hα)
  have hC : 0 ≤ (K : ℝ) * (2 * R) ^ ((α₂ : ℝ) - (α₁ : ℝ)) := by positivity
  refine holderOnWith_of_norm_sub_le hC fun x hx y hy ↦ ?_
  have hdist : ‖x - y‖ ≤ 2 * R := by
    rw [← dist_eq_norm]
    have hx' := mem_closedBall.mp (hs hx)
    have hy' := mem_closedBall.mp (hs hy)
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ R + R := add_le_add hx' hy'
      _ = 2 * R := by ring
  have hhf : ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (α₂ : ℝ) := by
    simpa only [dist_eq_norm] using hf.dist_le hx hy
  by_cases hxy : ‖x - y‖ = 0
  · have hxy_eq : x = y := sub_eq_zero.mp (norm_eq_zero.mp hxy)
    subst hxy_eq
    simp only [sub_self, norm_zero]
    positivity
  · have hxy_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hsplit : ‖x - y‖ ^ (α₂ : ℝ) =
        ‖x - y‖ ^ ((α₂ : ℝ) - (α₁ : ℝ)) * ‖x - y‖ ^ (α₁ : ℝ) := by
      rw [← Real.rpow_add hxy_pos, sub_add_cancel]
    calc ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (α₂ : ℝ) := hhf
      _ = (K : ℝ) *
            (‖x - y‖ ^ ((α₂ : ℝ) - (α₁ : ℝ)) * ‖x - y‖ ^ (α₁ : ℝ)) := by
          rw [hsplit]
      _ ≤ (K : ℝ) *
            ((2 * R) ^ ((α₂ : ℝ) - (α₁ : ℝ)) * ‖x - y‖ ^ (α₁ : ℝ)) := by
          gcongr
      _ = (K : ℝ) * (2 * R) ^ ((α₂ : ℝ) - (α₁ : ℝ)) *
            ‖x - y‖ ^ (α₁ : ℝ) := by ring

/-- Explicit Hölder constant for `f₀ - c * u` on a set `s`. -/
theorem holderOnWith_sub_mul {X : Type*} [NormedAddCommGroup X]
    {Kf Kc Ku α : ℝ≥0} {Mc Mu : ℝ} {f₀ c u : X → ℝ} {s : Set X}
    (hMc : 0 ≤ Mc) (hMu : 0 ≤ Mu)
    (hf₀ : HolderOnWith Kf α f₀ s)
    (hc_bd : ∀ y ∈ s, |c y| ≤ Mc) (hc : HolderOnWith Kc α c s)
    (hu_bd : ∀ y ∈ s, |u y| ≤ Mu) (hu : HolderOnWith Ku α u s) :
    HolderOnWith ((Kf : ℝ) + (Kc : ℝ) * Mu + Mc * (Ku : ℝ)).toNNReal α
      (fun y ↦ f₀ y - c y * u y) s := by
  have hC : 0 ≤ (Kf : ℝ) + (Kc : ℝ) * Mu + Mc * (Ku : ℝ) := by positivity
  refine holderOnWith_of_norm_sub_le hC fun x hx y hy ↦ ?_
  have h1 : |f₀ x - f₀ y| ≤ (Kf : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hf₀.dist_le hx hy
  have h2 : |c x - c y| ≤ (Kc : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hc.dist_le hx hy
  have h3 : |u x - u y| ≤ (Ku : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hu.dist_le hx hy
  have hsplit : (f₀ x - c x * u x) - (f₀ y - c y * u y) =
      (f₀ x - f₀ y) - (c x - c y) * u x - c y * (u x - u y) := by ring
  rw [Real.norm_eq_abs, hsplit]
  calc |(f₀ x - f₀ y) - (c x - c y) * u x - c y * (u x - u y)|
      ≤ |(f₀ x - f₀ y) - (c x - c y) * u x| + |c y * (u x - u y)| := abs_sub _ _
    _ ≤ |f₀ x - f₀ y| + |(c x - c y) * u x| + |c y * (u x - u y)| :=
        add_le_add (abs_sub _ _) le_rfl
    _ = |f₀ x - f₀ y| + |c x - c y| * |u x| + |c y| * |u x - u y| := by
        rw [abs_mul, abs_mul]
    _ ≤ (Kf : ℝ) * ‖x - y‖ ^ (α : ℝ) + ((Kc : ℝ) * ‖x - y‖ ^ (α : ℝ)) * Mu +
          Mc * ((Ku : ℝ) * ‖x - y‖ ^ (α : ℝ)) := by
        refine add_le_add (add_le_add h1 ?_) ?_
        · exact mul_le_mul h2 (hu_bd x hx) (abs_nonneg _) (by positivity)
        · exact mul_le_mul (hc_bd y hy) h3 (abs_nonneg _) hMc
    _ = ((Kf : ℝ) + (Kc : ℝ) * Mu + Mc * (Ku : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by ring

/-- Pointwise bound on an open ball from a.e. bound and continuity. -/
theorem abs_le_of_ae_le_of_continuousOn_ball {m : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r M : ℝ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : ContinuousOn f (ball x₀ r))
    (hae : ∀ᵐ y ∂volume.restrict (ball x₀ r), |f y| ≤ M) :
    ∀ y ∈ ball x₀ r, |f y| ≤ M := by
  have heq : (fun y ↦ max |f y| M) =ᵐ[volume.restrict (ball x₀ r)] fun _ ↦ M := by
    filter_upwards [hae] with y hy
    exact max_eq_right hy
  have hcont : ContinuousOn (fun y ↦ max |f y| M) (ball x₀ r) :=
    ContinuousOn.sup hf.abs continuousOn_const
  have hon := Measure.eqOn_open_of_ae_eq heq isOpen_ball hcont continuousOn_const
  intro y hy
  have hmax : max |f y| M = M := hon hy
  exact le_of_max_le_left hmax.le

/-- Pointwise bound on a closed ball of positive radius from a.e. bound and continuity. -/
theorem abs_le_of_ae_le_of_continuousOn_closedBall {m : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r M : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : ContinuousOn f (closedBall x₀ r))
    (hae : ∀ᵐ y ∂volume.restrict (closedBall x₀ r), |f y| ≤ M) :
    ∀ y ∈ closedBall x₀ r, |f y| ≤ M := by
  have heq : (fun y ↦ max |f y| M) =ᵐ[volume.restrict (closedBall x₀ r)] fun _ ↦ M := by
    filter_upwards [hae] with y hy
    exact max_eq_right hy
  have hcont : ContinuousOn (fun y ↦ max |f y| M) (closedBall x₀ r) :=
    ContinuousOn.sup hf.abs continuousOn_const
  have hsub : closedBall x₀ r ⊆ closure (interior (closedBall x₀ r)) := by
    calc closedBall x₀ r = closure (ball x₀ r) := (closure_ball x₀ hr.ne').symm
      _ ⊆ closure (interior (closedBall x₀ r)) :=
          closure_mono (interior_maximal ball_subset_closedBall isOpen_ball)
  have hon := Measure.eqOn_of_ae_eq heq hcont continuousOn_const hsub
  intro y hy
  have hmax : max |f y| M = M := hon hy
  exact le_of_max_le_left hmax.le

end MetricHolderHelpers

/-! ### Weak PDE Extension and $L^2$-to-$L^\infty$ Hölder Estimate -/

section WeakPDEHelpers

/-- Extending a divergence-form weak PDE from test functions to all of $W^{1,2}_0(\Omega)$ when
the principal coefficient is uniformly elliptic and measurable, and the forcing is in
$L^2(\Omega)$. -/
theorem weakPDE_w1p0_of_testFunction {m : ℕ} {lam_a Lam_a : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {u : W1p volume Omega 2}
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) a lam_a Lam_a)
    (ha_aesm : AEStronglyMeasurable a (volume.restrict (Omega : Set _)))
    (hf2 : MemLp f 2 (volume.restrict (Omega : Set _)))
    (hweak : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in (Omega : Set _), f x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) :
    ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 u (v : W1p volume Omega 2) =
      ∫ x in (Omega : Set _), f x * W1p.value (v : W1p volume Omega 2) x := by
  have hLam_nn : 0 ≤ Lam_a := le_trans ha_ell.pos.le ha_ell.le
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)) ⊤ (volume.restrict (Omega : Set _)) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) hLam_nn ha_aesm
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x hx η ξ ↦ ((uniformlyEllipticOn_iff.mp ha_ell).2.2 hx).2 η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let fLp : Lp ℝ 2 (volume.restrict (Omega : Set _)) := hf2.toLp f
  let lhs : W1p volume Omega 2 →L[ℝ] ℝ := energyFormH1L hcoeff u
  let rhs : W1p volume Omega 2 →L[ℝ] ℝ := (innerSL ℝ fLp).comp W1p.valueL
  have hrhs_eq : ∀ w : W1p volume Omega 2,
      rhs w = ∫ x in (Omega : Set _), f x * W1p.value w x := fun w ↦ by
    dsimp only [rhs]
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    dsimp only [fLp]
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hclosed : IsClosed {w : W1p volume Omega 2 | lhs w = rhs w} :=
    isClosed_eq lhs.continuous rhs.continuous
  have hsub := w1p0Submodule_subset_of_isClosed hclosed fun φ ↦ by
    change lhs (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      rhs (W1p.ofTestFunctionₗ volume Omega 2 φ)
    rw [energyFormH1L_apply, hrhs_eq, hweak φ]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
    rw [hx]
  intro v
  have hv := hsub v.2
  change lhs (v : W1p volume Omega 2) = rhs (v : W1p volume Omega 2) at hv
  rw [energyFormH1L_apply, hrhs_eq] at hv
  exact hv

/-- Restricting a weak solution `u` to an open subset `U ≤ Omega` preserves the energy pairing
against test functions supported in `U`. -/
theorem energyFormH1_restrictL_ofTestFunction {m : ℕ}
    {U Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (hU : U ≤ Omega)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {u : W1p volume Omega 2} (φ : 𝓓(U, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hU u) (W1p.ofTestFunctionₗ volume U 2 φ) =
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩) := by
  let φ' : 𝓓(Omega, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  rw [energyFormH1_def, energyFormH1_def]
  have hgrad_U : W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ) =ᵐ[volume.restrict
      (U : Set _)] fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hgrad_Ω : W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ') =ᵐ[volume.restrict
      (Omega : Set _)] fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ'
  have hlhs : ∫ x in (U : Set _), energyIntegrand (a x) 0 0
      (jetField (W1p.restrictL hU u) x)
      (jetField (W1p.ofTestFunctionₗ volume U 2 φ) x) =
      ∫ x in (U : Set _), matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (W1p.gradient u x) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hU u, hgrad_U] with x hgu hgφ
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      inner_zero_left, zero_mul, add_zero, hgu, hgφ]
  have hrhs : ∫ x in (Omega : Set _), energyIntegrand (a x) 0 0
      (jetField u x) (jetField (W1p.ofTestFunctionₗ volume Omega 2 φ') x) =
      ∫ x in (Omega : Set _), matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (W1p.gradient u x) := by
    refine integral_congr_ae ?_
    filter_upwards [hgrad_Ω] with x hgφ
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
      inner_zero_left, zero_mul, add_zero, hgφ]
  simp only [Pi.zero_apply]
  rw [hlhs, hrhs]
  symm
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Omega.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hU) (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have hx_not : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
    fun hmem ↦ hx.2 (φ.tsupport_subset hmem)
  have hzero_nhds : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx_not
  have hfd0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := by
    rw [hzero_nhds.fderiv_eq]; simp
  have hgr0 : ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := by
    simp only [gradient, hfd0, map_zero]
  rw [hgr0, map_zero, _root_.zero_apply]

/-- Pointwise bound on a Hölder vector field on a closed ball from its $L^2$ norm on the open
ball. -/
theorem norm_le_of_holderOnWith_and_l2 {m : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hr : 0 < r)
    {K α : ℝ≥0} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {w : Lp (EuclideanSpace ℝ (Fin (m + 1))) 2 (volume.restrict (ball x₀ r))}
    (hg_hold : HolderOnWith K α g (closedBall x₀ r))
    (hg_ae : g =ᵐ[volume.restrict (ball x₀ r)] w) :
    ∀ y ∈ closedBall x₀ r,
      ‖g y‖ ≤ (√(volume.real (ball x₀ r)))⁻¹ * ‖w‖ +
        (K : ℝ) * (2 * r) ^ (α : ℝ) := by
  let V : ℝ := volume.real (ball x₀ r)
  have hfin : volume (ball x₀ r) < ⊤ := measure_ball_lt_top
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr).ne' hfin.ne
  have hfin_meas : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have h1_memLp : MemLp (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : ℝ)) 2
      (volume.restrict (ball x₀ r)) := by
    let _ := hfin_meas
    exact memLp_const (1 : ℝ)
  have hw_norm_memLp : MemLp (fun z ↦ ‖w z‖) 2 (volume.restrict (ball x₀ r)) :=
    (Lp.memLp w).norm
  let c1 : Lp ℝ 2 (volume.restrict (ball x₀ r)) := h1_memLp.toLp (fun _ ↦ (1 : ℝ))
  let wn : Lp ℝ 2 (volume.restrict (ball x₀ r)) := hw_norm_memLp.toLp (fun z ↦ ‖w z‖)
  have hc1_norm : ‖c1‖ = √V := by
    have hsq : ‖c1‖ ^ 2 = V := by
      have hin := real_inner_self_eq_norm_sq c1
      rw [L2.inner_def] at hin
      have hint : ∫ z in ball x₀ r, ⟪c1 z, c1 z⟫_ℝ = V := by
        calc ∫ z in ball x₀ r, ⟪c1 z, c1 z⟫_ℝ
            = ∫ _ in ball x₀ r, (1 : ℝ) := by
                refine integral_congr_ae ?_
                filter_upwards [h1_memLp.coeFn_toLp] with z hz
                have hz' : c1 z = 1 := hz
                rw [hz']
                simp
          _ = V := by simp [V]
      linarith
    have hnn : 0 ≤ ‖c1‖ := norm_nonneg c1
    rw [← Real.sqrt_sq hnn, hsq]
  have hwn_norm : ‖wn‖ = ‖w‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable wn) (Lp.aestronglyMeasurable w) ?_
    filter_upwards [hw_norm_memLp.coeFn_toLp] with z hz
    have hz' : wn z = ‖w z‖ := hz
    rw [hz']
    simp
  have hint_norm_le : ∫ z in ball x₀ r, ‖g z‖ ≤ √V * ‖w‖ := by
    have heq : ∫ z in ball x₀ r, ‖g z‖ = ⟪c1, wn⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae, h1_memLp.coeFn_toLp, hw_norm_memLp.coeFn_toLp] with z hgz h1z hwnz
      have h1z' : c1 z = 1 := h1z
      have hwnz' : wn z = ‖w z‖ := hwnz
      rw [hgz, h1z', hwnz']
      simp
    rw [heq]
    calc ⟪c1, wn⟫_ℝ ≤ |⟪c1, wn⟫_ℝ| := le_abs_self _
      _ ≤ ‖c1‖ * ‖wn‖ := abs_real_inner_le_norm c1 wn
      _ = √V * ‖w‖ := by rw [hc1_norm, hwn_norm]
  have hg_cont : ContinuousOn (fun z ↦ ‖g z‖) (closedBall x₀ r) :=
    (hg_hold.continuousOn hα).norm
  have hg_int : IntegrableOn (fun z ↦ ‖g z‖) (ball x₀ r) volume :=
    (hg_cont.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  intro y hy
  have hpt : ∀ z ∈ ball x₀ r,
      ‖g y‖ ≤ ‖g z‖ + (K : ℝ) * (2 * r) ^ (α : ℝ) := fun z hz ↦ by
    have hdist : ‖y - z‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      have hy' := mem_closedBall.mp hy
      have hz' := (mem_ball.mp hz).le
      calc dist y z ≤ dist y x₀ + dist x₀ z := dist_triangle y x₀ z
        _ = dist y x₀ + dist z x₀ := by rw [dist_comm x₀ z]
        _ ≤ r + r := add_le_add hy' hz'
        _ = 2 * r := by ring
    have hdiff : ‖g y - g z‖ ≤ (K : ℝ) * (2 * r) ^ (α : ℝ) := by
      calc ‖g y - g z‖ ≤ (K : ℝ) * ‖y - z‖ ^ (α : ℝ) := by
            simpa only [dist_eq_norm] using hg_hold.dist_le hy (ball_subset_closedBall hz)
        _ ≤ (K : ℝ) * (2 * r) ^ (α : ℝ) := by gcongr
    calc ‖g y‖ = ‖(g y - g z) + g z‖ := by abel_nf
      _ ≤ ‖g y - g z‖ + ‖g z‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * (2 * r) ^ (α : ℝ) + ‖g z‖ := add_le_add hdiff le_rfl
      _ = ‖g z‖ + (K : ℝ) * (2 * r) ^ (α : ℝ) := add_comm _ _
  have hint_const : IntegrableOn (fun _ ↦ ‖g y‖) (ball x₀ r) volume :=
    integrableOn_const (hs := hfin.ne)
  have hint_rhs : IntegrableOn (fun z ↦ ‖g z‖ + (K : ℝ) * (2 * r) ^ (α : ℝ))
      (ball x₀ r) volume :=
    hg_int.add (integrableOn_const (hs := hfin.ne))
  have hint_le : ∫ _ in ball x₀ r, ‖g y‖ ≤
      ∫ z in ball x₀ r, (‖g z‖ + (K : ℝ) * (2 * r) ^ (α : ℝ)) :=
    setIntegral_mono_on hint_const hint_rhs measurableSet_ball hpt
  rw [setIntegral_const, smul_eq_mul,
    integral_add hg_int (integrableOn_const (hs := hfin.ne)),
    setIntegral_const, smul_eq_mul] at hint_le
  have hV_le : V * ‖g y‖ ≤ √V * ‖w‖ + V * ((K : ℝ) * (2 * r) ^ (α : ℝ)) := by
    calc V * ‖g y‖ ≤ (∫ z in ball x₀ r, ‖g z‖) +
            V * ((K : ℝ) * (2 * r) ^ (α : ℝ)) := hint_le
      _ ≤ √V * ‖w‖ + V * ((K : ℝ) * (2 * r) ^ (α : ℝ)) :=
          add_le_add hint_norm_le le_rfl
  have hsqV : √V * √V = V := Real.mul_self_sqrt hV_pos.le
  have hsqrt_pos : 0 < √V := Real.sqrt_pos.mpr hV_pos
  have hdiv : ‖g y‖ ≤ (√V * ‖w‖ + V * ((K : ℝ) * (2 * r) ^ (α : ℝ))) / V :=
    (le_div_iff₀' hV_pos).mpr hV_le
  have hquot : √V * ‖w‖ / V = (√V)⁻¹ * ‖w‖ := by
    calc √V * ‖w‖ / V = √V * ‖w‖ / (√V * √V) := by rw [hsqV]
      _ = (√V)⁻¹ * ‖w‖ := by field_simp [hsqrt_pos.ne']
  calc ‖g y‖ ≤ (√V * ‖w‖ + V * ((K : ℝ) * (2 * r) ^ (α : ℝ))) / V := hdiv
    _ = (√V)⁻¹ * ‖w‖ + (K : ℝ) * (2 * r) ^ (α : ℝ) := by
        rw [add_div, mul_div_cancel_left₀ _ hV_pos.ne', hquot]

end WeakPDEHelpers

/-! ### Vertical Antiderivative on a Ball -/

section VerticalAntiderivative

/-- Squared norm decomposition via `scrSplitEq m`. -/
private lemma norm_splitEquiv_sub_sq {m : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) (y' : EuclideanSpace ℝ (Fin m)) :
    ‖scrSplitEq m (WithLp.toLp 2 (t, y')) - x₀‖ ^ 2 =
      (t - verticalCoord x₀) ^ 2 + ‖y' - tangentialCLM m x₀‖ ^ 2 := by
  have hx₀ : x₀ = scrSplitEq m (WithLp.toLp 2 (verticalCoord x₀, tangentialCLM m x₀)) := by
    rw [← scrSplitEq_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  conv_lhs => rw [hx₀]
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hsub : WithLp.toLp 2 (t, y') - WithLp.toLp 2 (verticalCoord x₀, tangentialCLM m x₀) =
      WithLp.toLp 2 (t - verticalCoord x₀, y' - tangentialCLM m x₀) := rfl
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Any point along the vertical segment from `(y', verticalCoord x₀)` to `y ∈ B(x₀, R)` stays
inside `B(x₀, R)`. -/
private lemma splitEquiv_mem_ball_of_abs_le {m : ℕ}
    {x₀ y : EuclideanSpace ℝ (Fin (m + 1))} {R s : ℝ}
    (hy : y ∈ ball x₀ R)
    (hs : |s - verticalCoord x₀| ≤ |verticalCoord y - verticalCoord x₀|) :
    scrSplitEq m (WithLp.toLp 2 (s, tangentialCLM m y)) ∈ ball x₀ R := by
  have hR_pos : 0 < R := lt_of_le_of_lt dist_nonneg (mem_ball.mp hy)
  have hy_eq : scrSplitEq m (WithLp.toLp 2 (verticalCoord y, tangentialCLM m y)) = y := by
    rw [← scrSplitEq_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have hy_norm : ‖y - x₀‖ < R := by simpa only [mem_ball, dist_eq_norm] using hy
  rw [mem_ball, dist_eq_norm]
  have hsq : ‖scrSplitEq m (WithLp.toLp 2 (s, tangentialCLM m y)) - x₀‖ ^ 2 < R ^ 2 := by
    rw [norm_splitEquiv_sub_sq]
    have hy_sq : (verticalCoord y - verticalCoord x₀) ^ 2 +
        ‖tangentialCLM m y - tangentialCLM m x₀‖ ^ 2 = ‖y - x₀‖ ^ 2 := by
      rw [← norm_splitEquiv_sub_sq, hy_eq]
    have hs_sq : (s - verticalCoord x₀) ^ 2 ≤ (verticalCoord y - verticalCoord x₀) ^ 2 := by
      rw [← sq_abs (s - verticalCoord x₀), ← sq_abs (verticalCoord y - verticalCoord x₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    calc (s - verticalCoord x₀) ^ 2 + ‖tangentialCLM m y - tangentialCLM m x₀‖ ^ 2
        ≤ (verticalCoord y - verticalCoord x₀) ^ 2 +
            ‖tangentialCLM m y - tangentialCLM m x₀‖ ^ 2 := add_le_add hs_sq le_rfl
      _ = ‖y - x₀‖ ^ 2 := hy_sq
      _ < R ^ 2 := pow_lt_pow_left₀ hy_norm (norm_nonneg _) (by norm_num)
  nlinarith [norm_nonneg (scrSplitEq m (WithLp.toLp 2 (s, tangentialCLM m y)) - x₀)]

/-- The vertical antiderivative vector field
$G(y) = -\left(\int_{t_0}^{y_m} f(y' + s e_m)\,ds\right) e_m$ on a ball centered at $x_0$. -/
def verticalAntiderivative (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin (m + 1)))
    (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (-(∫ s in verticalCoord x₀..verticalCoord y,
      f (scrSplitEq m (WithLp.toLp 2 (s, tangentialCLM m y))))) • eLast m

/-- Quantitative `α`-Hölder bound for `verticalAntiderivative` on `ball x₀ R`. -/
theorem holderOnWith_verticalAntiderivative {m : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R M_f : ℝ} {K_f α : ℝ≥0}
    (hR : 0 < R) (hα0 : 0 < α) (hα1 : α ≤ 1) (hMf : 0 ≤ M_f)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf_bd : ∀ y ∈ ball x₀ R, |f y| ≤ M_f)
    (hf_hold : HolderOnWith K_f α f (ball x₀ R)) :
    HolderOnWith (R * (K_f : ℝ) + (2 * R) ^ (1 - (α : ℝ)) * M_f).toNNReal α
      (verticalAntiderivative m x₀ f) (ball x₀ R) := by
  have hC : 0 ≤ R * (K_f : ℝ) + (2 * R) ^ (1 - (α : ℝ)) * M_f := by positivity
  have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hα1)
  have hf_cont : ContinuousOn f (ball x₀ R) := hf_hold.continuousOn hα0
  have hcont_line : ∀ y' : EuclideanSpace ℝ (Fin m),
      Continuous (fun s : ℝ ↦ scrSplitEq m (WithLp.toLp 2 (s, y'))) := fun y' ↦ by
    have heq : (fun s : ℝ ↦ scrSplitEq m (WithLp.toLp 2 (s, y'))) =
        fun s : ℝ ↦ tangentialEmbedCLM m y' + s • eLast m :=
      funext fun s ↦ scrSplitEq_apply _
    rw [heq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hordered : ∀ y₁ ∈ ball x₀ R, ∀ y₂ ∈ ball x₀ R,
      |verticalCoord y₁ - verticalCoord x₀| ≤ |verticalCoord y₂ - verticalCoord x₀| →
      ‖verticalAntiderivative m x₀ f y₁ - verticalAntiderivative m x₀ f y₂‖ ≤
        (R * (K_f : ℝ) + (2 * R) ^ (1 - (α : ℝ)) * M_f) * ‖y₁ - y₂‖ ^ (α : ℝ) := by
    intro y₁ hy₁ y₂ hy₂ hle
    let t₀ := verticalCoord x₀
    let t₁ := verticalCoord y₁
    let t₂ := verticalCoord y₂
    let y₁' := tangentialCLM m y₁
    let y₂' := tangentialCLM m y₂
    let g₁ : ℝ → ℝ := fun s ↦ f (scrSplitEq m (WithLp.toLp 2 (s, y₁')))
    let g₂ : ℝ → ℝ := fun s ↦ f (scrSplitEq m (WithLp.toLp 2 (s, y₂')))
    have hmem_seg1 : ∀ s ∈ uIcc t₀ t₁,
        scrSplitEq m (WithLp.toLp 2 (s, y₁')) ∈ ball x₀ R := fun s hs ↦ by
      refine splitEquiv_mem_ball_of_abs_le hy₁ ?_
      rcases le_total t₀ t₁ with h | h
      · rw [uIcc_of_le h] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hs.2]
      · rw [uIcc_of_ge h] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hs.1]
    have hmem_seg2_01 : ∀ s ∈ uIcc t₀ t₁,
        scrSplitEq m (WithLp.toLp 2 (s, y₂')) ∈ ball x₀ R := fun s hs ↦ by
      refine splitEquiv_mem_ball_of_abs_le hy₂ ?_
      have h1 : |s - t₀| ≤ |t₁ - t₀| := by
        rcases le_total t₀ t₁ with h | h
        · rw [uIcc_of_le h] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith [hs.2]
        · rw [uIcc_of_ge h] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith [hs.1]
      exact h1.trans hle
    have hmem_seg2_12 : ∀ s ∈ uIcc t₁ t₂,
        scrSplitEq m (WithLp.toLp 2 (s, y₂')) ∈ ball x₀ R := fun s hs ↦ by
      refine splitEquiv_mem_ball_of_abs_le hy₂ ?_
      have hmax : |s - t₀| ≤ max |t₁ - t₀| |t₂ - t₀| := by
        rcases le_total t₁ t₂ with h | h
        · rw [uIcc_of_le h] at hs
          rw [abs_le]
          constructor
          · have := neg_abs_le (t₁ - t₀)
            linarith [hs.1, le_max_left |t₁ - t₀| |t₂ - t₀|]
          · have := le_abs_self (t₂ - t₀)
            linarith [hs.2, le_max_right |t₁ - t₀| |t₂ - t₀|]
        · rw [uIcc_of_ge h] at hs
          rw [abs_le]
          constructor
          · have := neg_abs_le (t₂ - t₀)
            linarith [hs.1, le_max_right |t₁ - t₀| |t₂ - t₀|]
          · have := le_abs_self (t₁ - t₀)
            linarith [hs.2, le_max_left |t₁ - t₀| |t₂ - t₀|]
      exact hmax.trans (max_le hle le_rfl)
    have hint1 : IntervalIntegrable g₁ volume t₀ t₁ :=
      (hf_cont.comp (hcont_line y₁').continuousOn hmem_seg1).intervalIntegrable
    have hint2_01 : IntervalIntegrable g₂ volume t₀ t₁ :=
      (hf_cont.comp (hcont_line y₂').continuousOn hmem_seg2_01).intervalIntegrable
    have hint2_12 : IntervalIntegrable g₂ volume t₁ t₂ :=
      (hf_cont.comp (hcont_line y₂').continuousOn hmem_seg2_12).intervalIntegrable
    have hsplit_int : ∫ s in t₀..t₂, g₂ s =
        (∫ s in t₀..t₁, g₂ s) + ∫ s in t₁..t₂, g₂ s :=
      (intervalIntegral.integral_add_adjacent_intervals hint2_01 hint2_12).symm
    have hnorm_eq :
        ‖verticalAntiderivative m x₀ f y₁ - verticalAntiderivative m x₀ f y₂‖ =
        |(∫ s in t₀..t₂, g₂ s) - ∫ s in t₀..t₁, g₁ s| := by
      simp only [verticalAntiderivative, ← sub_smul, norm_smul, norm_eLast, mul_one,
        Real.norm_eq_abs]
      congr 1
      ring
    rw [hnorm_eq, hsplit_int]
    have halg : (∫ s in t₀..t₁, g₂ s) + (∫ s in t₁..t₂, g₂ s) -
        (∫ s in t₀..t₁, g₁ s) =
        (∫ s in t₀..t₁, (g₂ s - g₁ s)) + ∫ s in t₁..t₂, g₂ s := by
      rw [intervalIntegral.integral_sub hint2_01 hint1]
      ring
    rw [halg]
    have htan_le : ‖y₁' - y₂'‖ ≤ ‖y₁ - y₂‖ := by
      rw [← map_sub]
      calc ‖tangentialCLM m (y₁ - y₂)‖ ≤ ‖tangentialCLM m‖ * ‖y₁ - y₂‖ :=
            (tangentialCLM m).le_opNorm _
        _ ≤ 1 * ‖y₁ - y₂‖ :=
            mul_le_mul_of_nonneg_right (norm_tangentialCLM_le m) (norm_nonneg _)
        _ = ‖y₁ - y₂‖ := one_mul _
    have hpart1 : |∫ s in t₀..t₁, (g₂ s - g₁ s)| ≤
        R * (K_f : ℝ) * ‖y₁ - y₂‖ ^ (α : ℝ) := by
      have hbd1 : ∀ s ∈ uIoc t₀ t₁,
          ‖g₂ s - g₁ s‖ ≤ (K_f : ℝ) * ‖y₁ - y₂‖ ^ (α : ℝ) := fun s hs ↦ by
        have hs' := uIoc_subset_uIcc hs
        have hdist : dist (scrSplitEq m (WithLp.toLp 2 (s, y₂')))
            (scrSplitEq m (WithLp.toLp 2 (s, y₁'))) = ‖y₁' - y₂'‖ := by
          rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
          have hsub : WithLp.toLp 2 (s, y₂') - WithLp.toLp 2 (s, y₁') =
              WithLp.toLp 2 ((0 : ℝ), y₂' - y₁') := by
            apply WithLp.ofLp_injective 2
            simp
          rw [hsub]
          have hsq :
              ‖WithLp.toLp 2 ((0 : ℝ), y₂' - y₁')‖ ^ 2 = ‖y₁' - y₂'‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp [norm_sub_rev]
          nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℝ), y₂' - y₁')),
            norm_nonneg (y₁' - y₂')]
        calc ‖g₂ s - g₁ s‖ = dist (g₂ s) (g₁ s) := (dist_eq_norm _ _).symm
          _ ≤ (K_f : ℝ) * dist (scrSplitEq m (WithLp.toLp 2 (s, y₂')))
                (scrSplitEq m (WithLp.toLp 2 (s, y₁'))) ^ (α : ℝ) :=
              hf_hold.dist_le (hmem_seg2_01 s hs') (hmem_seg1 s hs')
          _ = (K_f : ℝ) * ‖y₁' - y₂'‖ ^ (α : ℝ) := by rw [hdist]
          _ ≤ (K_f : ℝ) * ‖y₁ - y₂‖ ^ (α : ℝ) := by gcongr
      have hlen1 : |t₁ - t₀| ≤ R := by
        have h1 : |t₁ - t₀| ≤ ‖y₁ - x₀‖ := by
          have := norm_splitEquiv_sub_sq x₀ t₁ y₁'
          have hy1_eq : scrSplitEq m (WithLp.toLp 2 (t₁, y₁')) = y₁ := by
            rw [← scrSplitEq_symm_apply, LinearIsometryEquiv.apply_symm_apply]
          rw [hy1_eq] at this
          nlinarith [sq_abs (t₁ - t₀), norm_nonneg (y₁' - tangentialCLM m x₀),
            norm_nonneg (y₁ - x₀), abs_nonneg (t₁ - t₀)]
        have hy1_lt : ‖y₁ - x₀‖ < R := by simpa only [mem_ball, dist_eq_norm] using hy₁
        exact h1.trans hy1_lt.le
      calc |∫ s in t₀..t₁, (g₂ s - g₁ s)|
          = ‖∫ s in t₀..t₁, (g₂ s - g₁ s)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ((K_f : ℝ) * ‖y₁ - y₂‖ ^ (α : ℝ)) * |t₁ - t₀| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd1
        _ ≤ ((K_f : ℝ) * ‖y₁ - y₂‖ ^ (α : ℝ)) * R :=
            mul_le_mul_of_nonneg_left hlen1 (by positivity)
        _ = R * (K_f : ℝ) * ‖y₁ - y₂‖ ^ (α : ℝ) := by ring
    have hpart2 : |∫ s in t₁..t₂, g₂ s| ≤
        (2 * R) ^ (1 - (α : ℝ)) * M_f * ‖y₁ - y₂‖ ^ (α : ℝ) := by
      have hbd2 : ∀ s ∈ uIoc t₁ t₂, ‖g₂ s‖ ≤ M_f := fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hf_bd _ (hmem_seg2_12 s (uIoc_subset_uIcc hs))
      have hlen2 : |t₂ - t₁| ≤ ‖y₁ - y₂‖ := by
        have hsq := norm_splitEquiv_sub_sq y₁ t₂ y₂'
        have hy2_eq : scrSplitEq m (WithLp.toLp 2 (t₂, y₂')) = y₂ := by
          rw [← scrSplitEq_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        rw [hy2_eq, norm_sub_rev] at hsq
        nlinarith [sq_abs (t₂ - t₁), norm_nonneg (y₂' - tangentialCLM m y₁),
          norm_nonneg (y₁ - y₂), abs_nonneg (t₂ - t₁)]
      have hdist_le : ‖y₁ - y₂‖ ≤ 2 * R := by
        rw [← dist_eq_norm]
        calc dist y₁ y₂ ≤ dist y₁ x₀ + dist x₀ y₂ := dist_triangle y₁ x₀ y₂
          _ = dist y₁ x₀ + dist y₂ x₀ := by rw [dist_comm x₀ y₂]
          _ ≤ R + R := add_le_add (mem_ball.mp hy₁).le (mem_ball.mp hy₂).le
          _ = 2 * R := by ring
      have hpow : ‖y₁ - y₂‖ ≤
          (2 * R) ^ (1 - (α : ℝ)) * ‖y₁ - y₂‖ ^ (α : ℝ) := by
        by_cases h0 : ‖y₁ - y₂‖ = 0
        · rw [h0]; positivity
        · have hpos : 0 < ‖y₁ - y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          have hsp : ‖y₁ - y₂‖ =
              ‖y₁ - y₂‖ ^ (1 - (α : ℝ)) * ‖y₁ - y₂‖ ^ (α : ℝ) := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          conv_lhs => rw [hsp]
          gcongr
      calc |∫ s in t₁..t₂, g₂ s|
          = ‖∫ s in t₁..t₂, g₂ s‖ := (Real.norm_eq_abs _).symm
        _ ≤ M_f * |t₂ - t₁| := intervalIntegral.norm_integral_le_of_norm_le_const hbd2
        _ ≤ M_f * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_left hlen2 hMf
        _ ≤ M_f * ((2 * R) ^ (1 - (α : ℝ)) * ‖y₁ - y₂‖ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow hMf
        _ = (2 * R) ^ (1 - (α : ℝ)) * M_f * ‖y₁ - y₂‖ ^ (α : ℝ) := by ring
    calc |(∫ s in t₀..t₁, (g₂ s - g₁ s)) + ∫ s in t₁..t₂, g₂ s|
        ≤ |∫ s in t₀..t₁, (g₂ s - g₁ s)| +
            |∫ s in t₁..t₂, g₂ s| := abs_add_le _ _
      _ ≤ R * (K_f : ℝ) * ‖y₁ - y₂‖ ^ (α : ℝ) +
            (2 * R) ^ (1 - (α : ℝ)) * M_f * ‖y₁ - y₂‖ ^ (α : ℝ) :=
          add_le_add hpart1 hpart2
      _ = (R * (K_f : ℝ) + (2 * R) ^ (1 - (α : ℝ)) * M_f) *
            ‖y₁ - y₂‖ ^ (α : ℝ) := by ring
  refine holderOnWith_of_norm_sub_le hC fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rcases le_total |verticalCoord y₁ - verticalCoord x₀|
      |verticalCoord y₂ - verticalCoord x₀| with hle | hle
  · exact hordered y₁ hy₁ y₂ hy₂ hle
  · rw [norm_sub_rev, norm_sub_rev y₁ y₂]
    exact hordered y₂ hy₂ y₁ hy₁ hle

/-- Weak divergence identity for `verticalAntiderivative`:
$\int_{B(x_0, R)} \langle G(y), \nabla \varphi(y) \rangle\,dy = \int_{B(x_0, R)} f(y)\varphi(y)\,dy$
for every test function $\varphi \in C_c^\infty(B(x_0, R))$. -/
theorem setIntegral_inner_verticalAntiderivative_gradient {m : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf_cont : ContinuousOn f (ball x₀ R))
    (hG_cont : ContinuousOn (verticalAntiderivative m x₀ f) (ball x₀ R))
    (φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ)) :
    ∫ y in ball x₀ R,
      ⟪verticalAntiderivative m x₀ f y,
        ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
    ∫ y in ball x₀ R, f y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
  let φf : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
  have hK_cpt : IsCompact (tsupport φf) := φ.hasCompactSupport
  have hK_sub : tsupport φf ⊆ ball x₀ R := φ.tsupport_subset
  obtain ⟨ρ, hρ_pos, hρ_lt, hK_ball⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ tsupport φf ⊆ ball x₀ ρ := by
    rcases (tsupport φf).eq_empty_or_nonempty with hemp | hne
    · exact ⟨R / 2, by linarith, by linarith, by rw [hemp]; exact empty_subset _⟩
    · have hdist_cont : Continuous (fun b : EuclideanSpace ℝ (Fin (m + 1)) ↦ dist b x₀) :=
        continuous_id.dist continuous_const
      obtain ⟨xm, hxm, hmax⟩ := hK_cpt.exists_isMaxOn hne hdist_cont.continuousOn
      have hdm : dist xm x₀ < R := mem_ball.mp (hK_sub hxm)
      refine ⟨(dist xm x₀ + R) / 2, by linarith [dist_nonneg (x := xm) (y := x₀)],
        by linarith, fun y hy ↦ mem_ball.mpr ?_⟩
      have hle : dist y x₀ ≤ dist xm x₀ := hmax hy
      linarith
  have hφ_zero_out : ∀ y, y ∉ ball x₀ ρ → φf y = 0 ∧ ∇ φf y = 0 := fun y hy ↦ by
    have hnot : y ∉ tsupport φf := fun hmem ↦ hy (hK_ball hmem)
    have hev : φf =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have h0 : φf y = 0 := hev.self_of_nhds
    have hfd0 : fderiv ℝ φf y = 0 := by rw [hev.fderiv_eq]; simp
    have hgr0 : ∇ φf y = 0 := by simp only [gradient, hfd0, map_zero]
    exact ⟨h0, hgr0⟩
  let F₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun y ↦ ⟪verticalAntiderivative m x₀ f y, ∇ φf y⟫_ℝ
  let F₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ f y * φf y
  have hF₁_zero : ∀ y, y ∉ ball x₀ ρ → F₁ y = 0 := fun y hy ↦ by
    simp only [F₁, (hφ_zero_out y hy).2, inner_zero_right]
  have hF₂_zero : ∀ y, y ∉ ball x₀ ρ → F₂ y = 0 := fun y hy ↦ by
    simp only [F₂, (hφ_zero_out y hy).1, mul_zero]
  have hgrad_cont : Continuous (fun y ↦ ∇ φf y) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hF₁_cont : Continuous F₁ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ ball x₀ R
    · exact (hG_cont.inner hgrad_cont.continuousOn).continuousAt (isOpen_ball.mem_nhds hy)
    · have hy' : y ∈ (closedBall x₀ ρ)ᶜ := fun hmem ↦
        hy (mem_ball.mpr ((mem_closedBall.mp hmem).trans_lt hρ_lt))
      have hev : F₁ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hy'] with z hz
        exact hF₁_zero z fun hb ↦ hz (ball_subset_closedBall hb)
      exact continuousAt_const.congr hev.symm
  have hF₂_cont : Continuous F₂ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ ball x₀ R
    · exact (hf_cont.mul φ.contDiff.continuous.continuousOn).continuousAt
        (isOpen_ball.mem_nhds hy)
    · have hy' : y ∈ (closedBall x₀ ρ)ᶜ := fun hmem ↦
        hy (mem_ball.mpr ((mem_closedBall.mp hmem).trans_lt hρ_lt))
      have hev : F₂ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hy'] with z hz
        exact hF₂_zero z fun hb ↦ hz (ball_subset_closedBall hb)
      exact continuousAt_const.congr hev.symm
  have hF₁_cpt : HasCompactSupport F₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ)
      fun y hy ↦ ball_subset_closedBall (by_contra fun hnot ↦ hy (hF₁_zero y hnot))
  have hF₂_cpt : HasCompactSupport F₂ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ)
      fun y hy ↦ ball_subset_closedBall (by_contra fun hnot ↦ hy (hF₂_zero y hnot))
  have hF₁_int : Integrable F₁ volume := hF₁_cont.integrable_of_hasCompactSupport hF₁_cpt
  have hF₂_int : Integrable F₂ volume := hF₂_cont.integrable_of_hasCompactSupport hF₂_cpt
  have hset₁ : ∫ y in ball x₀ R, F₁ y = ∫ y, F₁ y := by
    symm
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (subset_univ _) (Filter.Eventually.of_forall fun y hy ↦ ?_)
    exact hF₁_zero y fun hmem ↦ hy.2 (ball_subset_ball hρ_lt.le hmem)
  have hset₂ : ∫ y in ball x₀ R, F₂ y = ∫ y, F₂ y := by
    symm
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (subset_univ _) (Filter.Eventually.of_forall fun y hy ↦ ?_)
    exact hF₂_zero y fun hmem ↦ hy.2 (ball_subset_ball hρ_lt.le hmem)
  change ∫ y in ball x₀ R, F₁ y = ∫ y in ball x₀ R, F₂ y
  rw [hset₁, hset₂]
  let Φ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p ↦ scrSplitEq m (WithLp.toLp 2 p)
  have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
    (scrSplitEq m).measurePreserving.comp
      (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin m)))
  have hΦ_emb : MeasurableEmbedding Φ :=
    ((scrSplitEq m).toHomeomorph.measurableEmbedding).comp
      (WithLp.homeomorphProd (p := 2) (α := ℝ)
        (β := EuclideanSpace ℝ (Fin m))).symm.measurableEmbedding
  rw [← hmp.integral_comp hΦ_emb F₁, ← hmp.integral_comp hΦ_emb F₂]
  have hF₁_prod : Integrable (F₁ ∘ Φ) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hF₁_int
  have hF₂_prod : Integrable (F₂ ∘ Φ) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hF₂_int
  change ∫ z, (F₁ ∘ Φ) z ∂volume.prod volume = ∫ z, (F₂ ∘ Φ) z ∂volume.prod volume
  rw [integral_prod_symm _ hF₁_prod, integral_prod_symm _ hF₂_prod]
  congr 1
  ext y'
  change ∫ t : ℝ, F₁ (Φ (t, y')) = ∫ t : ℝ, F₂ (Φ (t, y'))
  let t₀ := verticalCoord x₀
  let x₀' := tangentialCLM m x₀
  have hΦ_line : ∀ s, Φ (s, y') = tangentialEmbedCLM m y' + s • eLast m := fun s ↦
    scrSplitEq_apply _
  have hΦ_cont : Continuous (fun s : ℝ ↦ Φ (s, y')) := by
    rw [show (fun s : ℝ ↦ Φ (s, y')) = fun s ↦ tangentialEmbedCLM m y' + s • eLast m from
      funext hΦ_line]
    exact continuous_const.add (continuous_id.smul continuous_const)
  by_cases hy' : ‖y' - x₀'‖ < ρ
  · let ρ' : ℝ := (ρ + R) / 2
    have hρ_lt_ρ' : ρ < ρ' := by dsimp only [ρ']; linarith
    have hρ'_lt_R : ρ' < R := by dsimp only [ρ']; linarith
    let L : ℝ := √(ρ' ^ 2 - ‖y' - x₀'‖ ^ 2)
    have hL_sq_pos : 0 < ρ' ^ 2 - ‖y' - x₀'‖ ^ 2 := by
      have h1 : ‖y' - x₀'‖ < ρ' := hy'.trans hρ_lt_ρ'
      nlinarith [norm_nonneg (y' - x₀')]
    have hL_pos : 0 < L := Real.sqrt_pos.mpr hL_sq_pos
    let a : ℝ := t₀ - L
    let b : ℝ := t₀ + L
    have hab : a ≤ b := by dsimp only [a, b]; linarith
    have hline_out : ∀ t, t ∉ Ioo a b → Φ (t, y') ∉ ball x₀ ρ := fun t ht hmem ↦ by
      rw [mem_ball, dist_eq_norm] at hmem
      have hsq : ‖Φ (t, y') - x₀‖ ^ 2 < ρ ^ 2 :=
        pow_lt_pow_left₀ hmem (norm_nonneg _) (by norm_num)
      change ‖scrSplitEq m (WithLp.toLp 2 (t, y')) - x₀‖ ^ 2 < ρ ^ 2 at hsq
      rw [norm_splitEquiv_sub_sq] at hsq
      have ht_ge : L ^ 2 ≤ (t - t₀) ^ 2 := by
        have hcases : t ≤ a ∨ b ≤ t := by
          by_contra h
          push Not at h
          exact ht h
        rcases hcases with h | h <;> nlinarith [hL_pos]
      have hL2 : L ^ 2 = ρ' ^ 2 - ‖y' - x₀'‖ ^ 2 := Real.sq_sqrt hL_sq_pos.le
      nlinarith [hρ_lt_ρ', hρ_pos]
    have hred1 : ∫ t : ℝ, F₁ (Φ (t, y')) = ∫ t in a..b, F₁ (Φ (t, y')) := by
      rw [intervalIntegral.integral_of_le hab, ← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (subset_univ _) (Filter.Eventually.of_forall fun t ht ↦ ?_)
      exact hF₁_zero _ (hline_out t fun hioo ↦ ht.2 ⟨hioo.1, hioo.2.le⟩)
    have hred2 : ∫ t : ℝ, F₂ (Φ (t, y')) = ∫ t in a..b, F₂ (Φ (t, y')) := by
      rw [intervalIntegral.integral_of_le hab, ← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
        (subset_univ _) (Filter.Eventually.of_forall fun t ht ↦ ?_)
      exact hF₂_zero _ (hline_out t fun hioo ↦ ht.2 ⟨hioo.1, hioo.2.le⟩)
    rw [hred1, hred2]
    let g_slice : ℝ → ℝ := fun s ↦ f (Φ (s, y'))
    let u_slice : ℝ → ℝ := fun t ↦ -(∫ s in t₀..t, g_slice s)
    let v_slice : ℝ → ℝ := fun t ↦ φf (Φ (t, y'))
    let v'_slice : ℝ → ℝ := fun t ↦ ⟪eLast m, ∇ φf (Φ (t, y'))⟫_ℝ
    have hΦ_deriv : ∀ t, HasDerivAt (fun s ↦ Φ (s, y')) (eLast m) t := fun t ↦ by
      rw [show (fun s ↦ Φ (s, y')) = fun s ↦ tangentialEmbedCLM m y' + s • eLast m from
        funext hΦ_line]
      have h0 : HasDerivAt (fun s : ℝ ↦ s • eLast m) ((1 : ℝ) • eLast m) t :=
        (hasDerivAt_id' t).smul_const (eLast m)
      have h1 := h0.const_add (tangentialEmbedCLM m y')
      rwa [one_smul] at h1
    have hg_cont_open : ContinuousOn g_slice (Ioo (t₀ - √(R ^ 2 - ‖y' - x₀'‖ ^ 2))
        (t₀ + √(R ^ 2 - ‖y' - x₀'‖ ^ 2))) := by
      have hopen_in : ∀ s ∈ Ioo (t₀ - √(R ^ 2 - ‖y' - x₀'‖ ^ 2))
          (t₀ + √(R ^ 2 - ‖y' - x₀'‖ ^ 2)), Φ (s, y') ∈ ball x₀ R := fun s hs ↦ by
        rw [mem_ball, dist_eq_norm]
        have hrad_pos : 0 < R ^ 2 - ‖y' - x₀'‖ ^ 2 := by
          have h1 : ‖y' - x₀'‖ < R := hy'.trans hρ_lt
          nlinarith [norm_nonneg (y' - x₀')]
        have hsq : ‖Φ (s, y') - x₀‖ ^ 2 < R ^ 2 := by
          change ‖scrSplitEq m (WithLp.toLp 2 (s, y')) - x₀‖ ^ 2 < R ^ 2
          rw [norm_splitEquiv_sub_sq]
          have habs : |s - t₀| < √(R ^ 2 - ‖y' - x₀'‖ ^ 2) :=
            abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hs_lt : (s - t₀) ^ 2 < R ^ 2 - ‖y' - x₀'‖ ^ 2 := by
            rw [← sq_abs (s - t₀), ← Real.sq_sqrt hrad_pos.le]
            exact pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
          linarith
        nlinarith [norm_nonneg (Φ (s, y') - x₀)]
      exact hf_cont.comp hΦ_cont.continuousOn hopen_in
    have hIcc_sub_open : Icc a b ⊆ Ioo (t₀ - √(R ^ 2 - ‖y' - x₀'‖ ^ 2))
        (t₀ + √(R ^ 2 - ‖y' - x₀'‖ ^ 2)) := fun t ht ↦ by
      have hL_lt : L < √(R ^ 2 - ‖y' - x₀'‖ ^ 2) :=
        Real.sqrt_lt_sqrt hL_sq_pos.le (by nlinarith [hρ'_lt_R, hρ_pos])
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hu_deriv : ∀ t ∈ uIcc a b, HasDerivAt u_slice (-g_slice t) t := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      have ht_open := hIcc_sub_open ht
      have hnbd : Ioo (t₀ - √(R ^ 2 - ‖y' - x₀'‖ ^ 2))
          (t₀ + √(R ^ 2 - ‖y' - x₀'‖ ^ 2)) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht_open
      have ht_cont : ContinuousAt g_slice t := hg_cont_open.continuousAt hnbd
      have ht_int : IntervalIntegrable g_slice volume t₀ t := by
        have hseg : uIcc t₀ t ⊆ Icc a b := by
          have ht₀_mem : t₀ ∈ Icc a b := ⟨by linarith [hL_pos], by linarith [hL_pos]⟩
          exact uIcc_subset_Icc ht₀_mem ht
        exact (hg_cont_open.mono (hseg.trans hIcc_sub_open)).intervalIntegrable
      have hsm : StronglyMeasurableAtFilter g_slice (𝓝 t) volume :=
        hg_cont_open.stronglyMeasurableAtFilter isOpen_Ioo t ht_open
      exact (intervalIntegral.integral_hasDerivAt_right ht_int hsm ht_cont).neg
    have hv_deriv : ∀ t ∈ uIcc a b, HasDerivAt v_slice (v'_slice t) t := fun t _ ↦ by
      have hfd : HasFDerivAt φf (fderiv ℝ φf (Φ (t, y'))) (Φ (t, y')) :=
        (φ.contDiff.differentiable (by simp) _).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt t (hΦ_deriv t)
      have heq : fderiv ℝ φf (Φ (t, y')) (eLast m) = v'_slice t := by
        dsimp only [v'_slice]
        rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
      rwa [heq] at hcomp
    have hu'_int : IntervalIntegrable (fun t ↦ -g_slice t) volume a b := by
      have hsub_uIcc : uIcc a b ⊆ Ioo (t₀ - √(R ^ 2 - ‖y' - x₀'‖ ^ 2))
          (t₀ + √(R ^ 2 - ‖y' - x₀'‖ ^ 2)) := by
        rw [uIcc_of_le hab]; exact hIcc_sub_open
      exact (hg_cont_open.mono hsub_uIcc).neg.intervalIntegrable
    have hv'_int : IntervalIntegrable v'_slice volume a b := by
      have hcont : Continuous v'_slice := continuous_const.inner (hgrad_cont.comp hΦ_cont)
      exact hcont.intervalIntegrable a b
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hu_deriv hv_deriv hu'_int hv'_int
    have hva : v_slice a = 0 := (hφ_zero_out _ (hline_out a (by simp))).1
    have hvb : v_slice b = 0 := (hφ_zero_out _ (hline_out b (by simp))).1
    have hF₁_eq : ∀ t, F₁ (Φ (t, y')) = u_slice t * v'_slice t := fun t ↦ by
      have hvt : verticalCoord (Φ (t, y')) = t := verticalCoord_splitEquiv _
      have htt : tangentialCLM m (Φ (t, y')) = y' := by
        simp only [Φ, scrSplitEq_apply, map_add, tangentialCLM_tangentialEmbedCLM, map_smul,
          tangentialCLM_eLast, smul_zero, add_zero]
        rfl
      simp only [F₁, verticalAntiderivative, hvt, htt, inner_smul_left, RCLike.conj_to_real]
      rfl
    have hF₂_eq : ∀ t, F₂ (Φ (t, y')) = -((-g_slice t) * v_slice t) := fun t ↦ by
      simp only [F₂, g_slice, v_slice, neg_mul, neg_neg]
    calc ∫ t in a..b, F₁ (Φ (t, y'))
        = ∫ t in a..b, u_slice t * v'_slice t := by simp only [hF₁_eq]
      _ = u_slice b * v_slice b - u_slice a * v_slice a -
            ∫ t in a..b, (-g_slice t) * v_slice t := hibp
      _ = -∫ t in a..b, (-g_slice t) * v_slice t := by rw [hva, hvb]; ring
      _ = ∫ t in a..b, -((-g_slice t) * v_slice t) :=
            (intervalIntegral.integral_neg).symm
      _ = ∫ t in a..b, F₂ (Φ (t, y')) := by simp only [hF₂_eq]
  · push Not at hy'
    have hout : ∀ t : ℝ, Φ (t, y') ∉ ball x₀ ρ := fun t hmem ↦ by
      rw [mem_ball, dist_eq_norm] at hmem
      have hsq : ‖Φ (t, y') - x₀‖ ^ 2 < ρ ^ 2 :=
        pow_lt_pow_left₀ hmem (norm_nonneg _) (by norm_num)
      change ‖scrSplitEq m (WithLp.toLp 2 (t, y')) - x₀‖ ^ 2 < ρ ^ 2 at hsq
      rw [norm_splitEquiv_sub_sq] at hsq
      nlinarith [sq_nonneg (t - t₀), norm_nonneg (y' - x₀'), hρ_pos]
    have h1 : (fun t : ℝ ↦ F₁ (Φ (t, y'))) = 0 := funext fun t ↦ hF₁_zero _ (hout t)
    have h2 : (fun t : ℝ ↦ F₂ (Φ (t, y'))) = 0 := funext fun t ↦ hF₂_zero _ (hout t)
    rw [h1, h2]

end VerticalAntiderivative

end TauCeti.PDE
