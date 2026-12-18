module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Harmonic.KelvinTransform
public import PaperLib.Analysis.Holder.BoundaryRescaling
public import PaperLib.Analysis.Holder.TwoBoundaryGluing
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Fundamental Solution, Layer Potentials, and Dirichlet Uniqueness on `C^{1,α}` Domains

This module introduces the Laplace fundamental solution `S_n`, harmonicity at infinity via the
Kelvin transform, single- and double-layer potentials `v_Ω`, `w_Ω`, and boundary layer operators
`V_Ω`, `W_{\partial\Omega}`, `W^*_{\partial\Omega}` on bounded `C^1` / `C^{1,α}` Euclidean
domains `Ω ⊆ ℝⁿ` (`n ≥ 3`), together with scaling laws, interior and exterior Dirichlet
uniqueness, explicit ball evaluations, and a non-decaying exterior counterexample under standard
Lean axioms.

## Main declarations

* `HolderPotential.unitSphereArea`: surface measure `s_n = n ω_n` of the unit sphere in `ℝⁿ`.
* `HolderPotential.laplaceFundamentalSolution`: normalized fundamental solution
  `S_n(x) = -TauCeti.newtonianKernel n x = |x|^{2-n} / ((2 - n) s_n)` for `n ≥ 3`.
* `HolderPotential.IsHarmonicAtInfinity`: harmonicity of the Kelvin transform in a neighborhood of
  the origin, implying `O(‖x‖^{2-n})` value and `O(‖x‖^{1-n})` gradient decay as `‖x‖ → ∞`.
* `HolderPotential.extFrontierFun`, `HolderPotential.singleLayerPotential`,
  `HolderPotential.doubleLayerPotential`, `HolderPotential.singleLayerBoundaryOp`,
  `HolderPotential.doubleLayerBoundaryOp`, `HolderPotential.doubleLayerAdjointBoundaryOp`:
  layer-potential and boundary-integral operators and their dilation scaling laws.
* `HolderPotential.integral_laplaceFundamentalSolution_neg`: negativity of `∫_{∂Ω} S_n dσ` when
  `n ≥ 3` and `0 ∉ ∂Ω`.
* `HolderPotential.eqOn_of_harmonicOnNhd_eqOn_frontier`,
  `HolderPotential.boundaryTraceCLM_injective`,
  `HolderPotential.eqOn_exterior_of_harmonicOnNhd_tendsto_zero`,
  `HolderPotential.eqOn_exterior_of_harmonicOnNhd_isHarmonicAtInfinity`: interior and exterior
  Dirichlet uniqueness via the weak maximum principle under standard Lean axioms.

## Source correspondence

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2–3.
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section UnitSphereAndFundamentalSolution

/-- The `(n - 1)`-dimensional Hausdorff surface measure `s_n` of the unit sphere `∂B_n(0, 1)`
in `ℝⁿ`. -/
def unitSphereArea (n : ℕ) : ℝ :=
  (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

theorem unitSphereArea_def (n : ℕ) :
    unitSphereArea n = (μHE[n - 1] (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  rw [unitSphereArea]

/-- In any dimension `n`, `s_n = n ω_n`, where `ω_n` is the volume of the Euclidean unit ball. -/
theorem unitSphereArea_eq_mul_volume_real {n : ℕ} :
    unitSphereArea n = (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have h := TauCeti.euclideanHausdorffMeasure_sphere_zero_one
    (E := EuclideanSpace ℝ (Fin n))
  rw [hfin] at h
  rw [unitSphereArea_def, h, ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.real_def]

/-- Positivity of the unit sphere surface area `s_n` for `n ≥ 1`. -/
theorem unitSphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < unitSphereArea n := by
  rw [unitSphereArea_eq_mul_volume_real]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact mul_pos hn0 (TauCeti.volume_real_unitBall_pos n)

/-- The normalized fundamental solution `S_n(x) = |x|^{2-n} / ((2 - n) s_n)` of the Laplace
operator on `ℝⁿ` (`n ≥ 3`), defined as `-TauCeti.newtonianKernel n x` and totalized to `0` at the
origin. -/
def laplaceFundamentalSolution (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -TauCeti.newtonianKernel n x

theorem laplaceFundamentalSolution_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    laplaceFundamentalSolution n x = -TauCeti.newtonianKernel n x := by
  rw [laplaceFundamentalSolution]

@[simp]
theorem laplaceFundamentalSolution_zero (n : ℕ) :
    laplaceFundamentalSolution n 0 = 0 := by
  simp [laplaceFundamentalSolution]

theorem laplaceFundamentalSolution_sub_comm (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    laplaceFundamentalSolution n (x - y) = laplaceFundamentalSolution n (y - x) := by
  simp [laplaceFundamentalSolution, TauCeti.newtonianKernel_sub_comm]

theorem laplaceFundamentalSolution_neg_of_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    laplaceFundamentalSolution n x < 0 := by
  rw [laplaceFundamentalSolution_def, neg_lt_zero]
  exact TauCeti.newtonianKernel_pos n hn hx

theorem laplaceFundamentalSolution_smul (n : ℕ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    laplaceFundamentalSolution n (r • x) =
      ‖r‖ ^ (2 - (n : ℝ)) * laplaceFundamentalSolution n x := by
  rw [laplaceFundamentalSolution_def, TauCeti.newtonianKernel_smul,
    laplaceFundamentalSolution_def]
  ring

theorem laplaceFundamentalSolution_eq_rpow_div {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    laplaceFundamentalSolution n x =
      ‖x‖ ^ (2 - (n : ℝ)) / ((2 - (n : ℝ)) * unitSphereArea n) := by
  rw [laplaceFundamentalSolution_def, TauCeti.newtonianKernel_def,
    unitSphereArea_eq_mul_volume_real (n := n)]
  have h1 : -(((n : ℝ) * ((n : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) =
      ((2 - (n : ℝ)) * ((n : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)))⁻¹ := by
    rw [← inv_neg]
    congr 1
    ring
  rw [div_eq_mul_inv, ← neg_mul, h1, mul_comm]

theorem laplaceFundamentalSolution_three (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceFundamentalSolution 3 x = -(4 * Real.pi * ‖x‖)⁻¹ := by
  rw [laplaceFundamentalSolution_def, TauCeti.newtonianKernel_three]

theorem hasFDerivAt_laplaceFundamentalSolution {n : ℕ} (hn : n ≠ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (laplaceFundamentalSolution n)
      ((((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x‖ ^ (-(n : ℝ))) • innerSL ℝ x) x := by
  have h := (TauCeti.hasFDerivAt_newtonianKernel n hn hx).neg
  change HasFDerivAt (laplaceFundamentalSolution n) _ x at h
  refine h.congr_fderiv ?_
  ext v
  simp only [neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

theorem fderiv_laplaceFundamentalSolution {n : ℕ} (hn : n ≠ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (laplaceFundamentalSolution n) x =
      ((((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x‖ ^ (-(n : ℝ))) • innerSL ℝ x) := by
  have hfun : laplaceFundamentalSolution n = -TauCeti.newtonianKernel n := by
    ext y; rw [laplaceFundamentalSolution_def, Pi.neg_apply]
  rw [hfun, fderiv_neg, TauCeti.fderiv_newtonianKernel n hn x]
  ext v
  simp only [neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

theorem fderiv_laplaceFundamentalSolution_apply {n : ℕ} (hn : n ≠ 2)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (laplaceFundamentalSolution n) x v =
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x‖ ^ (-(n : ℝ)) * ⟪x, v⟫_ℝ := by
  rw [fderiv_laplaceFundamentalSolution hn x]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]

theorem fderiv_laplaceFundamentalSolution_neg {n : ℕ} (hn : n ≠ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (laplaceFundamentalSolution n) (-x) =
      -fderiv ℝ (laplaceFundamentalSolution n) x := by
  ext v
  rw [neg_apply, fderiv_laplaceFundamentalSolution_apply hn (-x) v,
    fderiv_laplaceFundamentalSolution_apply hn x v, norm_neg, inner_neg_left]
  ring

theorem fderiv_laplaceFundamentalSolution_smul {n : ℕ} (hn : n ≠ 2)
    {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (laplaceFundamentalSolution n) (r • x) =
      r ^ (1 - (n : ℝ)) • fderiv ℝ (laplaceFundamentalSolution n) x := by
  ext v
  rw [smul_apply, fderiv_laplaceFundamentalSolution_apply hn (r • x) v,
    fderiv_laplaceFundamentalSolution_apply hn x v, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg x), real_inner_smul_left, smul_eq_mul]
  have hrpow : r ^ (-(n : ℝ)) * r = r ^ (1 - (n : ℝ)) := by
    calc
      r ^ (-(n : ℝ)) * r = r ^ (-(n : ℝ)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (-(n : ℝ) + 1) := (Real.rpow_add hr _ _).symm
      _ = r ^ (1 - (n : ℝ)) := by congr 1; ring
  calc
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        (r ^ (-(n : ℝ)) * ‖x‖ ^ (-(n : ℝ))) * (r * ⟪x, v⟫_ℝ)
      = (r ^ (-(n : ℝ)) * r) *
          (((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
            ‖x‖ ^ (-(n : ℝ)) * ⟪x, v⟫_ℝ) := by ring
    _ = r ^ (1 - (n : ℝ)) * _ := by rw [hrpow]

@[simp]
theorem norm_fderiv_laplaceFundamentalSolution {n : ℕ} (hn : n ≠ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖fderiv ℝ (laplaceFundamentalSolution n) x‖ =
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ‖x‖ ^ (1 - (n : ℝ)) := by
  have hfun : laplaceFundamentalSolution n = -TauCeti.newtonianKernel n := by
    ext y; rw [laplaceFundamentalSolution_def, Pi.neg_apply]
  rw [hfun, fderiv_neg, norm_neg, TauCeti.norm_fderiv_newtonianKernel n hn hx]

theorem fderiv_laplaceFundamentalSolution_eq_zero_of_zero {n : ℕ} (hn : n ≠ 2) :
    fderiv ℝ (laplaceFundamentalSolution n) 0 = 0 := by
  rw [fderiv_laplaceFundamentalSolution hn 0]; simp

theorem harmonicAt_laplaceFundamentalSolution (n : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HarmonicAt (laplaceFundamentalSolution n) x :=
  (TauCeti.harmonicAt_newtonianKernel n hx).neg

theorem harmonicOnNhd_laplaceFundamentalSolution (n : ℕ) :
    HarmonicOnNhd (laplaceFundamentalSolution n)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hx ↦ harmonicAt_laplaceFundamentalSolution n (Set.mem_compl_singleton_iff.mp hx)

theorem harmonicAt_laplaceFundamentalSolution_sub (n : ℕ)
    {x a : EuclideanSpace ℝ (Fin n)} (hxa : x ≠ a) :
    HarmonicAt (fun y ↦ laplaceFundamentalSolution n (y - a)) x :=
  (TauCeti.harmonicAt_newtonianKernel_sub n hxa).neg

theorem harmonicOnNhd_laplaceFundamentalSolution_sub (n : ℕ)
    (a : EuclideanSpace ℝ (Fin n)) :
    HarmonicOnNhd (fun x ↦ laplaceFundamentalSolution n (x - a)) ({a}ᶜ : Set _) :=
  fun _ hx ↦ harmonicAt_laplaceFundamentalSolution_sub n (Set.mem_compl_singleton_iff.mp hx)

theorem analyticOnNhd_laplaceFundamentalSolution (n : ℕ) :
    AnalyticOnNhd ℝ (laplaceFundamentalSolution n)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  (harmonicOnNhd_laplaceFundamentalSolution n).analyticOnNhd

theorem analyticOnNhd_fderiv_laplaceFundamentalSolution (n : ℕ) :
    AnalyticOnNhd ℝ (fderiv ℝ (laplaceFundamentalSolution n))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun x hx ↦ (analyticOnNhd_laplaceFundamentalSolution n x hx).fderiv

theorem tendsto_laplaceFundamentalSolution_atTop {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (laplaceFundamentalSolution n) (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  have hexp : 0 < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrpow : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (2 - (n : ℝ)))
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop hexp).comp
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n)))
    refine hpow.congr fun x ↦ ?_
    change ‖x‖ ^ (-((n : ℝ) - 2)) = ‖x‖ ^ (2 - (n : ℝ))
    congr 1; ring
  let c : ℝ := -((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hfun : laplaceFundamentalSolution n = fun x ↦ c * ‖x‖ ^ (2 - (n : ℝ)) := by
    ext x
    rw [laplaceFundamentalSolution_def, TauCeti.newtonianKernel_def]
    dsimp only [c]
    ring
  rw [hfun]
  simpa only [mul_zero] using hrpow.const_mul c

theorem mul_rpow_laplaceFundamentalSolution_of_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ((n : ℝ) - 2) * unitSphereArea n * ‖x‖ ^ ((n : ℝ) - 2) *
        laplaceFundamentalSolution n x = -1 := by
  rw [laplaceFundamentalSolution_eq_rpow_div x]
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hspos : 0 < unitSphereArea n := unitSphereArea_pos (by omega : 1 ≤ n)
  have h3n : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h2n : (2 : ℝ) - n = -((n : ℝ) - 2) := by ring
  rw [h2n, Real.rpow_neg hxnorm.le]
  have hpow_ne : ‖x‖ ^ ((n : ℝ) - 2) ≠ 0 := (Real.rpow_pos_of_pos hxnorm _).ne'
  have h2n_ne : (2 : ℝ) - n ≠ 0 := by linarith
  field_simp [hspos.ne', hn2, h2n_ne, hpow_ne]

theorem tendsto_mul_rpow_laplaceFundamentalSolution_atTop {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) - 2) * unitSphereArea n * ‖x‖ ^ ((n : ℝ) - 2) *
        laplaceFundamentalSolution n x)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 (-1)) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  have hne : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in cocompact _, x ≠ 0 := by
    rw [← Metric.cobounded_eq_cocompact]
    exact (eventually_cobounded_le_norm (E := EuclideanSpace ℝ (Fin n)) (1 : ℝ)).mono
      fun x hx ↦ norm_pos_iff.mp (lt_of_lt_of_le one_pos hx)
  filter_upwards [hne] with x hx
  exact (mul_rpow_laplaceFundamentalSolution_of_ne_zero hn hx).symm

end UnitSphereAndFundamentalSolution

section HarmonicAtInfinity

/-- A function `u : ℝⁿ → ℝ` is harmonic at infinity if its Kelvin transform agrees in a
punctured neighborhood of `0` with a function harmonic at `0`. -/
def IsHarmonicAtInfinity {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicAt v 0 ∧
    ∀ᶠ y in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin n)), v y = InnerProductSpace.kelvinTransform u y

theorem isHarmonicAtInfinity_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsHarmonicAtInfinity u =
      (∃ v : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicAt v 0 ∧
        ∀ᶠ y in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin n)),
          v y = InnerProductSpace.kelvinTransform u y) := by
  rw [IsHarmonicAtInfinity]

theorem isHarmonicAtInfinity_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsHarmonicAtInfinity u ↔
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicAt v 0 ∧
        ∀ᶠ y in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin n)),
          v y = InnerProductSpace.kelvinTransform u y := by
  rw [isHarmonicAtInfinity_def]

theorem isHarmonicAtInfinity_zero (n : ℕ) :
    IsHarmonicAtInfinity (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨0, harmonicAt_const 0, Eventually.of_forall fun y ↦ by
    change (0 : ℝ) = InnerProductSpace.kelvinTransform (0 : EuclideanSpace ℝ (Fin n) → ℝ) y
    rw [InnerProductSpace.kelvinTransform_zero_fun]; rfl⟩

theorem IsHarmonicAtInfinity.add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHarmonicAtInfinity u) (hv : IsHarmonicAtInfinity v) :
    IsHarmonicAtInfinity (u + v) := by
  obtain ⟨u₀, hu₀, hu_eq⟩ := hu
  obtain ⟨v₀, hv₀, hv_eq⟩ := hv
  refine ⟨u₀ + v₀, hu₀.add hv₀, ?_⟩
  filter_upwards [hu_eq, hv_eq] with y hyu hyv
  change u₀ y + v₀ y = InnerProductSpace.kelvinTransform (u + v) y
  rw [hyu, hyv, InnerProductSpace.kelvinTransform_add]; rfl

theorem IsHarmonicAtInfinity.smul {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (c : ℝ) (hu : IsHarmonicAtInfinity u) :
    IsHarmonicAtInfinity (c • u) := by
  obtain ⟨u₀, hu₀, hu_eq⟩ := hu
  refine ⟨c • u₀, hu₀.const_smul, ?_⟩
  filter_upwards [hu_eq] with y hyu
  change c • u₀ y = InnerProductSpace.kelvinTransform (c • u) y
  rw [hyu, InnerProductSpace.kelvinTransform_smul]; rfl

theorem IsHarmonicAtInfinity.neg {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHarmonicAtInfinity u) : IsHarmonicAtInfinity (-u) := by
  simpa using hu.smul (-1 : ℝ)

theorem IsHarmonicAtInfinity.sub {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHarmonicAtInfinity u) (hv : IsHarmonicAtInfinity v) :
    IsHarmonicAtInfinity (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem isHarmonicAtInfinity_laplaceFundamentalSolution (n : ℕ) :
    IsHarmonicAtInfinity (laplaceFundamentalSolution n) := by
  let c : ℝ := -((n : ℝ) * ((n : ℝ) - 2) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  refine ⟨fun _ ↦ c, harmonicAt_const c, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards with y hy
  have hfin : (n : ℝ) = (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by simp
  have hfun : laplaceFundamentalSolution n =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) • c := by
    ext x
    rw [laplaceFundamentalSolution_def, TauCeti.newtonianKernel_def, smul_eq_mul, ← hfin]
    dsimp only [c]
    ring
  rw [hfun]
  exact (InnerProductSpace.kelvinTransform_norm_rpow_two_sub_finrank_smul_of_ne_zero c hy).symm

theorem IsHarmonicAtInfinity.exists_norm_le_rpow {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHarmonicAtInfinity u) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → ‖u x‖ ≤ C * ‖x‖ ^ (2 - (n : ℝ)) := by
  obtain ⟨v, hv_harm, hv_eq⟩ := hu
  have hv_cont : ContinuousAt v 0 := hv_harm.1.continuousAt
  obtain ⟨δ, hδ, hball_v⟩ := Metric.continuousAt_iff.mp hv_cont 1 one_pos
  have hev_eq := eventually_nhdsWithin_iff.mp hv_eq
  rw [Metric.eventually_nhds_iff] at hev_eq
  obtain ⟨δ', hδ', hball_eq⟩ := hev_eq
  let r : ℝ := min δ δ'
  have hr : 0 < r := lt_min hδ hδ'
  let R : ℝ := r⁻¹ + 1
  have hR : 0 < R := by positivity
  let C : ℝ := ‖v 0‖ + 1
  have hC : 0 ≤ C := by positivity
  refine ⟨C, R, hC, hR, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hR.trans_le hx)
  have hinv_norm : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ (norm_pos_iff.mpr hx0).ne', mul_one]
  have hinv_lt : ‖(‖x‖ ^ 2)⁻¹ • x‖ < r := by
    rw [hinv_norm]
    have hrx : r⁻¹ < ‖x‖ := lt_of_lt_of_le (by linarith) hx
    exact (inv_lt_comm₀ hr (norm_pos_iff.mpr hx0)).mp hrx
  have hinv_ne : (‖x‖ ^ 2)⁻¹ • x ≠ 0 := by
    rw [ne_eq, ← norm_eq_zero, hinv_norm]
    exact inv_ne_zero (norm_pos_iff.mpr hx0).ne'
  have hdist_r : dist ((‖x‖ ^ 2)⁻¹ • x) 0 < δ' := by
    simpa [dist_zero_right] using hinv_lt.trans_le (min_le_right δ δ')
  have hv_eq_kel := hball_eq hdist_r hinv_ne
  have hdist_l : dist ((‖x‖ ^ 2)⁻¹ • x) 0 < δ := by
    simpa [dist_zero_right] using hinv_lt.trans_le (min_le_left δ δ')
  have hv_bd : ‖v ((‖x‖ ^ 2)⁻¹ • x)‖ ≤ C := by
    have hdv := (hball_v hdist_l).le
    rw [dist_eq_norm] at hdv
    linarith [norm_sub_norm_le (v ((‖x‖ ^ 2)⁻¹ • x)) (v 0)]
  have hkel := InnerProductSpace.kelvinTransform_kelvinTransform_of_ne_zero u hx0
  have hkel_eq : u x = ‖x‖ ^ (2 - (n : ℝ)) * v ((‖x‖ ^ 2)⁻¹ • x) := by
    conv_lhs => rw [← hkel]
    rw [InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq _ hx0, smul_eq_mul,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n by simp, ← hv_eq_kel]
  rw [hkel_eq, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), mul_comm]
  exact mul_le_mul_of_nonneg_right hv_bd (Real.rpow_nonneg (norm_nonneg x) _)

theorem IsHarmonicAtInfinity.tendsto_zero {n : ℕ} (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHarmonicAtInfinity u) :
    Tendsto u (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  obtain ⟨C, R, _, hR, hbd⟩ := hu.exists_norm_le_rpow
  have hexp : 0 < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrpow : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ C * ‖x‖ ^ (2 - (n : ℝ)))
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop hexp).comp
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n)))
    have hpow' : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (2 - (n : ℝ)))
        (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) :=
      hpow.congr fun x ↦ by
        change ‖x‖ ^ (-((n : ℝ) - 2)) = ‖x‖ ^ (2 - (n : ℝ))
        congr 1; ring
    simpa only [mul_zero] using hpow'.const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrpow (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n))).eventually
    (eventually_ge_atTop R)] with x hx
  exact hbd x hx

private lemma hasFDerivAt_inv_sq_smul {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2)⁻¹ • z)
      ((‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        ((2 : ℝ) * (‖x‖ ^ 4)⁻¹) • (innerSL ℝ x).smulRight x) x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2)⁻¹ • z) =
      fun z ↦ ‖z‖ ^ (-2 : ℝ) • z := by
    ext z
    rw [Real.rpow_neg (norm_nonneg z)]
    norm_cast
  have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-2 : ℝ))
      ((-2 * ‖x‖ ^ (-4 : ℝ)) • innerSL ℝ x) x := by
    simpa [show (-2 : ℝ) - 2 = -4 by ring] using
      TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 : ℝ) hx
  have hsmul := hpow.smul (hasFDerivAt_id x)
  rw [hfun]
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerSL_apply_apply, id_eq]
  have hxpos : 0 ≤ ‖x‖ := norm_nonneg x
  have hm2 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hxpos]; norm_cast
  have hm4 : ‖x‖ ^ (-4 : ℝ) = (‖x‖ ^ 4)⁻¹ := by
    rw [Real.rpow_neg hxpos]; norm_cast
  rw [hm2, hm4, sub_eq_add_neg]
  congr 1
  rw [← neg_smul, smul_smul]
  congr 1
  ring

private lemma opNorm_inv_sq_smul_fderiv_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    ‖(‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        ((2 : ℝ) * (‖x‖ ^ 4)⁻¹) • (innerSL ℝ x).smulRight x‖ ≤
      3 * ‖x‖ ^ (-2 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 : ‖(‖x‖ ^ 2)⁻¹ • v‖ ≤ ‖x‖ ^ (-2 : ℝ) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg x)]
    norm_cast
  have h2 : ‖(((2 : ℝ) * (‖x‖ ^ 4)⁻¹) * ⟪x, v⟫_ℝ) • x‖ ≤
      (2 * ‖x‖ ^ (-2 : ℝ)) * ‖v‖ := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity)]
    have hcs : ‖⟪x, v⟫_ℝ‖ ≤ ‖x‖ * ‖v‖ := norm_inner_le_norm x v
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    calc
      2 * (‖x‖ ^ 4)⁻¹ * ‖⟪x, v⟫_ℝ‖ * ‖x‖
        ≤ 2 * (‖x‖ ^ 4)⁻¹ * (‖x‖ * ‖v‖) * ‖x‖ := by gcongr
      _ = 2 * ((‖x‖ ^ 2)⁻¹ * ((‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2))) * ‖v‖ := by ring
      _ = (2 * (‖x‖ ^ 2)⁻¹) * ‖v‖ := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hxpos.ne'), mul_one]
      _ = (2 * ‖x‖ ^ (-2 : ℝ)) * ‖v‖ := by
          rw [Real.rpow_neg hxpos.le]; norm_cast
  calc
    ‖((‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        ((2 : ℝ) * (‖x‖ ^ 4)⁻¹) • (innerSL ℝ x).smulRight x) v‖
      = ‖(‖x‖ ^ 2)⁻¹ • v - (((2 : ℝ) * (‖x‖ ^ 4)⁻¹) * ⟪x, v⟫_ℝ) • x‖ := by
          simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
    _ ≤ ‖(‖x‖ ^ 2)⁻¹ • v‖ + ‖(((2 : ℝ) * (‖x‖ ^ 4)⁻¹) * ⟪x, v⟫_ℝ) • x‖ :=
        norm_sub_le _ _
    _ ≤ ‖x‖ ^ (-2 : ℝ) * ‖v‖ + (2 * ‖x‖ ^ (-2 : ℝ)) * ‖v‖ := add_le_add h1 h2
    _ = 3 * ‖x‖ ^ (-2 : ℝ) * ‖v‖ := by ring

theorem IsHarmonicAtInfinity.exists_norm_fderiv_le_rpow {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHarmonicAtInfinity u) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
      ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ →
        ‖fderiv ℝ u x‖ ≤ C * ‖x‖ ^ (1 - (n : ℝ)) := by
  obtain ⟨v, hv_harm, hv_eq⟩ := hu
  have hv_cd : ContDiffAt ℝ 2 v 0 := hv_harm.1
  have hv_cont : ContinuousAt v 0 := hv_cd.continuousAt
  have hv1_cont : ContinuousAt (fderiv ℝ v) 0 :=
    (hv_cd.fderiv_right (m := 1) (by norm_num)).continuousAt
  obtain ⟨δ₀, hδ₀, hball_v0⟩ := Metric.continuousAt_iff.mp hv_cont 1 one_pos
  obtain ⟨δ₁, hδ₁, hball_v1⟩ := Metric.continuousAt_iff.mp hv1_cont 1 one_pos
  have hv_diff_nhd : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ v y :=
    (hv_cd.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  rw [Metric.eventually_nhds_iff] at hv_diff_nhd
  obtain ⟨δ₂, hδ₂, hdiff_v⟩ := hv_diff_nhd
  have hev_eq := eventually_nhdsWithin_iff.mp hv_eq
  rw [Metric.eventually_nhds_iff] at hev_eq
  obtain ⟨δ₃, hδ₃, hball_eq⟩ := hev_eq
  let r : ℝ := min (min δ₀ δ₁) (min δ₂ δ₃)
  have hr : 0 < r := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ hδ₃)
  let R : ℝ := max 1 (2 * r⁻¹ + 2)
  have hR1 : 1 ≤ R := le_max_left _ _
  let M₀ : ℝ := ‖v 0‖ + 1
  let M₁ : ℝ := ‖fderiv ℝ v 0‖ + 1
  let C : ℝ := |2 - (n : ℝ)| * M₀ + 3 * M₁
  have hM₀ : 0 ≤ M₀ := by positivity
  have hM₁ : 0 ≤ M₁ := by positivity
  have hC : 0 ≤ C := by positivity
  refine ⟨C, R, hC, hR1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ ‖x‖ := hR1.trans hx
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx1
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  have hinv_norm : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ≠ 0 →
      ‖(‖z‖ ^ 2)⁻¹ • z‖ = ‖z‖⁻¹ := fun {z} hz ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne', mul_one]
  have hz_small : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ ball x (‖x‖ / 2) →
      z ≠ 0 ∧ ‖(‖z‖ ^ 2)⁻¹ • z‖ < r := fun {z} hz ↦ by
    have hdz := mem_ball.mp hz
    rw [dist_comm] at hdz
    have h1 := norm_sub_norm_le x z
    rw [← dist_eq_norm] at h1
    have hz_gt : ‖x‖ / 2 < ‖z‖ := by linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hrx : 2 * r⁻¹ + 2 ≤ ‖x‖ := (le_max_right 1 _).trans hx
    have hinv_lt : ‖z‖⁻¹ < r := (inv_lt_comm₀ hr hz_pos).mp (by linarith)
    rw [hinv_norm hz0]
    exact ⟨hz0, hinv_lt⟩
  have hev_u : u =ᶠ[𝓝 x]
      fun z ↦ ‖z‖ ^ (2 - (n : ℝ)) * v ((‖z‖ ^ 2)⁻¹ • z) := by
    filter_upwards [ball_mem_nhds x (half_pos hxpos)] with z hz
    obtain ⟨hz0, hzr⟩ := hz_small hz
    have hinv_ne : (‖z‖ ^ 2)⁻¹ • z ≠ 0 := by
      rw [ne_eq, ← norm_eq_zero, hinv_norm hz0]
      exact inv_ne_zero (norm_pos_iff.mpr hz0).ne'
    have hdist3 : dist ((‖z‖ ^ 2)⁻¹ • z) 0 < δ₃ := by
      simpa [dist_zero_right] using
        hzr.trans_le ((min_le_right (min δ₀ δ₁) (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃))
    have hveq := hball_eq hdist3 hinv_ne
    conv_lhs => rw [← InnerProductSpace.kelvinTransform_kelvinTransform_of_ne_zero u hz0]
    rw [InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq _ hz0, smul_eq_mul,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n by simp, ← hveq]
  have hnorm_rpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 - (n : ℝ)))
      (((2 - (n : ℝ)) * ‖x‖ ^ (-((n : ℝ)))) • innerSL ℝ x) x := by
    have h := TauCeti.hasFDerivAt_norm_rpow_of_ne (2 - (n : ℝ)) hx0
    refine h.congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    have : 2 - (n : ℝ) - 2 = -(n : ℝ) := by ring
    rw [this]
  have hxr := (hz_small (mem_ball_self (half_pos hxpos))).2
  have hcomp_v : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ v ((‖z‖ ^ 2)⁻¹ • z))
      ((fderiv ℝ v ((‖x‖ ^ 2)⁻¹ • x)).comp
        ((‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          ((2 : ℝ) * (‖x‖ ^ 4)⁻¹) • (innerSL ℝ x).smulRight x)) x := by
    have hdist2 : dist ((‖x‖ ^ 2)⁻¹ • x) 0 < δ₂ := by
      simpa [dist_zero_right] using
        hxr.trans_le ((min_le_right (min δ₀ δ₁) (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃))
    let invSq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ (‖z‖ ^ 2)⁻¹ • z
    have hdv : DifferentiableAt ℝ v (invSq x) := hdiff_v hdist2
    exact hdv.hasFDerivAt.comp x (hasFDerivAt_inv_sq_smul hx0 : HasFDerivAt invSq _ x)
  have hprod := hnorm_rpow.mul hcomp_v
  have hdist0 : dist ((‖x‖ ^ 2)⁻¹ • x) 0 < δ₀ := by
    simpa [dist_zero_right] using
      hxr.trans_le ((min_le_left (min δ₀ δ₁) (min δ₂ δ₃)).trans (min_le_left δ₀ δ₁))
  have hv0_bd : ‖v ((‖x‖ ^ 2)⁻¹ • x)‖ ≤ M₀ := by
    have hdv := (hball_v0 hdist0).le
    rw [dist_eq_norm] at hdv
    linarith [norm_sub_norm_le (v ((‖x‖ ^ 2)⁻¹ • x)) (v 0)]
  have hdist1 : dist ((‖x‖ ^ 2)⁻¹ • x) 0 < δ₁ := by
    simpa [dist_zero_right] using
      hxr.trans_le ((min_le_left (min δ₀ δ₁) (min δ₂ δ₃)).trans (min_le_right δ₀ δ₁))
  have hv1_bd : ‖fderiv ℝ v ((‖x‖ ^ 2)⁻¹ • x)‖ ≤ M₁ := by
    have hdv := (hball_v1 hdist1).le
    rw [dist_eq_norm] at hdv
    linarith [norm_sub_norm_le (fderiv ℝ v ((‖x‖ ^ 2)⁻¹ • x)) (fderiv ℝ v 0)]
  rw [hev_u.fderiv_eq]
  change ‖fderiv ℝ ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (2 - (n : ℝ))) *
    fun z ↦ v ((‖z‖ ^ 2)⁻¹ • z)) x‖ ≤ C * ‖x‖ ^ (1 - (n : ℝ))
  rw [hprod.fderiv]
  have hterm1 : ‖v ((‖x‖ ^ 2)⁻¹ • x) •
      (((2 - (n : ℝ)) * ‖x‖ ^ (-(n : ℝ))) • innerSL ℝ x)‖ ≤
      (|2 - (n : ℝ)| * M₀) * ‖x‖ ^ (1 - (n : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, norm_smul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), innerSL_apply_norm]
    have hmul : ‖x‖ ^ (-(n : ℝ)) * ‖x‖ = ‖x‖ ^ (1 - (n : ℝ)) := by
      calc
        ‖x‖ ^ (-(n : ℝ)) * ‖x‖ = ‖x‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖x‖ ^ (-(n : ℝ) + 1) := (Real.rpow_add hxpos _ _).symm
        _ = ‖x‖ ^ (1 - (n : ℝ)) := by congr 1; ring
    calc
      |v ((‖x‖ ^ 2)⁻¹ • x)| * (|2 - (n : ℝ)| * ‖x‖ ^ (-(n : ℝ)) * ‖x‖)
        = (|2 - (n : ℝ)| * ‖v ((‖x‖ ^ 2)⁻¹ • x)‖) * ‖x‖ ^ (1 - (n : ℝ)) := by
            rw [mul_assoc (|2 - (n : ℝ)|), hmul, Real.norm_eq_abs]; ring
      _ ≤ (|2 - (n : ℝ)| * M₀) * ‖x‖ ^ (1 - (n : ℝ)) := by gcongr
  have hterm2 : ‖‖x‖ ^ (2 - (n : ℝ)) •
      ((fderiv ℝ v ((‖x‖ ^ 2)⁻¹ • x)).comp
        ((‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          ((2 : ℝ) * (‖x‖ ^ 4)⁻¹) • (innerSL ℝ x).smulRight x))‖ ≤
      (3 * M₁) * ‖x‖ ^ (1 - (n : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
    have hcomp_bd := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hv1_bd (opNorm_inv_sq_smul_fderiv_le hx0) (norm_nonneg _) hM₁)
    have hrpow_le : ‖x‖ ^ (2 - (n : ℝ)) * ‖x‖ ^ (-2 : ℝ) ≤ ‖x‖ ^ (1 - (n : ℝ)) := by
      rw [← Real.rpow_add hxpos]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      linarith
    calc
      ‖x‖ ^ (2 - (n : ℝ)) * _
        ≤ ‖x‖ ^ (2 - (n : ℝ)) * (M₁ * (3 * ‖x‖ ^ (-2 : ℝ))) := by
            gcongr
      _ = (3 * M₁) * (‖x‖ ^ (2 - (n : ℝ)) * ‖x‖ ^ (-2 : ℝ)) := by ring
      _ ≤ (3 * M₁) * ‖x‖ ^ (1 - (n : ℝ)) := by gcongr
  refine (norm_add_le _ _).trans ((add_le_add hterm2 hterm1).trans_eq ?_)
  ring

end HarmonicAtInfinity

section LayerPotentialsAndOperators

/-- Zero-extension of a boundary function `f : frontier Ω → ℝ` to all of `ℝⁿ`. -/
def extFrontierFun {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : frontier Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  by classical exact if hx : x ∈ frontier Ω then f ⟨x, hx⟩ else 0

@[simp]
theorem extFrontierFun_of_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f : frontier Ω → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    extFrontierFun Ω f x = f ⟨x, hx⟩ := by
  classical
  rw [extFrontierFun]
  exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnx ↦ (hnx hx).elim⟩

theorem extFrontierFun_of_notMem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f : frontier Ω → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) :
    extFrontierFun Ω f x = 0 := by
  classical
  rw [extFrontierFun]
  exact dite_eq_iff'.mpr ⟨fun h ↦ (hx h).elim, fun _ ↦ rfl⟩

theorem extFrontierFun_add {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f g : frontier Ω → ℝ) :
    extFrontierFun Ω (f + g) = extFrontierFun Ω f + extFrontierFun Ω g := by
  ext x; classical by_cases hx : x ∈ frontier Ω <;> simp [extFrontierFun, hx]

theorem extFrontierFun_smul {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (f : frontier Ω → ℝ) :
    extFrontierFun Ω (c • f) = c • extFrontierFun Ω f := by
  ext x; classical by_cases hx : x ∈ frontier Ω <;> simp [extFrontierFun, hx]

/-- Single-layer potential `v_Ω[μ](x) = ∫_{∂Ω} S_n(x - y) μ(y) dσ_y`. -/
def singleLayerPotential {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, laplaceFundamentalSolution n (x - y) * μ y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)

theorem singleLayerPotential_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleLayerPotential Ω μ x =
      ∫ y, laplaceFundamentalSolution n (x - y) * μ y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rw [singleLayerPotential]

/-- Double-layer potential `w_Ω[μ](x) = -∫_{∂Ω} ν_Ω(y) · ∇ S_n(x - y) μ(y) dσ_y`. -/
def doubleLayerPotential {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (TauCeti.PDE.c1OutwardNormal hn Ω y) * μ y
    ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)

theorem doubleLayerPotential_def {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    doubleLayerPotential hn Ω μ x =
      -∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (TauCeti.PDE.c1OutwardNormal hn Ω y) * μ y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rw [doubleLayerPotential]

/-- Boundary trace of the single-layer potential `V_Ω[μ](x) = ∫_{∂Ω} S_n(x - y) μ(y) dσ_y`. -/
def singleLayerBoundaryOp {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  singleLayerPotential Ω μ x

theorem singleLayerBoundaryOp_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleLayerBoundaryOp Ω μ x = singleLayerPotential Ω μ x := by
  rw [singleLayerBoundaryOp]

/-- Boundary double-layer operator `W_{∂Ω}[μ](x) = -∫_{∂Ω} ν_Ω(y) · ∇ S_n(x - y) μ(y) dσ_y`.
-/
def doubleLayerBoundaryOp {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  doubleLayerPotential hn Ω μ x

theorem doubleLayerBoundaryOp_def {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    doubleLayerBoundaryOp hn Ω μ x = doubleLayerPotential hn Ω μ x := by
  rw [doubleLayerBoundaryOp]

/-- Adjoint boundary double-layer operator
`W^*_{∂Ω}[μ](x) = ∫_{∂Ω} ν_Ω(x) · ∇ S_n(x - y) μ(y) dσ_y`. -/
def doubleLayerAdjointBoundaryOp {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (TauCeti.PDE.c1OutwardNormal hn Ω x) * μ y
    ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)

theorem doubleLayerAdjointBoundaryOp_def {n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (μ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    doubleLayerAdjointBoundaryOp hn Ω μ x =
      ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (TauCeti.PDE.c1OutwardNormal hn Ω x) * μ y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rw [doubleLayerAdjointBoundaryOp]

theorem singleLayerPotential_zero (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    singleLayerPotential Ω 0 x = 0 := by
  simp [singleLayerPotential]

theorem singleLayerPotential_smul_fun {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleLayerPotential Ω (c • μ) x = c * singleLayerPotential Ω μ x := by
  simp only [singleLayerPotential, Pi.smul_apply, smul_eq_mul]
  have h : (fun y ↦ laplaceFundamentalSolution n (x - y) * (c * μ y)) =
      fun y ↦ c * (laplaceFundamentalSolution n (x - y) * μ y) := by
    ext y; ring
  rw [h, integral_const_mul]

theorem doubleLayerPotential_zero {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    doubleLayerPotential hn Ω 0 x = 0 := by
  simp [doubleLayerPotential]

theorem doubleLayerPotential_smul_fun {n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ) (μ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    doubleLayerPotential hn Ω (c • μ) x = c * doubleLayerPotential hn Ω μ x := by
  simp only [doubleLayerPotential, Pi.smul_apply, smul_eq_mul]
  have h : (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
      (TauCeti.PDE.c1OutwardNormal hn Ω y) * (c * μ y)) =
      fun y ↦ c * (fderiv ℝ (laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal hn Ω y) * μ y) := by
    ext y; ring
  rw [h, integral_const_mul]; ring

/-- Dilation scaling law for the single-layer potential:
`v_{r • Ω}[μ(r⁻¹ • ·)](r • x) = r * v_Ω[μ](x)` for `r > 0`, `1 ≤ n`. -/
theorem singleLayerPotential_smul_domain {n : ℕ} (hn : 1 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r)
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleLayerPotential (r • Ω) (fun w ↦ μ (r⁻¹ • w)) (r • x) =
      r * singleLayerPotential Ω μ x := by
  rw [singleLayerPotential_def, singleLayerPotential_def,
    euclideanSurfaceMeasure_smul_integral hr Ω, smul_eq_mul]
  have h_integrand : (fun y ↦ laplaceFundamentalSolution n (r • x - r • y) *
      μ (r⁻¹ • (r • y))) =
      fun y ↦ r ^ (2 - (n : ℝ)) * (laplaceFundamentalSolution n (x - y) * μ y) := by
    ext y
    rw [← smul_sub, laplaceFundamentalSolution_smul, Real.norm_of_nonneg hr.le,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul, mul_assoc]
  rw [h_integrand, integral_const_mul]
  have hr_pow : r ^ (n - 1) * r ^ (2 - (n : ℝ)) = r := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn
    rw [← Real.rpow_natCast r (n - 1), hn1, ← Real.rpow_add hr,
      show ((n : ℝ) - 1) + (2 - (n : ℝ)) = 1 by ring, Real.rpow_one]
  rw [← mul_assoc, hr_pow]

/-- Dilation invariance of the double-layer potential:
`w_{r • Ω}[μ(r⁻¹ • ·)](r • x) = w_Ω[μ](x)` for `r > 0`, `n ≠ 2`. -/
theorem doubleLayerPotential_smul_domain {n : ℕ} {hn : 0 < n} (hn2 : n ≠ 2)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC1Domain hn Ω)
    {r : ℝ} (hr : 0 < r) (μ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    doubleLayerPotential hn (r • Ω) (fun w ↦ μ (r⁻¹ • w)) (r • x) =
      doubleLayerPotential hn Ω μ x := by
  rw [doubleLayerPotential_def, doubleLayerPotential_def,
    euclideanSurfaceMeasure_smul_integral hr Ω, smul_eq_mul]
  have h_ae : (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (r • x - r • y)
        (TauCeti.PDE.c1OutwardNormal hn (r • Ω) (r • y)) * μ (r⁻¹ • (r • y))) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure Ω]
      fun y ↦ r ^ (1 - (n : ℝ)) * (fderiv ℝ (laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal hn Ω y) * μ y) := by
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [← smul_sub, fderiv_laplaceFundamentalSolution_smul hn2 hr, smul_apply, smul_eq_mul,
      c1OutwardNormal_smul hn hΩ hr hy, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, mul_assoc]
  rw [integral_congr_ae h_ae, integral_const_mul]
  have hr_pow : r ^ (n - 1) * r ^ (1 - (n : ℝ)) = 1 := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ n)
    rw [← Real.rpow_natCast r (n - 1), hn1, ← Real.rpow_add hr,
      show ((n : ℝ) - 1) + (1 - (n : ℝ)) = 0 by ring, Real.rpow_zero]
  rw [← mul_assoc, hr_pow, one_mul]

/-- Dilation invariance of the boundary double-layer operator `W_{∂Ω}`. -/
theorem doubleLayerBoundaryOp_smul_domain {n : ℕ} {hn : 0 < n} (hn2 : n ≠ 2)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC1Domain hn Ω)
    {r : ℝ} (hr : 0 < r) (μ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    doubleLayerBoundaryOp hn (r • Ω) (fun w ↦ μ (r⁻¹ • w)) (r • x) =
      doubleLayerBoundaryOp hn Ω μ x :=
  doubleLayerPotential_smul_domain hn2 hΩ hr μ x

/-- Dilation invariance of the adjoint boundary double-layer operator `W^*_{∂Ω}`. -/
theorem doubleLayerAdjointBoundaryOp_smul_domain {n : ℕ} {hn : 0 < n} (hn2 : n ≠ 2)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsC1Domain hn Ω)
    {r : ℝ} (hr : 0 < r) (μ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    doubleLayerAdjointBoundaryOp hn (r • Ω) (fun w ↦ μ (r⁻¹ • w)) (r • x) =
      doubleLayerAdjointBoundaryOp hn Ω μ x := by
  rw [doubleLayerAdjointBoundaryOp_def, doubleLayerAdjointBoundaryOp_def,
    euclideanSurfaceMeasure_smul_integral hr Ω, smul_eq_mul]
  have h_integrand : (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (r • x - r • y)
        (TauCeti.PDE.c1OutwardNormal hn (r • Ω) (r • x)) * μ (r⁻¹ • (r • y))) =
      fun y ↦ r ^ (1 - (n : ℝ)) * (fderiv ℝ (laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal hn Ω x) * μ y) := by
    ext y
    rw [← smul_sub, fderiv_laplaceFundamentalSolution_smul hn2 hr, smul_apply, smul_eq_mul,
      c1OutwardNormal_smul hn hΩ hr hx, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, mul_assoc]
  rw [h_integrand, integral_const_mul]
  have hr_pow : r ^ (n - 1) * r ^ (1 - (n : ℝ)) = 1 := by
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ n)
    rw [← Real.rpow_natCast r (n - 1), hn1, ← Real.rpow_add hr,
      show ((n : ℝ) - 1) + (1 - (n : ℝ)) = 0 by ring, Real.rpow_zero]
  rw [← mul_assoc, hr_pow, one_mul]

/-- The surface integral `∫_{∂Ω} S_n dσ` is strictly negative for every bounded nonempty Lipschitz
domain `Ω ⊆ ℝⁿ` (`n ≥ 3`) with `0 ∉ ∂Ω`. -/
theorem integral_laplaceFundamentalSolution_neg {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hne : Ω.Nonempty) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ω) :
    ∫ x, laplaceFundamentalSolution n x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) < 0 := by
  have hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤ :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  have hpos : 0 < TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  have hbdd : Bornology.IsBounded Ω := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hcomp : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hne_f : (frontier Ω).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    rw [hem, measure_empty] at hpos
    exact lt_irrefl _ hpos
  have hcont : ContinuousOn (laplaceFundamentalSolution n) (frontier Ω) :=
    fun x hx ↦ (analyticOnNhd_laplaceFundamentalSolution n x
      (mem_compl_singleton_iff.mpr fun h ↦ h0 (h ▸ hx))).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne_f hcont
  let M : ℝ := laplaceFundamentalSolution n x₀
  have hM_neg : M < 0 :=
    laplaceFundamentalSolution_neg_of_ne_zero hn (fun h ↦ h0 (h ▸ hx₀))
  have hm_finite : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    refine ⟨?_⟩
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
    rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
      inter_self] at hfin
  have hint_const : Integrable (fun _ ↦ M) (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    integrable_const M
  have hint_Sn : Integrable (laplaceFundamentalSolution n)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont
    have hmeas : AEStronglyMeasurable (laplaceFundamentalSolution n)
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact hcont.aestronglyMeasurable isClosed_frontier.measurableSet
    refine Integrable.of_bound hmeas B ?_
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ hB x hx
  have hle_ae : laplaceFundamentalSolution n ≤ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ω]
      fun _ ↦ M := by
    change ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω),
      laplaceFundamentalSolution n x ≤ M
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ hmax hx
  have hle_int : ∫ x, laplaceFundamentalSolution n x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤
      ∫ _, M ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    integral_mono_ae hint_Sn hint_const hle_ae
  have hconst_neg : ∫ _, M ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) < 0 := by
    rw [integral_const, smul_eq_mul, Measure.real_def]
    have hreal_pos : 0 < (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
      rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
        inter_self] at hpos hfin
      exact ENNReal.toReal_pos hpos.ne' hfin.ne
    exact mul_neg_of_pos_of_neg hreal_pos hM_neg
  exact lt_of_le_of_lt hle_int hconst_neg

end LayerPotentialsAndOperators

section DirichletUniqueness

/-- **Interior Dirichlet Uniqueness**: For `n ≥ 1`, two functions continuous on `closure Ω` and
harmonic on `interior (closure Ω)` that agree on `frontier (closure Ω)` agree on `closure Ω`. -/
theorem eqOn_of_harmonicOnNhd_eqOn_frontier {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hfcont : ContinuousOn f (closure Ω))
    (hgcont : ContinuousOn g (closure Ω)) (hf : HarmonicOnNhd f (interior (closure Ω)))
    (hg : HarmonicOnNhd g (interior (closure Ω))) (hbdry : EqOn f g (frontier (closure Ω))) :
    EqOn f g (closure Ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hdiff_cont : ContinuousOn (f - g) (closure Ω) := hfcont.sub hgcont
  have hdiff_cd : ∀ ⦃x⦄, x ∈ interior (closure Ω) → ContDiffAt ℝ 2 (f - g) x := fun x hx ↦
    (hf x hx).1.sub (hg x hx).1
  have hdiff_lap : ∀ ⦃x⦄, x ∈ interior (closure Ω) → Δ (f - g) x = 0 := fun x hx ↦ by
    have hha := (hf x hx).sub (hg x hx)
    exact hha.2.eq_of_nhds
  have hle := TauCeti.le_of_laplacian_nonneg_le_frontier hK hdiff_cont hdiff_cd
    (fun x hx ↦ (hdiff_lap hx).ge) (m := (0 : ℝ)) (fun x hx ↦ by
      change f x - g x ≤ 0; rw [hbdry hx, sub_self])
  have hge := TauCeti.ge_of_laplacian_nonpos_ge_frontier hK hdiff_cont hdiff_cd
    (fun x hx ↦ (hdiff_lap hx).le) (m := (0 : ℝ)) (fun x hx ↦ by
      change 0 ≤ f x - g x; rw [hbdry hx, sub_self])
  intro x hx
  exact sub_eq_zero.mp (le_antisymm (hle hx) (hge hx))

/-- Injectivity of the boundary trace map on `HarmonicClosureC1Holder α Ω` for any bounded
`C^{1,α}` domain `Ω ⊆ ℝⁿ`. -/
theorem harmonicClosureC1Holder_eq_zero_of_boundaryTrace_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {u : HarmonicClosureC1Holder α Ω}
    (hu : HarmonicClosureC1Holder.boundaryTraceCLM hΩ u = 0) : u = 0 := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have hint : interior (closure Ω) = Ω := hC1.interior_closure_eq
  have hcont : ContinuousOn u.toClosureC1Holder.extZero (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine u.toClosureC1Holder.valHolder.continuous.congr fun z ↦ ?_
    change u.toClosureC1Holder.valHolder z = u.toClosureC1Holder.extZero z.1
    rw [ClosureC1Holder.valHolder_apply, u.toClosureC1Holder.extZero_of_mem z.2]
  have hharm : HarmonicOnNhd u.toClosureC1Holder.extZero (interior (closure Ω)) := fun x hx ↦
    u.harmonicOnNhd_extZero x (by rwa [hΩ.isOpen.interior_eq, ← hint])
  have hbdry : EqOn u.toClosureC1Holder.extZero 0 (frontier (closure Ω)) := fun x hx ↦ by
    have hxf : x ∈ frontier Ω := frontier_closure_subset hx
    have h0 := congrArg (fun φ : BoundaryC1Holder α Ω ↦ φ ⟨x, hxf⟩) hu
    simp only [HarmonicClosureC1Holder.boundaryTraceCLM_apply,
      BoundaryC1Holder.zero_apply] at h0
    change u.toClosureC1Holder.extZero x = 0
    rw [u.toClosureC1Holder.extZero_of_mem (frontier_subset_closure hxf),
      HarmonicClosureC1Holder.toClosureC1Holder_apply]
    exact h0
  have heq := eqOn_of_harmonicOnNhd_eqOn_frontier hn hΩ.isBounded hcont continuousOn_const
    hharm (fun _ _ ↦ harmonicAt_const 0) hbdry
  apply HarmonicClosureC1Holder.ext
  intro z
  rw [HarmonicClosureC1Holder.zero_apply, ← HarmonicClosureC1Holder.toClosureC1Holder_apply,
    ← u.toClosureC1Holder.extZero_of_mem z.2]
  exact heq z.2

theorem boundaryTraceCLM_injective {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    Function.Injective (HarmonicClosureC1Holder.boundaryTraceCLM (α := α) hΩ) :=
  (injective_iff_map_eq_zero _).mpr fun _ h ↦
    harmonicClosureC1Holder_eq_zero_of_boundaryTrace_eq_zero hΩ h

/-- **Exterior Dirichlet Uniqueness**: For `n ≥ 1`, two functions continuous on `Ωᶜ`, harmonic on
`(closure Ω)ᶜ`, tending to `0` at infinity, and agreeing on `frontier Ω` agree everywhere on `Ωᶜ`.
-/
theorem eqOn_exterior_of_harmonicOnNhd_tendsto_zero {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hfcont : ContinuousOn f Ωᶜ)
    (hgcont : ContinuousOn g Ωᶜ) (hf : HarmonicOnNhd f (closure Ω)ᶜ)
    (hg : HarmonicOnNhd g (closure Ω)ᶜ) (hf_lim : Tendsto f (cocompact _) (𝓝 0))
    (hg_lim : Tendsto g (cocompact _) (𝓝 0)) (hbdry : EqOn f g (frontier Ω)) :
    EqOn f g Ωᶜ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro x hx
  have hlim : Tendsto (fun y ↦ f y - g y) (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    simpa only [sub_zero] using hf_lim.sub hg_lim
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball 0
  have habs : |f x - g x| ≤ 0 := by
    by_contra hnot
    push Not at hnot
    let ε : ℝ := |f x - g x| / 2
    have hε : 0 < ε := by positivity
    obtain ⟨C_k, hCk_comp, hCk⟩ :=
      hasBasis_cocompact.eventually_iff.mp (Metric.tendsto_nhds.mp hlim ε hε)
    obtain ⟨R₁, hR₁⟩ := hCk_comp.isBounded.subset_ball 0
    let R : ℝ := max (max R₀ R₁) (‖x‖ + 1)
    have hRpos : 0 < R := by positivity
    have hR0 : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hR1 : R₁ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hxR : ‖x‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let K : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R \ Ω
    have hK_comp : IsCompact K := (isCompact_closedBall 0 R).diff hΩ_open
    have hK_sub : K ⊆ Ωᶜ := fun _ hy ↦ hy.2
    have hxK : x ∈ K := ⟨mem_closedBall_zero_iff.mpr hxR.le, hx⟩
    have hint_K : interior K ⊆ (closure Ω)ᶜ := by
      have hdisj : Disjoint (interior K) Ω :=
        disjoint_left.mpr fun _ hz1 hz2 ↦ (interior_subset hz1).2 hz2
      exact (hdisj.closure_right isOpen_interior).subset_compl_right
    have hopen_sub : ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ (closure Ω)ᶜ ⊆ interior K :=
      interior_maximal
        (fun z hz ↦ ⟨ball_subset_closedBall hz.1, fun ho ↦ hz.2 (subset_closure ho)⟩)
        (isOpen_ball.inter isClosed_closure.isOpen_compl)
    have hfr_K : frontier K ⊆ frontier Ω ∪ sphere 0 R := by
      intro y hy
      have hy_cl : y ∈ K := (hK_comp.isClosed.frontier_subset) hy
      by_cases hy_s : ‖y‖ = R
      · exact Or.inr (mem_sphere_zero_iff_norm.mpr hy_s)
      · have hy_lt : ‖y‖ < R := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hy_cl.1) hy_s
        by_cases hy_mcl : y ∈ closure Ω
        · exact Or.inl ⟨hy_mcl, by rw [hΩ_open.interior_eq]; exact hy_cl.2⟩
        · exact (hy.2 (hopen_sub ⟨mem_ball_zero_iff.mpr hy_lt, hy_mcl⟩)).elim
    have hdiff_cont : ContinuousOn (f - g) K := (hfcont.sub hgcont).mono hK_sub
    have hdiff_cd : ∀ ⦃y⦄, y ∈ interior K → ContDiffAt ℝ 2 (f - g) y := fun y hy ↦
      (hf y (hint_K hy)).1.sub (hg y (hint_K hy)).1
    have hdiff_lap : ∀ ⦃y⦄, y ∈ interior K → Δ (f - g) y = 0 := fun y hy ↦
      ((hf y (hint_K hy)).sub (hg y (hint_K hy))).2.eq_of_nhds
    have hbdry_K : ∀ ⦃y⦄, y ∈ frontier K → |f y - g y| ≤ ε := fun y hy ↦ by
      rcases hfr_K hy with hyo | hys
      · simp [hbdry hyo, hε.le]
      · have hy_not : y ∉ C_k := fun hmem ↦ by
          have := mem_ball_zero_iff.mp (hR₁ hmem)
          rw [mem_sphere_zero_iff_norm.mp hys] at this
          linarith
        have := (hCk hy_not).le
        simpa [dist_zero_right, Real.norm_eq_abs] using this
    have hle := TauCeti.le_of_laplacian_nonneg_le_frontier hK_comp hdiff_cont hdiff_cd
      (fun y hy ↦ (hdiff_lap hy).ge) (m := ε) (fun y hy ↦ (abs_le.mp (hbdry_K hy)).2) hxK
    have hge := TauCeti.ge_of_laplacian_nonpos_ge_frontier hK_comp hdiff_cont hdiff_cd
      (fun y hy ↦ (hdiff_lap hy).le) (m := -ε) (fun y hy ↦ (abs_le.mp (hbdry_K hy)).1) hxK
    have habs_le : |f x - g x| ≤ ε := abs_le.mpr ⟨hge, hle⟩
    dsimp only [ε] at habs_le
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

theorem eqOn_exterior_of_harmonicOnNhd_isHarmonicAtInfinity {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hfcont : ContinuousOn f Ωᶜ)
    (hgcont : ContinuousOn g Ωᶜ) (hf : HarmonicOnNhd f (closure Ω)ᶜ)
    (hg : HarmonicOnNhd g (closure Ω)ᶜ) (hf_inf : IsHarmonicAtInfinity f)
    (hg_inf : IsHarmonicAtInfinity g) (hbdry : EqOn f g (frontier Ω)) :
    EqOn f g Ωᶜ :=
  eqOn_exterior_of_harmonicOnNhd_tendsto_zero (by omega : 0 < n) hΩ_open hΩ_bdd hfcont hgcont
    hf hg (hf_inf.tendsto_zero hn) (hg_inf.tendsto_zero hn) hbdry

end DirichletUniqueness

section Witnesses

/-- Unconditional explicit ball computation under standard Lean axioms: for `n ≥ 3` and `R > 0`,
`w_{B(0, R)}[c](0) = c` and `v_{B(0, R)}[c](0) = -c * R / (n - 2)`. -/
theorem layerPotentials_ball_zero_eval {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    doubleLayerPotential (by omega : 0 < n) (ball (0 : EuclideanSpace ℝ (Fin n)) R)
        (fun _ ↦ c) 0 = c ∧
      singleLayerPotential (ball (0 : EuclideanSpace ℝ (Fin n)) R) (fun _ ↦ c) 0 =
        -c * R / ((n : ℝ) - 2) := by
  have hn_pos : 0 < n := by omega
  have hn2 : n ≠ 2 := by omega
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hs_meas : TauCeti.PDE.euclideanSurfaceMeasure
      (ball (0 : EuclideanSpace ℝ (Fin n)) R) univ =
      ENNReal.ofReal ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        R ^ (n - 1)) := by
    have hs := TauCeti.euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin n)) hR
    rw [hfin] at hs
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, Measure.restrict_apply_univ,
      frontier_ball _ hR.ne', hs]
    have hvol_ne : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
      measure_ball_ne_top
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (TauCeti.volume_real_unitBall_pos n).le),
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_pow hR.le,
      Measure.real_def, ENNReal.ofReal_toReal hvol_ne]
    simp
  have hreal_meas : (TauCeti.PDE.euclideanSurfaceMeasure
      (ball (0 : EuclideanSpace ℝ (Fin n)) R)).real univ =
      (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * R ^ (n - 1) := by
    rw [Measure.real_def, hs_meas, ENNReal.toReal_ofReal (by positivity)]
  have h_isC1 := TauCeti.PDE.isC1Domain_ball hn_pos (0 : EuclideanSpace ℝ (Fin n)) hR
  constructor
  · rw [doubleLayerPotential_def]
    have h_ae : (fun y : EuclideanSpace ℝ (Fin n) ↦
          fderiv ℝ (laplaceFundamentalSolution n) (0 - y)
            (TauCeti.PDE.c1OutwardNormal hn_pos (ball 0 R) y) * c) =ᵐ[
          TauCeti.PDE.euclideanSurfaceMeasure (ball 0 R)]
        fun _ ↦ -((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          R ^ (n - 1))⁻¹ * c := by
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      filter_upwards with y hy
      have hy_s : ‖y‖ = R := by
        rw [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at hy; exact hy
      have hnorm_y : TauCeti.PDE.c1OutwardNormal hn_pos (ball 0 R) y = R⁻¹ • y := by
        rw [TauCeti.PDE.c1OutwardNormal_ball hn_pos 0 hR hy, sub_zero]
      rw [zero_sub, fderiv_laplaceFundamentalSolution_neg hn2, neg_apply,
        fderiv_laplaceFundamentalSolution_apply hn2, hnorm_y, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hy_s]
      have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
        simpa using (Nat.cast_sub (by omega : 1 ≤ n)).symm
      have hpow : R ^ (-(n : ℝ)) * (R⁻¹ * R ^ 2) = (R ^ (n - 1))⁻¹ := by
        calc
          R ^ (-(n : ℝ)) * (R⁻¹ * R ^ 2)
            = R ^ (-(n : ℝ)) * (R ^ (-1 : ℝ) * R ^ (2 : ℝ)) := by
                rw [Real.rpow_neg_one]; norm_cast
          _ = R ^ (-(n : ℝ) + (-1 + 2)) := by
                rw [← Real.rpow_add hR, ← Real.rpow_add hR]
          _ = (R ^ (n - 1))⁻¹ := by
                rw [← Real.rpow_natCast R (n - 1), ← hsub, ← Real.rpow_neg hR.le]
                congr 1; ring
      rw [mul_assoc, hpow]
      have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        TauCeti.volume_real_unitBall_pos n
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hRp_ne : R ^ (n - 1) ≠ 0 := (pow_pos hR _).ne'
      field_simp [hn_ne, hvol_pos.ne', hRp_ne]
    rw [integral_congr_ae h_ae, integral_const, smul_eq_mul, hreal_meas]
    have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.volume_real_unitBall_pos n
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hRp_ne : R ^ (n - 1) ≠ 0 := (pow_pos hR _).ne'
    field_simp [hn_ne, hvol_pos.ne', hRp_ne]
  · rw [singleLayerPotential_def]
    have h_ae : (fun y : EuclideanSpace ℝ (Fin n) ↦
          laplaceFundamentalSolution n (0 - y) * c) =ᵐ[
          TauCeti.PDE.euclideanSurfaceMeasure (ball 0 R)]
        fun _ ↦ (-((n : ℝ) * ((n : ℝ) - 2) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ * R ^ (2 - (n : ℝ))) * c := by
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      filter_upwards with y hy
      have hy_s : ‖y‖ = R := by
        rw [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at hy; exact hy
      rw [zero_sub, laplaceFundamentalSolution_def, TauCeti.newtonianKernel_def, norm_neg, hy_s]
      ring
    rw [integral_congr_ae h_ae, integral_const, smul_eq_mul, hreal_meas]
    have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.volume_real_unitBall_pos n
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hpow : R ^ (n - 1) * R ^ (2 - (n : ℝ)) = R := by
      have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
        simpa using (Nat.cast_sub (by omega : 1 ≤ n)).symm
      rw [← Real.rpow_natCast R (n - 1), ← hsub, ← Real.rpow_add hR,
        show (n : ℝ) - 1 + (2 - (n : ℝ)) = 1 by ring, Real.rpow_one]
    calc
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * R ^ (n - 1)) *
          ((-((n : ℝ) * ((n : ℝ) - 2) *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
              R ^ (2 - (n : ℝ))) * c)
        = -c * (R ^ (n - 1) * R ^ (2 - (n : ℝ))) *
            (((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
              ((n : ℝ) * ((n : ℝ) - 2) *
                volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) := by ring
      _ = -c * R / ((n : ℝ) - 2) := by
          rw [hpow]
          field_simp [hn_ne, hn2_ne, hvol_pos.ne']

/-- Hypothesis-sharpness counterexample for exterior Dirichlet uniqueness: dropping the decay
condition at infinity allows a nonzero harmonic function on `(closure (ball 0 1))ᶜ ⊆ ℝ³`
that is continuous up to the boundary and vanishes identically on `frontier (ball 0 1)`. -/
theorem exists_exterior_harmonic_vanishing_frontier_nonzero :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 - ‖x‖⁻¹
    ContinuousOn u Bᶜ ∧ HarmonicOnNhd u (closure B)ᶜ ∧ EqOn u 0 (frontier B) ∧
      ∃ x ∈ (closure B)ᶜ, u x ≠ 0 := by
  intro B u
  have hne_c : ∀ x ∈ Bᶜ, x ≠ (0 : EuclideanSpace ℝ (Fin 3)) := fun x hx h0 ↦ by
    rw [h0] at hx; exact hx (mem_ball_self one_pos)
  have hnorm_c : ∀ x ∈ Bᶜ, ‖x‖ ≠ 0 := fun x hx ↦ norm_ne_zero_iff.mpr (hne_c x hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (continuousAt_const.sub (continuous_norm.continuousAt.inv₀
      (hnorm_c x hx))).continuousWithinAt
  · intro x hx
    have hx_c : x ∉ B := fun h ↦ hx (subset_closure h)
    have h_eq : u = fun z ↦ 1 + (4 * Real.pi) * laplaceFundamentalSolution 3 z := by
      ext z
      dsimp only [u]
      rw [laplaceFundamentalSolution_three]
      by_cases hz : ‖z‖ = 0
      · simp [hz]
      · field_simp [Real.pi_ne_zero, hz]; ring
    rw [h_eq]
    exact (harmonicAt_const 1).add
      ((harmonicAt_laplaceFundamentalSolution 3 (hne_c x hx_c)).const_smul)
  · intro x hx
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
    simp [u, hx]
  · refine ⟨EuclideanSpace.single 0 2, ?_, ?_⟩
    · rw [closure_ball _ one_ne_zero, mem_compl_iff, mem_closedBall_zero_iff]
      simp [PiLp.norm_single]
    · simp [u, PiLp.norm_single]; norm_num

end Witnesses

end HolderPotential

end
