module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smooth Neumann Domains, Anisotropic Parabolic--Elliptic Schauder Spaces, and Classical Problems

Foundational domain, function-space, and classical solution predicates for parabolic--elliptic
Neumann Schauder theory on bounded $C^{2,\theta}$ Euclidean domains, built directly on
`MeasureTheory.GaussGreenBundle`, `MeasureTheory.HasCkHolderBoundary`,
`TauCeti.ParabolicSpaceTime`, Mathlib's `gradient`, and `InnerProductSpace.laplacian`.

## Main declarations

* `TauCeti.PDE.IsSmoothNeumannDomain`, `TauCeti.PDE.IsSmoothNeumannDomain.mono_exponent`:
  bounded $C^{2,\theta}$ Gauss--Green Neumann domains ($n \ge 2$, $\theta \in (0, 1)$),
  projection API, and Hölder exponent monotonicity.
* `TauCeti.PDE.spatialC0ENorm`, `TauCeti.PDE.spatialC0Norm`, `TauCeti.PDE.spatialHolderENorm`,
  `TauCeti.PDE.spatialHolderNorm`, `TauCeti.PDE.MemSpatialHolder`,
  `TauCeti.PDE.spatialSecondPartial`, `TauCeti.PDE.spatialC2HolderENorm`,
  `TauCeti.PDE.spatialC2HolderNorm`, `TauCeti.PDE.MemSpatialC2Holder`: spatial
  $C^0(\overline{\Omega})$, $C^\theta(\overline{\Omega})$, and $C^{2,\theta}(\overline{\Omega})$
  norms and spaces.
* `TauCeti.PDE.gradient_apply_eq_fderiv`, `TauCeti.PDE.contDiff_gradient`,
  `TauCeti.PDE.fderivDivergence_gradient_eq_laplacian`, `TauCeti.PDE.fderivDivergence_smul_eq`:
  coordinate gradient, smoothness of `gradient`, and Euclidean divergence--Laplacian identities.
* `TauCeti.PDE.parabolicCylinder`, `TauCeti.PDE.closure_parabolicCylinder_eq`,
  `TauCeti.PDE.mem_closure_parabolicCylinder_iff`, `TauCeti.PDE.parabolicHolderENorm`,
  `TauCeti.PDE.parabolicHolderNorm`, `TauCeti.PDE.MemParabolicHolder`,
  `TauCeti.PDE.parabolicSpatialGrad`, `TauCeti.PDE.parabolicSpatialSecondPartial`,
  `TauCeti.PDE.parabolicTimeDeriv`, `TauCeti.PDE.parabolicGradTimeENorm`,
  `TauCeti.PDE.parabolicC21HolderENorm`, `TauCeti.PDE.parabolicC21HolderNorm`,
  `TauCeti.PDE.MemParabolicC21Holder`, `TauCeti.PDE.MemParabolicInteriorC21Holder`,
  `TauCeti.PDE.MemParametricEllipticC2Holder`: anisotropic parabolic cylinder and Schauder spaces
  on `TauCeti.ParabolicSpaceTime`.
* `TauCeti.PDE.IsClassicalScreenedNeumannSolution`, `TauCeti.PDE.parabolicNeumannOp`,
  `TauCeti.PDE.IsHolderRegularParabolicCoeffs`, `TauCeti.PDE.IsClassicalParabolicNeumannSolution`,
  `TauCeti.PDE.IsClassicalScreenedNeumannSolution.add`,
  `TauCeti.PDE.IsClassicalScreenedNeumannSolution.sub`,
  `TauCeti.PDE.IsClassicalScreenedNeumannSolution.smul`,
  `TauCeti.PDE.IsClassicalParabolicNeumannSolution.add`,
  `TauCeti.PDE.IsClassicalParabolicNeumannSolution.sub`,
  `TauCeti.PDE.IsClassicalParabolicNeumannSolution.smul`: classical elliptic and parabolic
  homogeneous Neumann operators, solution predicates, and linearity.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti ParabolicSpaceTime
open scoped ENNReal Gradient InnerProductSpace Laplacian

namespace TauCeti.PDE

/-! ### Smooth $C^{2,\theta}$ Neumann Domains -/

section SmoothNeumannDomains

variable {n : ℕ}

/-- Bounded Euclidean domain $\Omega \subset \mathbb{R}^n$ ($n \ge 2$) with uniformly
$C^{2,\theta}$ boundary ($\theta \in (0, 1)$) carried by a `GaussGreenBundle` satisfying
`IsGaussGreenBoundaryDomain` with outward unit normal continuous on $\partial\Omega$. -/
def IsSmoothNeumannDomain (θ : ℝ) (D : GaussGreenBundle n) : Prop :=
  2 ≤ n ∧ 0 < θ ∧ θ < 1 ∧ D.interiorSet.Nonempty ∧ Bornology.IsBounded D.interiorSet ∧
    IsGaussGreenBoundaryDomain D.interiorSet D ∧
    ContinuousOn D.outwardNormal D.boundarySet ∧
    ∃ r₀ M : ℝ, HasCkHolderBoundary 2 θ r₀ M D.interiorSet
/-- Definitional unfolding of `IsSmoothNeumannDomain`. -/
theorem isSmoothNeumannDomain_def (θ : ℝ) (D : GaussGreenBundle n) :
    IsSmoothNeumannDomain θ D =
      (2 ≤ n ∧ 0 < θ ∧ θ < 1 ∧ D.interiorSet.Nonempty ∧ Bornology.IsBounded D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContinuousOn D.outwardNormal D.boundarySet ∧
        ∃ r₀ M : ℝ, HasCkHolderBoundary 2 θ r₀ M D.interiorSet) := by rfl

/-- Characterization of `IsSmoothNeumannDomain θ D` in terms of dimension, boundedness,
Gauss–Green structure, boundary continuity of the outward normal, and uniform $C^{2,\theta}$
boundary regularity. -/
@[simp, grind =] theorem isSmoothNeumannDomain_iff {θ : ℝ} {D : GaussGreenBundle n} :
    IsSmoothNeumannDomain θ D ↔
      2 ≤ n ∧ 0 < θ ∧ θ < 1 ∧ D.interiorSet.Nonempty ∧ Bornology.IsBounded D.interiorSet ∧
        IsGaussGreenBoundaryDomain D.interiorSet D ∧
        ContinuousOn D.outwardNormal D.boundarySet ∧
        ∃ r₀ M : ℝ, HasCkHolderBoundary 2 θ r₀ M D.interiorSet := by rfl

/-- Every smooth $C^{2,\theta}$ Neumann domain has ambient dimension $n \ge 2$. -/
theorem IsSmoothNeumannDomain.two_le_dim {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : 2 ≤ n := hD.1

/-- Every smooth $C^{2,\theta}$ Neumann domain has strictly positive Hölder exponent $\theta > 0$.
-/
theorem IsSmoothNeumannDomain.theta_pos {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : 0 < θ := hD.2.1

/-- Every smooth $C^{2,\theta}$ Neumann domain has Hölder exponent $\theta < 1$. -/
theorem IsSmoothNeumannDomain.theta_lt_one {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : θ < 1 := hD.2.2.1

/-- The interior set $\Omega$ of a smooth $C^{2,\theta}$ Neumann domain is nonempty. -/
theorem IsSmoothNeumannDomain.nonempty {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : D.interiorSet.Nonempty := hD.2.2.2.1

/-- The interior set $\Omega$ of a smooth $C^{2,\theta}$ Neumann domain is bounded. -/
theorem IsSmoothNeumannDomain.isBounded {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : Bornology.IsBounded D.interiorSet := hD.2.2.2.2.1

/-- Every smooth $C^{2,\theta}$ Neumann domain satisfies `IsGaussGreenBoundaryDomain`. -/
theorem IsSmoothNeumannDomain.isGaussGreen {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : IsGaussGreenBoundaryDomain D.interiorSet D :=
  hD.2.2.2.2.2.1

/-- The outward unit normal of a smooth $C^{2,\theta}$ Neumann domain is continuous on
$\partial\Omega$. -/
theorem IsSmoothNeumannDomain.continuousOn_outwardNormal {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : ContinuousOn D.outwardNormal D.boundarySet :=
  hD.2.2.2.2.2.2.1

/-- Every smooth $C^{2,\theta}$ Neumann domain admits uniform $C^{2,\theta}$ boundary charts. -/
theorem IsSmoothNeumannDomain.hasCkHolderBoundary {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary 2 θ r₀ M D.interiorSet := hD.2.2.2.2.2.2.2

/-- The interior set $\Omega$ of a smooth $C^{2,\theta}$ Neumann domain is open in
$\mathbb{R}^n$. -/
theorem IsSmoothNeumannDomain.isOpen {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : IsOpen D.interiorSet := by
  obtain ⟨_, _, hck⟩ := hD.hasCkHolderBoundary; exact hck.isOpen

/-- The boundary set of a smooth $C^{2,\theta}$ Neumann domain equals the topological frontier. -/
theorem IsSmoothNeumannDomain.boundarySet_eq {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : D.boundarySet = frontier D.interiorSet :=
  (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.1

/-- The interior measure of a smooth $C^{2,\theta}$ Neumann domain equals Lebesgue volume. -/
theorem IsSmoothNeumannDomain.interiorMeasure_eq {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : D.interiorMeasure = volume :=
  (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.1

/-- The outward normal of a smooth $C^{2,\theta}$ Neumann domain has unit Euclidean norm on
$\partial\Omega$. -/
theorem IsSmoothNeumannDomain.norm_outwardNormal_eq_one {θ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) : ∀ x ∈ D.boundarySet, ‖D.outwardNormal x‖ = 1 := by
  intro x hx; rw [hD.boundarySet_eq] at hx
  exact (isGaussGreenBoundaryDomain_iff.mp hD.isGaussGreen).2.2.2.2.2.2.1 x hx

private lemma inter_subset_eq_of_eq {α : Type*} {A B B' : Set α} {P : α → Prop}
    (hsub : B' ⊆ B) (h : A ∩ B = {y | y ∈ B ∧ P y}) :
    A ∩ B' = {y | y ∈ B' ∧ P y} := by
  ext y; simp only [mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨ha, hb'⟩ ↦ ⟨hb', ?_⟩, fun ⟨hb', hp⟩ ↦ ⟨?_, hb'⟩⟩
  · have hm : y ∈ A ∩ B := ⟨ha, hsub hb'⟩
    rw [h, mem_ofPred_eq] at hm; exact hm.2
  · have hm : y ∈ {w | w ∈ B ∧ P w} := ⟨hsub hb', hp⟩
    rw [← h, mem_inter_iff] at hm; exact hm.1

/-- Monotonicity of uniformly $C^{k,\gamma}$ boundaries in the Hölder exponent: every uniformly
$C^{k,\gamma}$ boundary with parameters $(r_0, M)$ is also a uniformly $C^{k,\delta}$ boundary
with parameters $(r_0 / 2, 2 M)$ for all $0 \le \delta \le \gamma$. -/
theorem hasCkHolderBoundary_mono_exponent {k : ℕ} {δ γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hδ0 : 0 ≤ δ) (hδγ : δ ≤ γ)
    (hck : HasCkHolderBoundary k γ r₀ M Ω) :
    HasCkHolderBoundary k δ (r₀ / 2) (2 * M) Ω := by
  obtain ⟨hn, hk, _, hγ1, hr₀, hM, hopen, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hδ1 : δ ≤ 1 := hδγ.trans hγ1
  have hcyl_sub : boundaryCylinder n (r₀ / 2) (2 * M) ⊆ boundaryCylinder n r₀ M := by
    intro y hy; rw [mem_boundaryCylinder] at hy ⊢
    exact ⟨hy.1.trans (half_lt_self hr₀), hy.2.trans (by nlinarith)⟩
  refine hasCkHolderBoundary_iff.mpr
    ⟨hn, hk, hδ0, hδ1, half_pos hr₀, by positivity, hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz
  refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans (by linarith),
    fun hδpos a b ↦ ?_, ?_⟩
  · have hγpos : 0 < γ := hδpos.trans_le hδγ
    rcases le_or_gt ‖a - b‖ 1 with hle | hgt
    · rcases eq_or_lt_of_le (norm_nonneg (a - b)) with hzero | hpos
      · have hab : a = b := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
        subst hab; rw [sub_self, norm_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      · calc ‖iteratedFDeriv ℝ k C.profile a - iteratedFDeriv ℝ k C.profile b‖
            ≤ M * ‖a - b‖ ^ γ := hhold hγpos a b
          _ ≤ (2 * M) * ‖a - b‖ ^ δ :=
              mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hpos hle hδγ)
                (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
    · calc ‖iteratedFDeriv ℝ k C.profile a - iteratedFDeriv ℝ k C.profile b‖
          ≤ ‖iteratedFDeriv ℝ k C.profile a‖ + ‖iteratedFDeriv ℝ k C.profile b‖ :=
            norm_sub_le _ _
        _ ≤ M + M := add_le_add (hbd k le_rfl a) (hbd k le_rfl b)
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * ‖a - b‖ ^ δ :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hgt.le hδ0) (by positivity)
  · obtain ⟨h1, h2⟩ := BoundaryGraphChart.matchesCylinder_iff.mp hmatch
    rw [BoundaryGraphChart.matchesCylinder_iff]
    exact ⟨inter_subset_eq_of_eq hcyl_sub h1, inter_subset_eq_of_eq hcyl_sub h2⟩

/-- Monotonicity of `IsSmoothNeumannDomain` in the boundary Hölder exponent: every $C^{2,\theta}$
Neumann domain is also a $C^{2,\delta}$ Neumann domain for all $0 < \delta \le \theta$. -/
theorem IsSmoothNeumannDomain.mono_exponent {δ θ : ℝ} {D : GaussGreenBundle n}
    (hδ : 0 < δ) (hδθ : δ ≤ θ) (hD : IsSmoothNeumannDomain θ D) :
    IsSmoothNeumannDomain δ D := by
  obtain ⟨r₀, M, hck⟩ := hD.hasCkHolderBoundary
  exact ⟨hD.two_le_dim, hδ, hδθ.trans_lt hD.theta_lt_one, hD.nonempty, hD.isBounded,
    hD.isGaussGreen, hD.continuousOn_outwardNormal,
    r₀ / 2, 2 * M, hasCkHolderBoundary_mono_exponent hδ.le hδθ hck⟩

end SmoothNeumannDomains

/-! ### Spatial Hölder and $C^{2,\theta}(\overline{\Omega})$ Schauder Spaces -/

section SpatialSchauderSpaces

variable {n : ℕ}

/-- Extended supremum norm $\|f\|_{C^0(\overline{\Omega})} = \sup_{x \in \overline{\Omega}} |f(x)|$
in $[0, \infty]$ on $\overline{\Omega} \subseteq \mathbb{R}^n$. -/
def spatialC0ENorm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ closure Ω, ENNReal.ofReal |f x|
/-- Definitional unfolding of `spatialC0ENorm`. -/
theorem spatialC0ENorm_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialC0ENorm Ω f = ⨆ x ∈ closure Ω, ENNReal.ofReal |f x| := by rfl

/-- Evaluation formula for `spatialC0ENorm Ω f`. -/
@[simp, grind =] theorem spatialC0ENorm_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialC0ENorm Ω f = ⨆ x ∈ closure Ω, ENNReal.ofReal |f x| := by rfl

/-- Real-valued supremum norm $\|f\|_{C^0(\overline{\Omega})} \in \mathbb{R}$ obtained via
`ENNReal.toReal` of `spatialC0ENorm`. -/
def spatialC0Norm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (spatialC0ENorm Ω f).toReal

/-- Definitional unfolding of `spatialC0Norm`. -/
theorem spatialC0Norm_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialC0Norm Ω f = (spatialC0ENorm Ω f).toReal := by rfl

/-- Evaluation formula for `spatialC0Norm Ω f`. -/
@[simp, grind =] theorem spatialC0Norm_apply (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialC0Norm Ω f = (spatialC0ENorm Ω f).toReal := by rfl

/-- Extended spatial Hölder norm $\|f\|_{C^\theta(\overline{\Omega})} =
\|f\|_{C^0(\overline{\Omega})} + \sup_{x \ne y \in \overline{\Omega}} |f(x) - f(y)| /
\|x - y\|^\theta$ in $[0, \infty]$. -/
def spatialHolderENorm (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  spatialC0ENorm Ω f +
    ⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x}, ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ θ)

/-- Definitional unfolding of `spatialHolderENorm`. -/
theorem spatialHolderENorm_def (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialHolderENorm θ Ω f =
      spatialC0ENorm Ω f +
        ⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x}, ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ θ) := by
  rfl

/-- Evaluation formula for `spatialHolderENorm θ Ω f`. -/
@[simp, grind =] theorem spatialHolderENorm_apply (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialHolderENorm θ Ω f =
      spatialC0ENorm Ω f +
        ⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x}, ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ θ) := by
  rfl

/-- Real-valued spatial Hölder norm $\|f\|_{C^\theta(\overline{\Omega})} \in \mathbb{R}$ obtained
via `ENNReal.toReal` of `spatialHolderENorm`. -/
def spatialHolderNorm (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (spatialHolderENorm θ Ω f).toReal

/-- Definitional unfolding of `spatialHolderNorm`. -/
theorem spatialHolderNorm_def (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialHolderNorm θ Ω f = (spatialHolderENorm θ Ω f).toReal := by rfl

/-- Evaluation formula for `spatialHolderNorm θ Ω f`. -/
@[simp, grind =] theorem spatialHolderNorm_apply (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialHolderNorm θ Ω f = (spatialHolderENorm θ Ω f).toReal := by rfl

/-- Membership predicate for $C^\theta(\overline{\Omega})$ ($\theta \in (0, 1)$): continuous on
$\overline{\Omega}$ with finite `spatialHolderENorm`. -/
def MemSpatialHolder (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ ContinuousOn f (closure Ω) ∧ spatialHolderENorm θ Ω f < ⊤

/-- Definitional unfolding of `MemSpatialHolder`. -/
theorem memSpatialHolder_def (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemSpatialHolder θ Ω f =
      (0 < θ ∧ θ < 1 ∧ ContinuousOn f (closure Ω) ∧ spatialHolderENorm θ Ω f < ⊤) := by rfl

/-- Characterization of `MemSpatialHolder θ Ω f`. -/
@[simp, grind =] theorem memSpatialHolder_iff {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemSpatialHolder θ Ω f ↔
      0 < θ ∧ θ < 1 ∧ ContinuousOn f (closure Ω) ∧ spatialHolderENorm θ Ω f < ⊤ := by rfl

/-- Second-order spatial partial derivative $\partial_{x_i}\partial_{x_j} v(x)$ on $\mathbb{R}^n$
computed via `fderiv` and `gradient`. -/
def spatialSecondPartial (i j : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fun y ↦ gradient v y j) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `spatialSecondPartial`. -/
theorem spatialSecondPartial_def (i j : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialSecondPartial i j v =
      fun x ↦ fderiv ℝ (fun y ↦ gradient v y j) x (EuclideanSpace.single i 1) := by rfl

/-- Pointwise evaluation of `spatialSecondPartial i j v` at `x`. -/
@[simp, grind =] theorem spatialSecondPartial_apply (i j : Fin n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialSecondPartial i j v x =
      fderiv ℝ (fun y ↦ gradient v y j) x (EuclideanSpace.single i 1) := by rfl

/-- Extended $C^{2,\theta}(\overline{\Omega})$ Schauder norm $\|v\|_{C^\theta(\overline{\Omega})} +
\sum_i \|\partial_{x_i} v\|_{C^\theta(\overline{\Omega})} + \sum_{i,j}
\|\partial_{x_i}\partial_{x_j} v\|_{C^\theta(\overline{\Omega})}$ in $[0, \infty]$. -/
def spatialC2HolderENorm (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  spatialHolderENorm θ Ω v +
    (∑ i : Fin n, spatialHolderENorm θ Ω (fun x ↦ gradient v x i)) +
    ∑ i : Fin n, ∑ j : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial i j v)

/-- Definitional unfolding of `spatialC2HolderENorm`. -/
theorem spatialC2HolderENorm_def (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialC2HolderENorm θ Ω v =
      spatialHolderENorm θ Ω v +
        (∑ i : Fin n, spatialHolderENorm θ Ω (fun x ↦ gradient v x i)) +
        ∑ i : Fin n, ∑ j : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial i j v) := by rfl

/-- Evaluation formula for `spatialC2HolderENorm θ Ω v`. -/
@[simp, grind =] theorem spatialC2HolderENorm_apply (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialC2HolderENorm θ Ω v =
      spatialHolderENorm θ Ω v +
        (∑ i : Fin n, spatialHolderENorm θ Ω (fun x ↦ gradient v x i)) +
        ∑ i : Fin n, ∑ j : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial i j v) := by rfl

/-- Real-valued $C^{2,\theta}(\overline{\Omega})$ Schauder norm obtained via `ENNReal.toReal` of
`spatialC2HolderENorm`. -/
def spatialC2HolderNorm (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (spatialC2HolderENorm θ Ω v).toReal

/-- Definitional unfolding of `spatialC2HolderNorm`. -/
theorem spatialC2HolderNorm_def (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialC2HolderNorm θ Ω v = (spatialC2HolderENorm θ Ω v).toReal := by rfl

/-- Evaluation formula for `spatialC2HolderNorm θ Ω v`. -/
@[simp, grind =] theorem spatialC2HolderNorm_apply (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    spatialC2HolderNorm θ Ω v = (spatialC2HolderENorm θ Ω v).toReal := by rfl

/-- Membership predicate for $C^{2,\theta}(\overline{\Omega})$: $v \in C^2(\mathbb{R}^n)$ with
finite `spatialC2HolderENorm` on $\overline{\Omega}$. -/
def MemSpatialC2Holder (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ ContDiff ℝ 2 v ∧ spatialC2HolderENorm θ Ω v < ⊤

/-- Definitional unfolding of `MemSpatialC2Holder`. -/
theorem memSpatialC2Holder_def (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemSpatialC2Holder θ Ω v =
      (0 < θ ∧ θ < 1 ∧ ContDiff ℝ 2 v ∧ spatialC2HolderENorm θ Ω v < ⊤) := by rfl

/-- Characterization of `MemSpatialC2Holder θ Ω v`. -/
@[simp, grind =] theorem memSpatialC2Holder_iff {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemSpatialC2Holder θ Ω v ↔
      0 < θ ∧ θ < 1 ∧ ContDiff ℝ 2 v ∧ spatialC2HolderENorm θ Ω v < ⊤ := by rfl

/-- The $i$-th coordinate of `gradient v x` equals the directional Fréchet derivative
`fderiv ℝ v x (EuclideanSpace.single i 1)`. -/
theorem gradient_apply_eq_fderiv (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient v x i = fderiv ℝ v x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

/-- If $v : E \to \mathbb{R}$ is $C^{k+1}$ on a real Hilbert space $E$, then `gradient v` is
$C^k$. -/
theorem contDiff_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : WithTop ℕ∞} {v : E → ℝ} (hv : ContDiff ℝ (k + 1) v) :
    ContDiff ℝ k (gradient v) := by
  have hfun : gradient v = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ v := rfl
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hv.fderiv_right le_rfl)

/-- For every $v \in C^2(\mathbb{R}^n)$, the coordinate divergence of `gradient v` coincides with
the Euclidean Laplacian $\Delta v$. -/
theorem fderivDivergence_gradient_eq_laplacian {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (gradient v) x = Δ v x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [fderivDivergence_apply,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : (fun y ↦ gradient v y j) =
      fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin n) ℝ j) := by
    funext y; rw [EuclideanSpace.basisFun_apply, gradient_apply_eq_fderiv]
  rw [hcoord, EuclideanSpace.basisFun_apply]

/-- Product rule for the Euclidean coordinate divergence: for $\varphi \in C^1(\mathbb{R}^n)$ and
$F \in C^1(\mathbb{R}^n, \mathbb{R}^n)$,
$\mathrm{div}(\varphi F)(x) = \langle \nabla \varphi(x), F(x) \rangle
+ \varphi(x)\,\mathrm{div}\,F(x)$. -/
theorem fderivDivergence_smul_eq {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiff ℝ 1 φ) (hF : ContDiff ℝ 1 F) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      ⟪gradient φ x, F x⟫_ℝ + φ x * fderivDivergence F x := by
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ (φ y • F y) j) x (EuclideanSpace.single j 1) =
        gradient φ x j * F x j +
          φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      (qj.contDiff.comp hF).differentiable one_ne_zero x
    have hfun : (fun y ↦ (φ y • F y) j) = fun y ↦ φ y * F y j := rfl
    rw [hfun, (hφd.hasFDerivAt.fun_mul hFj.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← gradient_apply_eq_fderiv]; ring
  rw [fderivDivergence_apply, fderivDivergence_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]

end SpatialSchauderSpaces

/-! ### Anisotropic Parabolic Cylinder and Schauder Spaces -/

section ParabolicSchauderSpaces

variable {n : ℕ}

/-- Open parabolic space-time cylinder $Q_T = \Omega \times (0, T)$ inside
`ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))`. -/
def parabolicCylinder (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :=
  coordsHomeomorph ⁻¹' (Ω ×ˢ Ioo 0 T)
/-- Definitional unfolding of `parabolicCylinder`. -/
theorem parabolicCylinder_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    parabolicCylinder Ω T = coordsHomeomorph ⁻¹' (Ω ×ˢ Ioo 0 T) := by rfl

/-- Membership characterization for `parabolicCylinder Ω T`. -/
@[simp, grind =] theorem mem_parabolicCylinder_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))} :
    p ∈ parabolicCylinder Ω T ↔ p.space ∈ Ω ∧ p.time ∈ Ioo 0 T := by
  rw [parabolicCylinder_def]; simp

/-- For $T > 0$, the topological closure of $Q_T = \Omega \times (0, T)$ equals
$\overline{\Omega} \times [0, T]$. -/
theorem closure_parabolicCylinder_eq (Ω : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ} (hT : 0 < T) :
    closure (parabolicCylinder Ω T) = coordsHomeomorph ⁻¹' (closure Ω ×ˢ Icc 0 T) := by
  rw [parabolicCylinder_def, ← coordsHomeomorph.preimage_closure,
    closure_prod_eq, closure_Ioo hT.ne]

/-- Membership characterization for $\overline{Q_T} = \overline{\Omega} \times [0, T]$ ($T > 0$).
-/
theorem mem_closure_parabolicCylinder_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) {p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))} :
    p ∈ closure (parabolicCylinder Ω T) ↔ p.space ∈ closure Ω ∧ p.time ∈ Icc 0 T := by
  rw [closure_parabolicCylinder_eq Ω hT]; simp

/-- Extended parabolic Hölder norm $\|u\|_{C^{\delta,\delta/2}(\overline{Q_T})}$ in $[0, \infty]$
with respect to the canonical parabolic metric on `ParabolicSpaceTime`. -/
def parabolicHolderENorm (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : ℝ≥0∞ :=
  (⨆ p ∈ closure (parabolicCylinder Ω T), ENNReal.ofReal |u p|) +
    ⨆ p ∈ closure (parabolicCylinder Ω T),
      ⨆ q ∈ closure (parabolicCylinder Ω T) \ {p}, ENNReal.ofReal (|u p - u q| / dist p q ^ δ)

/-- Definitional unfolding of `parabolicHolderENorm`. -/
theorem parabolicHolderENorm_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicHolderENorm δ Ω T u =
      (⨆ p ∈ closure (parabolicCylinder Ω T), ENNReal.ofReal |u p|) +
        ⨆ p ∈ closure (parabolicCylinder Ω T),
          ⨆ q ∈ closure (parabolicCylinder Ω T) \ {p},
            ENNReal.ofReal (|u p - u q| / dist p q ^ δ) := by rfl

/-- Evaluation formula for `parabolicHolderENorm δ Ω T u`. -/
@[simp, grind =] theorem parabolicHolderENorm_apply (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicHolderENorm δ Ω T u =
      (⨆ p ∈ closure (parabolicCylinder Ω T), ENNReal.ofReal |u p|) +
        ⨆ p ∈ closure (parabolicCylinder Ω T),
          ⨆ q ∈ closure (parabolicCylinder Ω T) \ {p},
            ENNReal.ofReal (|u p - u q| / dist p q ^ δ) := by rfl

/-- Real-valued parabolic Hölder norm $\|u\|_{C^{\delta,\delta/2}(\overline{Q_T})}$ obtained via
`ENNReal.toReal` of `parabolicHolderENorm`. -/
def parabolicHolderNorm (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : ℝ :=
  (parabolicHolderENorm δ Ω T u).toReal

/-- Definitional unfolding of `parabolicHolderNorm`. -/
theorem parabolicHolderNorm_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicHolderNorm δ Ω T u = (parabolicHolderENorm δ Ω T u).toReal := by rfl

/-- Evaluation formula for `parabolicHolderNorm δ Ω T u`. -/
@[simp, grind =] theorem parabolicHolderNorm_apply (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicHolderNorm δ Ω T u = (parabolicHolderENorm δ Ω T u).toReal := by rfl

/-- Membership predicate for $C^{\delta,\delta/2}(\overline{Q_T})$ ($\delta \in (0, 1)$):
continuous on $\overline{Q_T}$ with finite `parabolicHolderENorm`. -/
def MemParabolicHolder (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ ContinuousOn u (closure (parabolicCylinder Ω T)) ∧
    parabolicHolderENorm δ Ω T u < ⊤

/-- Definitional unfolding of `MemParabolicHolder`. -/
theorem memParabolicHolder_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    MemParabolicHolder δ Ω T u =
      (0 < δ ∧ δ < 1 ∧ ContinuousOn u (closure (parabolicCylinder Ω T)) ∧
        parabolicHolderENorm δ Ω T u < ⊤) := by rfl

/-- Characterization of `MemParabolicHolder δ Ω T u`. -/
@[simp, grind =] theorem memParabolicHolder_iff {δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ} :
    MemParabolicHolder δ Ω T u ↔
      0 < δ ∧ δ < 1 ∧ ContinuousOn u (closure (parabolicCylinder Ω T)) ∧
        parabolicHolderENorm δ Ω T u < ⊤ := by rfl

/-- Spatial gradient vector $\nabla_x u(x, t) \in \mathbb{R}^n$ of a space-time function. -/
def parabolicSpatialGrad (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  gradient (fun y ↦ u (ofCoords y p.time)) p.space

/-- Definitional unfolding of `parabolicSpatialGrad`. -/
theorem parabolicSpatialGrad_def (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicSpatialGrad u = fun p ↦ gradient (fun y ↦ u (ofCoords y p.time)) p.space := by rfl

/-- Pointwise evaluation of `parabolicSpatialGrad u` at `p`. -/
@[simp, grind =] theorem parabolicSpatialGrad_apply
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    parabolicSpatialGrad u p = gradient (fun y ↦ u (ofCoords y p.time)) p.space := by rfl

/-- Second-order spatial partial derivative $\partial_{x_i}\partial_{x_j} u(x, t)$ of a space-time
function. -/
def parabolicSpatialSecondPartial (i j : Fin n)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : ℝ :=
  spatialSecondPartial i j (fun y ↦ u (ofCoords y p.time)) p.space

/-- Definitional unfolding of `parabolicSpatialSecondPartial`. -/
theorem parabolicSpatialSecondPartial_def (i j : Fin n)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicSpatialSecondPartial i j u =
      fun p ↦ spatialSecondPartial i j (fun y ↦ u (ofCoords y p.time)) p.space := by rfl

/-- Pointwise evaluation of `parabolicSpatialSecondPartial i j u` at `p`. -/
@[simp, grind =] theorem parabolicSpatialSecondPartial_apply (i j : Fin n)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    parabolicSpatialSecondPartial i j u p =
      spatialSecondPartial i j (fun y ↦ u (ofCoords y p.time)) p.space := by rfl

/-- Time partial derivative $\partial_t u(x, t)$ of a space-time function. -/
def parabolicTimeDeriv (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : ℝ :=
  deriv (fun s ↦ u (ofCoords p.space s)) p.time

/-- Definitional unfolding of `parabolicTimeDeriv`. -/
theorem parabolicTimeDeriv_def (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicTimeDeriv u = fun p ↦ deriv (fun s ↦ u (ofCoords p.space s)) p.time := by rfl

/-- Pointwise evaluation of `parabolicTimeDeriv u` at `p`. -/
@[simp, grind =] theorem parabolicTimeDeriv_apply
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    parabolicTimeDeriv u p = deriv (fun s ↦ u (ofCoords p.space s)) p.time := by rfl

/-- Temporal $(1 + \delta)/2$-Hölder difference-quotient seminorm of $\partial_{x_i} u$ on
$\overline{Q_T}$. -/
def parabolicGradTimeENorm (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (i : Fin n)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ closure Ω, ⨆ t ∈ Icc (0 : ℝ) T, ⨆ s ∈ Icc (0 : ℝ) T \ {t},
    ENNReal.ofReal
      (|parabolicSpatialGrad u (ofCoords x t) i - parabolicSpatialGrad u (ofCoords x s) i| /
        |t - s| ^ ((1 + δ) / 2))

/-- Definitional unfolding of `parabolicGradTimeENorm`. -/
theorem parabolicGradTimeENorm_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (i : Fin n) (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicGradTimeENorm δ Ω T i u =
      ⨆ x ∈ closure Ω, ⨆ t ∈ Icc (0 : ℝ) T, ⨆ s ∈ Icc (0 : ℝ) T \ {t},
        ENNReal.ofReal
          (|parabolicSpatialGrad u (ofCoords x t) i - parabolicSpatialGrad u (ofCoords x s) i| /
            |t - s| ^ ((1 + δ) / 2)) := by rfl

/-- Evaluation formula for `parabolicGradTimeENorm δ Ω T i u`. -/
@[simp, grind =] theorem parabolicGradTimeENorm_apply (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (i : Fin n) (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicGradTimeENorm δ Ω T i u =
      ⨆ x ∈ closure Ω, ⨆ t ∈ Icc (0 : ℝ) T, ⨆ s ∈ Icc (0 : ℝ) T \ {t},
        ENNReal.ofReal
          (|parabolicSpatialGrad u (ofCoords x t) i - parabolicSpatialGrad u (ofCoords x s) i| /
            |t - s| ^ ((1 + δ) / 2)) := by rfl

/-- Extended Ladyženskaja--Solonnikov--Ural'ceva anisotropic Schauder norm
$\|u\|_{C^{2+\delta, 1+\delta/2}(\overline{Q_T})}$ in $[0, \infty]$. -/
def parabolicC21HolderENorm (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : ℝ≥0∞ :=
  parabolicHolderENorm δ Ω T u +
    (∑ i : Fin n,
      (parabolicHolderENorm δ Ω T (fun p ↦ parabolicSpatialGrad u p i) +
        parabolicGradTimeENorm δ Ω T i u)) +
    (∑ i : Fin n, ∑ j : Fin n,
      parabolicHolderENorm δ Ω T (parabolicSpatialSecondPartial i j u)) +
    parabolicHolderENorm δ Ω T (parabolicTimeDeriv u)

/-- Definitional unfolding of `parabolicC21HolderENorm`. -/
theorem parabolicC21HolderENorm_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicC21HolderENorm δ Ω T u =
      parabolicHolderENorm δ Ω T u +
        (∑ i : Fin n,
          (parabolicHolderENorm δ Ω T (fun p ↦ parabolicSpatialGrad u p i) +
            parabolicGradTimeENorm δ Ω T i u)) +
        (∑ i : Fin n, ∑ j : Fin n,
          parabolicHolderENorm δ Ω T (parabolicSpatialSecondPartial i j u)) +
        parabolicHolderENorm δ Ω T (parabolicTimeDeriv u) := by rfl

/-- Evaluation formula for `parabolicC21HolderENorm δ Ω T u`. -/
@[simp, grind =] theorem parabolicC21HolderENorm_apply (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicC21HolderENorm δ Ω T u =
      parabolicHolderENorm δ Ω T u +
        (∑ i : Fin n,
          (parabolicHolderENorm δ Ω T (fun p ↦ parabolicSpatialGrad u p i) +
            parabolicGradTimeENorm δ Ω T i u)) +
        (∑ i : Fin n, ∑ j : Fin n,
          parabolicHolderENorm δ Ω T (parabolicSpatialSecondPartial i j u)) +
        parabolicHolderENorm δ Ω T (parabolicTimeDeriv u) := by rfl

/-- Real-valued anisotropic Schauder norm $\|u\|_{C^{2+\delta, 1+\delta/2}(\overline{Q_T})}$
obtained via `ENNReal.toReal` of `parabolicC21HolderENorm`. -/
def parabolicC21HolderNorm (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : ℝ :=
  (parabolicC21HolderENorm δ Ω T u).toReal

/-- Definitional unfolding of `parabolicC21HolderNorm`. -/
theorem parabolicC21HolderNorm_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicC21HolderNorm δ Ω T u = (parabolicC21HolderENorm δ Ω T u).toReal := by rfl

/-- Evaluation formula for `parabolicC21HolderNorm δ Ω T u`. -/
@[simp, grind =] theorem parabolicC21HolderNorm_apply (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicC21HolderNorm δ Ω T u = (parabolicC21HolderENorm δ Ω T u).toReal := by rfl

/-- Membership predicate for $C^{2+\delta, 1+\delta/2}(\overline{\Omega} \times [0, T])$
($\delta \in (0, 1)$, $T > 0$). -/
def MemParabolicC21Holder (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ 0 < T ∧
    (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (fun x ↦ u (ofCoords x t))) ∧
    (∀ x ∈ closure Ω, ∀ t ∈ Ioc (0 : ℝ) T, DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
    ContinuousOn u (closure (parabolicCylinder Ω T)) ∧
    (∀ i : Fin n,
      ContinuousOn (fun p ↦ parabolicSpatialGrad u p i) (closure (parabolicCylinder Ω T))) ∧
    (∀ i j : Fin n,
      ContinuousOn (parabolicSpatialSecondPartial i j u) (closure (parabolicCylinder Ω T))) ∧
    ContinuousOn (parabolicTimeDeriv u) (closure (parabolicCylinder Ω T)) ∧
    parabolicC21HolderENorm δ Ω T u < ⊤

/-- Definitional unfolding of `MemParabolicC21Holder`. -/
theorem memParabolicC21Holder_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    MemParabolicC21Holder δ Ω T u =
      (0 < δ ∧ δ < 1 ∧ 0 < T ∧
        (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (fun x ↦ u (ofCoords x t))) ∧
        (∀ x ∈ closure Ω, ∀ t ∈ Ioc (0 : ℝ) T, DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
        ContinuousOn u (closure (parabolicCylinder Ω T)) ∧
        (∀ i : Fin n,
          ContinuousOn (fun p ↦ parabolicSpatialGrad u p i) (closure (parabolicCylinder Ω T))) ∧
        (∀ i j : Fin n,
          ContinuousOn (parabolicSpatialSecondPartial i j u) (closure (parabolicCylinder Ω T))) ∧
        ContinuousOn (parabolicTimeDeriv u) (closure (parabolicCylinder Ω T)) ∧
        parabolicC21HolderENorm δ Ω T u < ⊤) := by rfl

/-- Characterization of `MemParabolicC21Holder δ Ω T u`. -/
@[simp, grind =] theorem memParabolicC21Holder_iff {δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ} :
    MemParabolicC21Holder δ Ω T u ↔
      0 < δ ∧ δ < 1 ∧ 0 < T ∧
        (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (fun x ↦ u (ofCoords x t))) ∧
        (∀ x ∈ closure Ω, ∀ t ∈ Ioc (0 : ℝ) T, DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
        ContinuousOn u (closure (parabolicCylinder Ω T)) ∧
        (∀ i : Fin n,
          ContinuousOn (fun p ↦ parabolicSpatialGrad u p i) (closure (parabolicCylinder Ω T))) ∧
        (∀ i j : Fin n,
          ContinuousOn (parabolicSpatialSecondPartial i j u) (closure (parabolicCylinder Ω T))) ∧
        ContinuousOn (parabolicTimeDeriv u) (closure (parabolicCylinder Ω T)) ∧
        parabolicC21HolderENorm δ Ω T u < ⊤ := by rfl

/-- Interior-in-time parabolic Schauder regularity
$u \in C^{2+\delta, 1+\delta/2}(\overline{\Omega} \times (0, T))$: every time shift
$p \mapsto u(\mathrm{timeShift}\,\tau\,p)$ ($\tau \in (0, T)$) lies in
$C^{2+\delta, 1+\delta/2}(\overline{\Omega} \times [0, T - \tau])$. -/
def MemParabolicInteriorC21Holder (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ 0 < T ∧
    ∀ τ ∈ Ioo (0 : ℝ) T, MemParabolicC21Holder δ Ω (T - τ) (fun p ↦ u (timeShift τ p))

/-- Definitional unfolding of `MemParabolicInteriorC21Holder`. -/
theorem memParabolicInteriorC21Holder_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    MemParabolicInteriorC21Holder δ Ω T u =
      (0 < δ ∧ δ < 1 ∧ 0 < T ∧
        ∀ τ ∈ Ioo (0 : ℝ) T,
          MemParabolicC21Holder δ Ω (T - τ) (fun p ↦ u (timeShift τ p))) := by rfl

/-- Characterization of `MemParabolicInteriorC21Holder δ Ω T u`. -/
@[simp, grind =] theorem memParabolicInteriorC21Holder_iff {δ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ} :
    MemParabolicInteriorC21Holder δ Ω T u ↔
      0 < δ ∧ δ < 1 ∧ 0 < T ∧
        ∀ τ ∈ Ioo (0 : ℝ) T,
          MemParabolicC21Holder δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) := by rfl

/-- Space-time parametric elliptic Schauder regularity
$V \in C^{2+\theta, \theta/2}(\overline{Q_T})$: each slice $V(\cdot, t)$ lies in
$C^{2,\theta}(\overline{\Omega})$, while $V$, $\nabla_x V$, and
$\partial_{x_i}\partial_{x_j} V$ belong to $C^{\theta, \theta/2}(\overline{Q_T})$. -/
def MemParametricEllipticC2Holder (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (V : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ 0 < T ∧
    (∀ t ∈ Icc (0 : ℝ) T, MemSpatialC2Holder θ Ω (fun x ↦ V (ofCoords x t))) ∧
    MemParabolicHolder θ Ω T V ∧
    (∀ i : Fin n, MemParabolicHolder θ Ω T (fun p ↦ parabolicSpatialGrad V p i)) ∧
    ∀ i j : Fin n, MemParabolicHolder θ Ω T (parabolicSpatialSecondPartial i j V)

/-- Definitional unfolding of `MemParametricEllipticC2Holder`. -/
theorem memParametricEllipticC2Holder_def (θ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (V : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    MemParametricEllipticC2Holder θ Ω T V =
      (0 < θ ∧ θ < 1 ∧ 0 < T ∧
        (∀ t ∈ Icc (0 : ℝ) T, MemSpatialC2Holder θ Ω (fun x ↦ V (ofCoords x t))) ∧
        MemParabolicHolder θ Ω T V ∧
        (∀ i : Fin n, MemParabolicHolder θ Ω T (fun p ↦ parabolicSpatialGrad V p i)) ∧
        ∀ i j : Fin n, MemParabolicHolder θ Ω T (parabolicSpatialSecondPartial i j V)) := by rfl

/-- Characterization of `MemParametricEllipticC2Holder θ Ω T V`. -/
@[simp, grind =] theorem memParametricEllipticC2Holder_iff {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {V : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ} :
    MemParametricEllipticC2Holder θ Ω T V ↔
      0 < θ ∧ θ < 1 ∧ 0 < T ∧
        (∀ t ∈ Icc (0 : ℝ) T, MemSpatialC2Holder θ Ω (fun x ↦ V (ofCoords x t))) ∧
        MemParabolicHolder θ Ω T V ∧
        (∀ i : Fin n, MemParabolicHolder θ Ω T (fun p ↦ parabolicSpatialGrad V p i)) ∧
        ∀ i j : Fin n, MemParabolicHolder θ Ω T (parabolicSpatialSecondPartial i j V) := by rfl

end ParabolicSchauderSpaces

/-! ### Classical Neumann Operators, Solution Predicates, and Linearity -/

section ClassicalNeumannProblemsAndLinearity

variable {n : ℕ}

/-- Classical solution predicate for the screened homogeneous Neumann elliptic problem
$-\Delta V + \lambda V = g$ in $\Omega$ with $\langle \nabla V, \nu \rangle = 0$ on
$\partial\Omega$. -/
def IsClassicalScreenedNeumannSolution (D : GaussGreenBundle n) (lam : ℝ)
    (g V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧
    (∀ x ∈ D.interiorSet, -Δ V x + lam * V x = g x) ∧
    (∀ x ∈ D.boundarySet, ⟪gradient V x, D.outwardNormal x⟫_ℝ = 0)

/-- Definitional unfolding of `IsClassicalScreenedNeumannSolution`. -/
theorem isClassicalScreenedNeumannSolution_def (D : GaussGreenBundle n) (lam : ℝ)
    (g V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalScreenedNeumannSolution D lam g V =
      (ContDiff ℝ 2 V ∧
        (∀ x ∈ D.interiorSet, -Δ V x + lam * V x = g x) ∧
        (∀ x ∈ D.boundarySet, ⟪gradient V x, D.outwardNormal x⟫_ℝ = 0)) := by rfl

/-- Characterization of `IsClassicalScreenedNeumannSolution D lam g V`. -/
@[simp, grind =] theorem isClassicalScreenedNeumannSolution_iff {D : GaussGreenBundle n} {lam : ℝ}
    {g V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsClassicalScreenedNeumannSolution D lam g V ↔
      ContDiff ℝ 2 V ∧
        (∀ x ∈ D.interiorSet, -Δ V x + lam * V x = g x) ∧
        (∀ x ∈ D.boundarySet, ⟪gradient V x, D.outwardNormal x⟫_ℝ = 0) := by rfl

/-- Second-order linear parabolic Neumann operator
$(\mathcal{P}_{b,c} u)(x, t) = \partial_t u(x, t) - \Delta_x u(x, t) +
\langle b(x, t), \nabla_x u(x, t) \rangle + c(x, t) u(x, t)$. -/
def parabolicNeumannOp
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : ℝ :=
  parabolicTimeDeriv u p - Δ (fun y ↦ u (ofCoords y p.time)) p.space +
    ⟪b p, parabolicSpatialGrad u p⟫_ℝ + c p * u p

/-- Definitional unfolding of `parabolicNeumannOp`. -/
theorem parabolicNeumannOp_def
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    parabolicNeumannOp b c u =
      fun p ↦ parabolicTimeDeriv u p - Δ (fun y ↦ u (ofCoords y p.time)) p.space +
        ⟪b p, parabolicSpatialGrad u p⟫_ℝ + c p * u p := by rfl

/-- Pointwise evaluation of `parabolicNeumannOp b c u` at `p`. -/
@[simp, grind =] theorem parabolicNeumannOp_apply
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    parabolicNeumannOp b c u p =
      parabolicTimeDeriv u p - Δ (fun y ↦ u (ofCoords y p.time)) p.space +
        ⟪b p, parabolicSpatialGrad u p⟫_ℝ + c p * u p := by rfl

/-- Parabolic $C^{\delta,\delta/2}(\overline{Q_T})$ regularity predicate for the drift vector field
$b$ and scalar potential $c$ of `parabolicNeumannOp`. -/
def IsHolderRegularParabolicCoeffs (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  (∀ i : Fin n, MemParabolicHolder δ Ω T (fun p ↦ b p i)) ∧ MemParabolicHolder δ Ω T c

/-- Definitional unfolding of `IsHolderRegularParabolicCoeffs`. -/
theorem isHolderRegularParabolicCoeffs_def (δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsHolderRegularParabolicCoeffs δ Ω T b c =
      ((∀ i : Fin n, MemParabolicHolder δ Ω T (fun p ↦ b p i)) ∧
        MemParabolicHolder δ Ω T c) := by rfl

/-- Characterization of `IsHolderRegularParabolicCoeffs δ Ω T b c`. -/
@[simp, grind =] theorem isHolderRegularParabolicCoeffs_iff {δ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ} :
    IsHolderRegularParabolicCoeffs δ Ω T b c ↔
      (∀ i : Fin n, MemParabolicHolder δ Ω T (fun p ↦ b p i)) ∧
        MemParabolicHolder δ Ω T c := by rfl

/-- Classical solution predicate for the linear parabolic homogeneous Neumann initial-boundary
value problem $\mathcal{P}_{b,c} u = f$ in $\Omega \times (0, T]$,
$\langle \nabla_x u, \nu \rangle = 0$ on $\partial\Omega \times (0, T]$, and $u(\cdot, 0) = u_0$
on $\overline{\Omega}$. -/
def IsClassicalParabolicNeumannSolution (D : GaussGreenBundle n) (T : ℝ)
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  0 < T ∧ ContinuousOn u (closure (parabolicCylinder D.interiorSet T)) ∧
    (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 2 (fun x ↦ u (ofCoords x t))) ∧
    (∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T, DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
    (∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
      parabolicNeumannOp b c u (ofCoords x t) = f (ofCoords x t)) ∧
    (∀ x ∈ D.boundarySet, ∀ t ∈ Ioc (0 : ℝ) T,
      ⟪gradient (fun y ↦ u (ofCoords y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
    ∀ x ∈ closure D.interiorSet, u (ofCoords x 0) = u₀ x

/-- Definitional unfolding of `IsClassicalParabolicNeumannSolution`. -/
theorem isClassicalParabolicNeumannSolution_def (D : GaussGreenBundle n) (T : ℝ)
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    IsClassicalParabolicNeumannSolution D T b c f u₀ u =
      (0 < T ∧ ContinuousOn u (closure (parabolicCylinder D.interiorSet T)) ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 2 (fun x ↦ u (ofCoords x t))) ∧
        (∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
          DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
        (∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
          parabolicNeumannOp b c u (ofCoords x t) = f (ofCoords x t)) ∧
        (∀ x ∈ D.boundarySet, ∀ t ∈ Ioc (0 : ℝ) T,
          ⟪gradient (fun y ↦ u (ofCoords y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
        ∀ x ∈ closure D.interiorSet, u (ofCoords x 0) = u₀ x) := by rfl

/-- Characterization of `IsClassicalParabolicNeumannSolution D T b c f u₀ u`. -/
@[simp, grind =] theorem isClassicalParabolicNeumannSolution_iff {D : GaussGreenBundle n} {T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ} :
    IsClassicalParabolicNeumannSolution D T b c f u₀ u ↔
      0 < T ∧ ContinuousOn u (closure (parabolicCylinder D.interiorSet T)) ∧
        (∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 2 (fun x ↦ u (ofCoords x t))) ∧
        (∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
          DifferentiableAt ℝ (fun s ↦ u (ofCoords x s)) t) ∧
        (∀ x ∈ D.interiorSet, ∀ t ∈ Ioc (0 : ℝ) T,
          parabolicNeumannOp b c u (ofCoords x t) = f (ofCoords x t)) ∧
        (∀ x ∈ D.boundarySet, ∀ t ∈ Ioc (0 : ℝ) T,
          ⟪gradient (fun y ↦ u (ofCoords y t)) x, D.outwardNormal x⟫_ℝ = 0) ∧
        ∀ x ∈ closure D.interiorSet, u (ofCoords x 0) = u₀ x := by rfl

private lemma gradient_fun_add {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    gradient (fun y ↦ φ y + ψ y) x = gradient φ x + gradient ψ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp [map_add, fderiv_fun_add hφ hψ]

private lemma gradient_const_mul (κ : ℝ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    gradient (fun y ↦ κ * φ y) x = κ • gradient φ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  simp [map_smul, fderiv_const_mul hφ]

/-- Sum of two classical screened Neumann solutions solves the screened Neumann problem for the
sum of their sources. -/
theorem IsClassicalScreenedNeumannSolution.add {D : GaussGreenBundle n} {lam : ℝ}
    {g₁ g₂ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsClassicalScreenedNeumannSolution D lam g₁ V₁)
    (h₂ : IsClassicalScreenedNeumannSolution D lam g₂ V₂) :
    IsClassicalScreenedNeumannSolution D lam (fun x ↦ g₁ x + g₂ x) (fun x ↦ V₁ x + V₂ x) := by
  obtain ⟨hV₁, hpde₁, hbc₁⟩ := h₁; obtain ⟨hV₂, hpde₂, hbc₂⟩ := h₂
  have hd₁ : Differentiable ℝ V₁ := hV₁.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ V₂ := hV₂.differentiable (by norm_num)
  refine ⟨hV₁.add hV₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlap : Δ (fun y ↦ V₁ y + V₂ y) x = Δ V₁ x + Δ V₂ x :=
      hV₁.contDiffAt.laplacian_add hV₂.contDiffAt
    dsimp only; rw [hlap, ← hpde₁ x hx, ← hpde₂ x hx]; ring
  · rw [gradient_fun_add (hd₁ x) (hd₂ x), inner_add_left, hbc₁ x hx, hbc₂ x hx, add_zero]

/-- Scalar multiple of a classical screened Neumann solution solves the screened Neumann problem
for the scaled source. -/
theorem IsClassicalScreenedNeumannSolution.smul {D : GaussGreenBundle n} {lam : ℝ}
    {g V : EuclideanSpace ℝ (Fin n) → ℝ} (κ : ℝ)
    (h : IsClassicalScreenedNeumannSolution D lam g V) :
    IsClassicalScreenedNeumannSolution D lam (fun x ↦ κ * g x) (fun x ↦ κ * V x) := by
  obtain ⟨hV, hpde, hbc⟩ := h
  have hd : Differentiable ℝ V := hV.differentiable (by norm_num)
  refine ⟨contDiff_const.mul hV, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlap : Δ (fun y ↦ κ * V y) x = κ * Δ V x :=
      InnerProductSpace.laplacian_smul κ hV.contDiffAt
    dsimp only; rw [hlap, ← hpde x hx]; ring
  · rw [gradient_const_mul κ (hd x), real_inner_smul_left, hbc x hx, mul_zero]

/-- Difference of two classical screened Neumann solutions solves the screened Neumann problem for
the difference of their sources. -/
theorem IsClassicalScreenedNeumannSolution.sub {D : GaussGreenBundle n} {lam : ℝ}
    {g₁ g₂ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : IsClassicalScreenedNeumannSolution D lam g₁ V₁)
    (h₂ : IsClassicalScreenedNeumannSolution D lam g₂ V₂) :
    IsClassicalScreenedNeumannSolution D lam (fun x ↦ g₁ x - g₂ x) (fun x ↦ V₁ x - V₂ x) := by
  have h := h₁.add (h₂.smul (-1))
  have hg : (fun x ↦ g₁ x + -1 * g₂ x) = fun x ↦ g₁ x - g₂ x := funext fun _ ↦ by ring
  have hV : (fun x ↦ V₁ x + -1 * V₂ x) = fun x ↦ V₁ x - V₂ x := funext fun _ ↦ by ring
  rwa [hg, hV] at h

/-- Sum of two classical parabolic Neumann solutions solves the parabolic Neumann problem for the
sum of their sources and initial data. -/
theorem IsClassicalParabolicNeumannSolution.add {D : GaussGreenBundle n} {T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f₁ f₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (h₁ : IsClassicalParabolicNeumannSolution D T b c f₁ u₀₁ u₁)
    (h₂ : IsClassicalParabolicNeumannSolution D T b c f₂ u₀₂ u₂) :
    IsClassicalParabolicNeumannSolution D T b c (fun p ↦ f₁ p + f₂ p)
      (fun x ↦ u₀₁ x + u₀₂ x) (fun p ↦ u₁ p + u₂ p) := by
  obtain ⟨hT, hcont₁, hc2₁, hdiff₁, hpde₁, hbc₁, hic₁⟩ := h₁
  obtain ⟨_, hcont₂, hc2₂, hdiff₂, hpde₂, hbc₂, hic₂⟩ := h₂
  have hd₁ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : Differentiable ℝ (fun y ↦ u₁ (ofCoords y t)) :=
    (hc2₁ t ht).differentiable (by norm_num)
  have hd₂ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : Differentiable ℝ (fun y ↦ u₂ (ofCoords y t)) :=
    (hc2₂ t ht).differentiable (by norm_num)
  refine ⟨hT, hcont₁.add hcont₂, fun t ht ↦ (hc2₁ t ht).add (hc2₂ t ht),
    fun x hx t ht ↦ (hdiff₁ x hx t ht).add (hdiff₂ x hx t ht),
    fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx ↦ ?_⟩
  · have hdt : parabolicTimeDeriv (fun p ↦ u₁ p + u₂ p) (ofCoords x t) =
        parabolicTimeDeriv u₁ (ofCoords x t) + parabolicTimeDeriv u₂ (ofCoords x t) := by
      simp only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      exact ((hdiff₁ x hx t ht).hasDerivAt.add (hdiff₂ x hx t ht).hasDerivAt).deriv
    have hlap : Δ (fun y ↦ u₁ (ofCoords y t) + u₂ (ofCoords y t)) x =
        Δ (fun y ↦ u₁ (ofCoords y t)) x + Δ (fun y ↦ u₂ (ofCoords y t)) x :=
      (hc2₁ t ht).contDiffAt.laplacian_add (hc2₂ t ht).contDiffAt
    have hgrad : parabolicSpatialGrad (fun p ↦ u₁ p + u₂ p) (ofCoords x t) =
        parabolicSpatialGrad u₁ (ofCoords x t) + parabolicSpatialGrad u₂ (ofCoords x t) := by
      simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
        gradient_fun_add (hd₁ t ht x) (hd₂ t ht x)]
    have hp₁ := hpde₁ x hx t ht; have hp₂ := hpde₂ x hx t ht
    rw [parabolicNeumannOp_apply, space_ofCoords, time_ofCoords] at hp₁ hp₂ ⊢
    dsimp only; rw [hdt, hlap, hgrad, inner_add_right]; linarith
  · rw [gradient_fun_add (hd₁ t ht x) (hd₂ t ht x), inner_add_left,
      hbc₁ x hx t ht, hbc₂ x hx t ht, add_zero]
  · dsimp only; rw [hic₁ x hx, hic₂ x hx]

/-- Scalar multiple of a classical parabolic Neumann solution solves the parabolic Neumann problem
for the scaled source and initial datum. -/
theorem IsClassicalParabolicNeumannSolution.smul {D : GaussGreenBundle n} {T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ} (κ : ℝ)
    (h : IsClassicalParabolicNeumannSolution D T b c f u₀ u) :
    IsClassicalParabolicNeumannSolution D T b c (fun p ↦ κ * f p)
      (fun x ↦ κ * u₀ x) (fun p ↦ κ * u p) := by
  obtain ⟨hT, hcont, hc2, hdiff, hpde, hbc, hic⟩ := h
  have hd (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : Differentiable ℝ (fun y ↦ u (ofCoords y t)) :=
    (hc2 t ht).differentiable (by norm_num)
  refine ⟨hT, continuousOn_const.mul hcont, fun t ht ↦ contDiff_const.mul (hc2 t ht),
    fun x hx t ht ↦ (hdiff x hx t ht).const_mul κ,
    fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx ↦ ?_⟩
  · have hdt : parabolicTimeDeriv (fun p ↦ κ * u p) (ofCoords x t) =
        κ * parabolicTimeDeriv u (ofCoords x t) := by
      simp only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      exact ((hdiff x hx t ht).hasDerivAt.const_mul κ).deriv
    have hlap : Δ (fun y ↦ κ * u (ofCoords y t)) x = κ * Δ (fun y ↦ u (ofCoords y t)) x :=
      InnerProductSpace.laplacian_smul κ (hc2 t ht).contDiffAt
    have hgrad : parabolicSpatialGrad (fun p ↦ κ * u p) (ofCoords x t) =
        κ • parabolicSpatialGrad u (ofCoords x t) := by
      simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
        gradient_const_mul κ (hd t ht x)]
    have hp := hpde x hx t ht
    rw [parabolicNeumannOp_apply, space_ofCoords, time_ofCoords] at hp ⊢
    dsimp only; rw [hdt, hlap, hgrad, real_inner_smul_right, ← hp]; ring
  · rw [gradient_const_mul κ (hd t ht x), real_inner_smul_left, hbc x hx t ht, mul_zero]
  · dsimp only; rw [hic x hx]

/-- Difference of two classical parabolic Neumann solutions solves the parabolic Neumann problem
for the difference of their sources and initial data. -/
theorem IsClassicalParabolicNeumannSolution.sub {D : GaussGreenBundle n} {T : ℝ}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f₁ f₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (h₁ : IsClassicalParabolicNeumannSolution D T b c f₁ u₀₁ u₁)
    (h₂ : IsClassicalParabolicNeumannSolution D T b c f₂ u₀₂ u₂) :
    IsClassicalParabolicNeumannSolution D T b c (fun p ↦ f₁ p - f₂ p)
      (fun x ↦ u₀₁ x - u₀₂ x) (fun p ↦ u₁ p - u₂ p) := by
  have h := h₁.add (h₂.smul (-1))
  have hf : (fun p ↦ f₁ p + -1 * f₂ p) = fun p ↦ f₁ p - f₂ p := funext fun _ ↦ by ring
  have hu₀ : (fun x ↦ u₀₁ x + -1 * u₀₂ x) = fun x ↦ u₀₁ x - u₀₂ x := funext fun _ ↦ by ring
  have hu : (fun p ↦ u₁ p + -1 * u₂ p) = fun p ↦ u₁ p - u₂ p := funext fun _ ↦ by ring
  rwa [hf, hu₀, hu] at h

end ClassicalNeumannProblemsAndLinearity

end TauCeti.PDE

end
