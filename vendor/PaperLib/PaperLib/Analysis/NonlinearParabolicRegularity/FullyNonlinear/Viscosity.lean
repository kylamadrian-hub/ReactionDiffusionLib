module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci

import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Nonlinear Ellipticity, Parabolic Viscosity Solutions, and Classical Consistency

Coordinate spatial Hessian matrices `spatialHessianMatrix`, degenerate ellipticity
(`IsDegenerateEllipticOn`), `(λ, Λ)`-Pucci uniform ellipticity (`IsPucciUniformlyEllipticOn`),
backward parabolic touching from above and below (`TouchesParabolicallyFromAbove`,
`TouchesParabolicallyFromBelow`), parabolic viscosity subsolutions, supersolutions, and solutions
(`IsParabolicViscositySubsolutionOn`, `IsParabolicViscositySupersolutionOn`,
`IsParabolicViscositySolutionOn`), uniform-to-degenerate ellipticity, Pucci uniform ellipticity
of `pucciMax` and `pucciMin`, first- and second-order optimality conditions at spatial local
maxima, and full equivalence between parabolic viscosity and classical solutions on open
space-time cylinders.

## Main declarations

* `TauCeti.PDE.IsDegenerateEllipticOn`, `TauCeti.PDE.isDegenerateEllipticOn_def`,
  `TauCeti.PDE.isDegenerateEllipticOn_iff`, `TauCeti.PDE.IsDegenerateEllipticOn.mono`: degenerate
  ellipticity of fully nonlinear second-order operators.
* `TauCeti.PDE.TouchesParabolicallyFromAbove`, `TauCeti.PDE.TouchesParabolicallyFromBelow`:
  backward parabolic touching predicates.
* `TauCeti.PDE.spatialHessianMatrix`, `TauCeti.PDE.spatialHessianMatrix_apply`,
  `TauCeti.PDE.spatialHessianMatrix_isSymm`: coordinate spatial Hessian matrix and Schwarz
  symmetry.
* `TauCeti.PDE.IsPucciUniformlyEllipticOn`, `TauCeti.PDE.IsParabolicViscositySubsolutionOn`,
  `TauCeti.PDE.IsParabolicViscositySupersolutionOn`,
  `TauCeti.PDE.IsParabolicViscositySolutionOn`: Pucci uniform ellipticity and parabolic viscosity
  solution predicates.
* `TauCeti.PDE.IsPucciUniformlyEllipticOn.isDegenerateEllipticOn`,
  `TauCeti.PDE.isPucciUniformlyEllipticOn_pucciMax`,
  `TauCeti.PDE.isPucciUniformlyEllipticOn_pucciMin`: uniform-to-degenerate ellipticity and Pucci
  uniform ellipticity of the extremal operators.
* `TauCeti.PDE.grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub`: spatial first- and
  second-order optimality at a local maximum of `u t₀ - φ t₀`.
* `TauCeti.PDE.isParabolicViscositySubsolutionOn_iff_classical`,
  `TauCeti.PDE.isParabolicViscositySupersolutionOn_iff_classical`,
  `TauCeti.PDE.isParabolicViscositySolutionOn_iff_classical`: classical–viscosity equivalence on
  open space-time cylinders.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set
open scoped Gradient MatrixOrder Topology

/-! ### Coordinate spatial Hessian, nonlinear ellipticity, and parabolic viscosity solutions -/

section DegenerateElliptic

variable {ι : Type*}

/-- Degenerate ellipticity of a fully nonlinear second-order operator on `Q`:
`F t x r p M ≤ F t x r p N` whenever `(t, x) ∈ Q` and `M ≤ N` are symmetric matrices. -/
def IsDegenerateEllipticOn (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ ⦃t x⦄, (t, x) ∈ Q →
    ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
      M.IsSymm → N.IsSymm → M ≤ N → F t x r p M ≤ F t x r p N

/-- Definitional unfolding of `TauCeti.PDE.IsDegenerateEllipticOn`. -/
theorem isDegenerateEllipticOn_def (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ) :
    IsDegenerateEllipticOn Q F =
      (∀ ⦃t x⦄, (t, x) ∈ Q →
        ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
          M.IsSymm → N.IsSymm → M ≤ N → F t x r p M ≤ F t x r p N) := by
  rw [IsDegenerateEllipticOn]

/-- Characterization of `TauCeti.PDE.IsDegenerateEllipticOn` as Loewner monotonicity of `F` in
symmetric matrix arguments over all `(t, x) ∈ Q`. -/
@[grind =]
theorem isDegenerateEllipticOn_iff {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ} :
    IsDegenerateEllipticOn Q F ↔
      ∀ ⦃t x⦄, (t, x) ∈ Q →
        ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
          M.IsSymm → N.IsSymm → M ≤ N → F t x r p M ≤ F t x r p N := by
  rw [isDegenerateEllipticOn_def]

/-- Restricting the space-time domain preserves degenerate ellipticity. -/
theorem IsDegenerateEllipticOn.mono {Q Q' : Set (ℝ × EuclideanSpace ℝ ι)}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    (hF : IsDegenerateEllipticOn Q F) (hsub : Q' ⊆ Q) :
    IsDegenerateEllipticOn Q' F := by
  rw [isDegenerateEllipticOn_iff] at hF ⊢
  exact fun _ _ htx ↦ hF (hsub htx)

end DegenerateElliptic

section ParabolicTouching

variable {ι : Type*} [Fintype ι]

/-- Parabolic touching from above on `I ×ˢ Omega` at `(t₀, x₀)`: `u t₀ x₀ = φ t₀ x₀` and
`u t x ≤ φ t x` in a backward parabolic `δ`-neighborhood
`{(t, x) ∈ I ×ˢ Omega | t ≤ t₀ ∧ |t - t₀| + ‖x - x₀‖ < δ}` with `δ > 0`. -/
def TouchesParabolicallyFromAbove (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (u φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Prop :=
  u t₀ x₀ = φ t₀ x₀ ∧
    ∃ δ > 0, ∀ ⦃t x⦄, t ∈ I → x ∈ Omega → t ≤ t₀ →
      |t - t₀| + ‖x - x₀‖ < δ → u t x ≤ φ t x

/-- Definitional unfolding of `TauCeti.PDE.TouchesParabolicallyFromAbove`. -/
theorem touchesParabolicallyFromAbove_def (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (u φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    TouchesParabolicallyFromAbove I Omega u φ t₀ x₀ =
      (u t₀ x₀ = φ t₀ x₀ ∧
        ∃ δ > 0, ∀ ⦃t x⦄, t ∈ I → x ∈ Omega → t ≤ t₀ →
          |t - t₀| + ‖x - x₀‖ < δ → u t x ≤ φ t x) := by
  rw [TouchesParabolicallyFromAbove]

/-- Characterization of `TauCeti.PDE.TouchesParabolicallyFromAbove` via equality at `(t₀, x₀)`
and the local backward parabolic upper bound `u t x ≤ φ t x`. -/
@[grind =]
theorem touchesParabolicallyFromAbove_iff {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)}
    {u φ : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι} :
    TouchesParabolicallyFromAbove I Omega u φ t₀ x₀ ↔
      u t₀ x₀ = φ t₀ x₀ ∧
        ∃ δ > 0, ∀ ⦃t x⦄, t ∈ I → x ∈ Omega → t ≤ t₀ →
          |t - t₀| + ‖x - x₀‖ < δ → u t x ≤ φ t x := by
  rw [touchesParabolicallyFromAbove_def]

/-- Parabolic touching from below on `I ×ˢ Omega` at `(t₀, x₀)`: `u t₀ x₀ = φ t₀ x₀` and
`φ t x ≤ u t x` in a backward parabolic `δ`-neighborhood
`{(t, x) ∈ I ×ˢ Omega | t ≤ t₀ ∧ |t - t₀| + ‖x - x₀‖ < δ}` with `δ > 0`. -/
def TouchesParabolicallyFromBelow (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (u φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Prop :=
  u t₀ x₀ = φ t₀ x₀ ∧
    ∃ δ > 0, ∀ ⦃t x⦄, t ∈ I → x ∈ Omega → t ≤ t₀ →
      |t - t₀| + ‖x - x₀‖ < δ → φ t x ≤ u t x

/-- Definitional unfolding of `TauCeti.PDE.TouchesParabolicallyFromBelow`. -/
theorem touchesParabolicallyFromBelow_def (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (u φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    TouchesParabolicallyFromBelow I Omega u φ t₀ x₀ =
      (u t₀ x₀ = φ t₀ x₀ ∧
        ∃ δ > 0, ∀ ⦃t x⦄, t ∈ I → x ∈ Omega → t ≤ t₀ →
          |t - t₀| + ‖x - x₀‖ < δ → φ t x ≤ u t x) := by
  rw [TouchesParabolicallyFromBelow]

/-- Characterization of `TauCeti.PDE.TouchesParabolicallyFromBelow` via equality at `(t₀, x₀)`
and the local backward parabolic lower bound `φ t x ≤ u t x`. -/
@[grind =]
theorem touchesParabolicallyFromBelow_iff {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)}
    {u φ : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι} :
    TouchesParabolicallyFromBelow I Omega u φ t₀ x₀ ↔
      u t₀ x₀ = φ t₀ x₀ ∧
        ∃ δ > 0, ∀ ⦃t x⦄, t ∈ I → x ∈ Omega → t ≤ t₀ →
          |t - t₀| + ‖x - x₀‖ < δ → φ t x ≤ u t x := by
  rw [touchesParabolicallyFromBelow_def]

private lemma deriv_le_and_isLocalMax_of_parabolic_le
    {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)} (hI : IsOpen I) (hOmega : IsOpen Omega)
    {f g : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (ht₀ : t₀ ∈ I) (hx₀ : x₀ ∈ Omega)
    (hf_t : DifferentiableAt ℝ (fun s ↦ f s x₀) t₀)
    (hg_t : DifferentiableAt ℝ (fun s ↦ g s x₀) t₀)
    (heq : f t₀ x₀ = g t₀ x₀)
    (hδ : ∃ δ > 0, ∀ ⦃t x⦄, t ∈ I → x ∈ Omega → t ≤ t₀ →
      |t - t₀| + ‖x - x₀‖ < δ → f t x ≤ g t x) :
    IsLocalMax (fun x ↦ f t₀ x - g t₀ x) x₀ ∧
      deriv (fun s ↦ g s x₀) t₀ ≤ deriv (fun s ↦ f s x₀) t₀ := by
  obtain ⟨δ, hδpos, hle⟩ := hδ
  have hloc_x : IsLocalMax (fun x ↦ f t₀ x - g t₀ x) x₀ := by
    filter_upwards [hOmega.mem_nhds hx₀, ball_mem_nhds x₀ hδpos] with x hxO hxB
    simp only [mem_ball, dist_eq_norm] at hxB
    linarith [hle ht₀ hxO le_rfl (by simpa using hxB), heq]
  have hloc_t : IsLocalMaxOn (fun s ↦ f s x₀ - g s x₀) (Iic t₀) t₀ := by
    have hnhds : I ∩ ball t₀ δ ∈ 𝓝 t₀ :=
      Filter.inter_mem (hI.mem_nhds ht₀) (ball_mem_nhds t₀ hδpos)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ⟨htI, htB⟩ htt₀
    simp only [mem_ball, Real.dist_eq] at htB
    linarith [hle htI hx₀ htt₀ (by simpa using htB), heq]
  have hd : HasDerivAt (fun s ↦ f s x₀ - g s x₀)
      (deriv (fun s ↦ f s x₀) t₀ - deriv (fun s ↦ g s x₀) t₀) t₀ :=
    hf_t.hasDerivAt.sub hg_t.hasDerivAt
  exact ⟨hloc_x, by linarith [hloc_t.hasDerivWithinAt_Iic_nonneg hd.hasDerivWithinAt]⟩

end ParabolicTouching

section SpatialHessian

/-- Coordinate spatial Hessian matrix `D²_x φ(t, x)` of a space-time function
`φ : ℝ → EuclideanSpace ℝ ι → ℝ` in the standard orthonormal basis
`EuclideanSpace.single i 1`. -/
def spatialHessianMatrix {ι : Type*} [DecidableEq ι] (φ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (φ t)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `TauCeti.PDE.spatialHessianMatrix` as the matrix of second spatial
Fréchet derivatives along standard basis vectors. -/
theorem spatialHessianMatrix_def {ι : Type*} [DecidableEq ι]
    (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    spatialHessianMatrix φ t x =
      Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ (φ t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [spatialHessianMatrix]

/-- Entry evaluation of `TauCeti.PDE.spatialHessianMatrix` at coordinates `(i, j)`. -/
@[simp, grind =]
theorem spatialHessianMatrix_apply {ι : Type*} [DecidableEq ι]
    (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    spatialHessianMatrix φ t x i j =
      fderiv ℝ (fderiv ℝ (φ t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [spatialHessianMatrix_def, of_apply]

/-- Symmetry of the coordinate spatial Hessian matrix `spatialHessianMatrix φ t x` whenever `φ t`
is `C²` at `x` (Schwarz's theorem). -/
theorem spatialHessianMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {x : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 (φ t) x) :
    (spatialHessianMatrix φ t x).IsSymm := by
  ext i j
  simpa [spatialHessianMatrix_apply] using
    hφ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

end SpatialHessian

section ViscosityDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(λ, Λ)`-uniform ellipticity of a fully nonlinear second-order operator `F` on `Q`:
`0 < λ ≤ Λ` and
`pucciMin lam Lam (M - N) ≤ F t x r p M - F t x r p N ≤ pucciMax lam Lam (M - N)`
for every `(t, x) ∈ Q`, `r : ℝ`, `p : EuclideanSpace ℝ ι`, and symmetric matrices `M, N`. -/
def IsPucciUniformlyEllipticOn (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ)
    (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    ∀ ⦃t x⦄, (t, x) ∈ Q →
      ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
        M.IsSymm → N.IsSymm →
          pucciMin lam Lam (M - N) ≤ F t x r p M - F t x r p N ∧
            F t x r p M - F t x r p N ≤ pucciMax lam Lam (M - N)

/-- Definitional unfolding of `TauCeti.PDE.IsPucciUniformlyEllipticOn`. -/
theorem isPucciUniformlyEllipticOn_def (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ)
    (lam Lam : ℝ) :
    IsPucciUniformlyEllipticOn Q F lam Lam =
      (0 < lam ∧ lam ≤ Lam ∧
        ∀ ⦃t x⦄, (t, x) ∈ Q →
          ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
            M.IsSymm → N.IsSymm →
              pucciMin lam Lam (M - N) ≤ F t x r p M - F t x r p N ∧
                F t x r p M - F t x r p N ≤ pucciMax lam Lam (M - N)) := by
  rw [IsPucciUniformlyEllipticOn]

/-- Characterization of `TauCeti.PDE.IsPucciUniformlyEllipticOn` via positivity `0 < lam ≤ Lam`
and two-sided Pucci extremal bounds on increments of `F` in symmetric matrix arguments over `Q`. -/
@[grind =]
theorem isPucciUniformlyEllipticOn_iff {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    {lam Lam : ℝ} :
    IsPucciUniformlyEllipticOn Q F lam Lam ↔
      0 < lam ∧ lam ≤ Lam ∧
        ∀ ⦃t x⦄, (t, x) ∈ Q →
          ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
            M.IsSymm → N.IsSymm →
              pucciMin lam Lam (M - N) ≤ F t x r p M - F t x r p N ∧
                F t x r p M - F t x r p N ≤ pucciMax lam Lam (M - N) := by
  rw [isPucciUniformlyEllipticOn_def]

/-- Parabolic viscosity subsolution of `∂ₜ u - F(t, x, u, ∇ₓ u, D²ₓ u) = 0` on `I ×ˢ Omega`:
for every `(t₀, x₀) ∈ I ×ˢ Omega` and every test function `φ` differentiable in time at `t₀`
(at `x₀`), `C²` in space at `x₀` (at `t₀`), and touching `u` parabolically from above at
`(t₀, x₀)`, `deriv (φ · x₀) t₀` is at most
`F t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀)`. -/
def IsParabolicViscositySubsolutionOn (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ ⦃t₀ x₀⦄, t₀ ∈ I → x₀ ∈ Omega →
    ∀ ⦃φ : ℝ → EuclideanSpace ℝ ι → ℝ⦄,
      DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ →
      ContDiffAt ℝ 2 (φ t₀) x₀ →
      TouchesParabolicallyFromAbove I Omega u φ t₀ x₀ →
      deriv (fun s ↦ φ s x₀) t₀ ≤
        F t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀)

/-- Definitional unfolding of `TauCeti.PDE.IsParabolicViscositySubsolutionOn`. -/
theorem isParabolicViscositySubsolutionOn_def (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) :
    IsParabolicViscositySubsolutionOn I Omega F u =
      (∀ ⦃t₀ x₀⦄, t₀ ∈ I → x₀ ∈ Omega →
        ∀ ⦃φ : ℝ → EuclideanSpace ℝ ι → ℝ⦄,
          DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ →
          ContDiffAt ℝ 2 (φ t₀) x₀ →
          TouchesParabolicallyFromAbove I Omega u φ t₀ x₀ →
          deriv (fun s ↦ φ s x₀) t₀ ≤
            F t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀)
              (spatialHessianMatrix φ t₀ x₀)) := by
  rw [IsParabolicViscositySubsolutionOn]

/-- Characterization of `TauCeti.PDE.IsParabolicViscositySubsolutionOn` via smooth test functions
touching `u` parabolically from above on `I ×ˢ Omega`. -/
@[grind =]
theorem isParabolicViscositySubsolutionOn_iff {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsParabolicViscositySubsolutionOn I Omega F u ↔
      ∀ ⦃t₀ x₀⦄, t₀ ∈ I → x₀ ∈ Omega →
        ∀ ⦃φ : ℝ → EuclideanSpace ℝ ι → ℝ⦄,
          DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ →
          ContDiffAt ℝ 2 (φ t₀) x₀ →
          TouchesParabolicallyFromAbove I Omega u φ t₀ x₀ →
          deriv (fun s ↦ φ s x₀) t₀ ≤
            F t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀)
              (spatialHessianMatrix φ t₀ x₀) := by
  rw [isParabolicViscositySubsolutionOn_def]

/-- Parabolic viscosity supersolution of `∂ₜ u - F(t, x, u, ∇ₓ u, D²ₓ u) = 0` on
`I ×ˢ Omega`: for every `(t₀, x₀) ∈ I ×ˢ Omega` and every test function `φ` differentiable in
time at `t₀` (at `x₀`), `C²` in space at `x₀` (at `t₀`), and touching `u` parabolically from
below at `(t₀, x₀)`, the PDE operator evaluated on `φ` is at most `deriv (φ · x₀) t₀`. -/
def IsParabolicViscositySupersolutionOn (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ ⦃t₀ x₀⦄, t₀ ∈ I → x₀ ∈ Omega →
    ∀ ⦃φ : ℝ → EuclideanSpace ℝ ι → ℝ⦄,
      DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ →
      ContDiffAt ℝ 2 (φ t₀) x₀ →
      TouchesParabolicallyFromBelow I Omega u φ t₀ x₀ →
      F t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀) ≤
        deriv (fun s ↦ φ s x₀) t₀

/-- Definitional unfolding of `TauCeti.PDE.IsParabolicViscositySupersolutionOn`. -/
theorem isParabolicViscositySupersolutionOn_def (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) :
    IsParabolicViscositySupersolutionOn I Omega F u =
      (∀ ⦃t₀ x₀⦄, t₀ ∈ I → x₀ ∈ Omega →
        ∀ ⦃φ : ℝ → EuclideanSpace ℝ ι → ℝ⦄,
          DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ →
          ContDiffAt ℝ 2 (φ t₀) x₀ →
          TouchesParabolicallyFromBelow I Omega u φ t₀ x₀ →
          F t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀) ≤
            deriv (fun s ↦ φ s x₀) t₀) := by
  rw [IsParabolicViscositySupersolutionOn]

/-- Characterization of `TauCeti.PDE.IsParabolicViscositySupersolutionOn` via smooth test
functions touching `u` parabolically from below on `I ×ˢ Omega`. -/
@[grind =]
theorem isParabolicViscositySupersolutionOn_iff {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsParabolicViscositySupersolutionOn I Omega F u ↔
      ∀ ⦃t₀ x₀⦄, t₀ ∈ I → x₀ ∈ Omega →
        ∀ ⦃φ : ℝ → EuclideanSpace ℝ ι → ℝ⦄,
          DifferentiableAt ℝ (fun s ↦ φ s x₀) t₀ →
          ContDiffAt ℝ 2 (φ t₀) x₀ →
          TouchesParabolicallyFromBelow I Omega u φ t₀ x₀ →
          F t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀) (spatialHessianMatrix φ t₀ x₀) ≤
            deriv (fun s ↦ φ s x₀) t₀ := by
  rw [isParabolicViscositySupersolutionOn_def]

/-- Parabolic viscosity solution of `∂ₜ u - F(t, x, u, ∇ₓ u, D²ₓ u) = 0` on `I ×ˢ Omega`:
simultaneously a parabolic viscosity subsolution and supersolution on `I ×ˢ Omega`. -/
def IsParabolicViscositySolutionOn (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsParabolicViscositySubsolutionOn I Omega F u ∧
    IsParabolicViscositySupersolutionOn I Omega F u

/-- Definitional unfolding of `TauCeti.PDE.IsParabolicViscositySolutionOn` as the conjunction of
viscosity subsolution and supersolution conditions. -/
theorem isParabolicViscositySolutionOn_def (I : Set ℝ) (Omega : Set (EuclideanSpace ℝ ι))
    (F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ ι → ℝ) :
    IsParabolicViscositySolutionOn I Omega F u =
      (IsParabolicViscositySubsolutionOn I Omega F u ∧
        IsParabolicViscositySupersolutionOn I Omega F u) := by
  rw [IsParabolicViscositySolutionOn]

/-- Characterization of `TauCeti.PDE.IsParabolicViscositySolutionOn` as being simultaneously a
parabolic viscosity subsolution and supersolution on `I ×ˢ Omega`. -/
@[simp, grind =]
theorem isParabolicViscositySolutionOn_iff {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsParabolicViscositySolutionOn I Omega F u ↔
      IsParabolicViscositySubsolutionOn I Omega F u ∧
        IsParabolicViscositySupersolutionOn I Omega F u := by
  rw [isParabolicViscositySolutionOn_def]

end ViscosityDefs

/-! ### Uniform-to-degenerate ellipticity and classical–viscosity equivalence -/

section Consistency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every `(λ, Λ)`-uniformly elliptic operator on `Q` is degenerate elliptic on `Q`. -/
theorem IsPucciUniformlyEllipticOn.isDegenerateEllipticOn
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    {lam Lam : ℝ} (hF : IsPucciUniformlyEllipticOn Q F lam Lam) :
    IsDegenerateEllipticOn Q F := by
  obtain ⟨hlam0, hlam, hbounds⟩ := isPucciUniformlyEllipticOn_iff.mp hF
  rw [isDegenerateEllipticOn_iff]
  intro t x htx r p M N hMsymm hNsymm hMN
  have hNM_nonneg : 0 ≤ N - M := by rwa [Matrix.nonneg_iff_posSemidef, ← Matrix.le_iff]
  have hmin := mul_trace_le_pucciMin_and_nonneg_of_nonneg hlam0.le hlam hNM_nonneg
  have hp := (hbounds htx r p hNsymm hMsymm).1
  linarith [hmin.1, hmin.2]

/-- For `0 < λ ≤ Λ`, the pure maximal Pucci operator `(t, x, r, p, M) ↦ pucciMax lam Lam M` is
`(λ, Λ)`-uniformly elliptic on the whole space-time `Set.univ`. -/
theorem isPucciUniformlyEllipticOn_pucciMax {lam Lam : ℝ} (hlam0 : 0 < lam) (hlam : lam ≤ Lam) :
    IsPucciUniformlyEllipticOn (univ : Set (ℝ × EuclideanSpace ℝ ι))
      (fun _ _ _ _ M ↦ pucciMax lam Lam M) lam Lam := by
  rw [isPucciUniformlyEllipticOn_iff]
  exact ⟨hlam0, hlam, fun _ _ _ _ _ M N _ _ ↦
    ⟨pucciMin_sub_le_pucciMax_sub_pucciMax hlam M N,
      pucciMax_sub_pucciMax_le_pucciMax_sub hlam M N⟩⟩

/-- For `0 < λ ≤ Λ`, the pure minimal Pucci operator `(t, x, r, p, M) ↦ pucciMin lam Lam M` is
`(λ, Λ)`-uniformly elliptic on the whole space-time `Set.univ`. -/
theorem isPucciUniformlyEllipticOn_pucciMin {lam Lam : ℝ} (hlam0 : 0 < lam) (hlam : lam ≤ Lam) :
    IsPucciUniformlyEllipticOn (univ : Set (ℝ × EuclideanSpace ℝ ι))
      (fun _ _ _ _ M ↦ pucciMin lam Lam M) lam Lam := by
  rw [isPucciUniformlyEllipticOn_iff]
  exact ⟨hlam0, hlam, fun _ _ _ _ _ M N _ _ ↦
    ⟨pucciMin_sub_le_pucciMin_sub_pucciMin hlam M N,
      pucciMin_sub_pucciMin_le_pucciMax_sub hlam M N⟩⟩

/-- First- and second-order spatial optimality at a local maximum: if `u t₀` and `φ t₀` are `C²`
at `x₀` and `x ↦ u t₀ x - φ t₀ x` attains a local maximum at `x₀`, then
`∇ (u t₀) x₀ = ∇ (φ t₀) x₀` and `spatialHessianMatrix u t₀ x₀ ≤ spatialHessianMatrix φ t₀ x₀` in
the Loewner order. -/
theorem grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub
    {u φ : ℝ → EuclideanSpace ℝ ι → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hu : ContDiffAt ℝ 2 (u t₀) x₀) (hφ : ContDiffAt ℝ 2 (φ t₀) x₀)
    (hmax : IsLocalMax (fun x ↦ u t₀ x - φ t₀ x) x₀) :
    ∇ (u t₀) x₀ = ∇ (φ t₀) x₀ ∧
      spatialHessianMatrix u t₀ x₀ ≤ spatialHessianMatrix φ t₀ x₀ := by
  have hsub : ContDiffAt ℝ 2 (u t₀ - φ t₀) x₀ := hu.sub hφ
  have hud : DifferentiableAt ℝ (u t₀) x₀ := hu.differentiableAt (by norm_num)
  have hφd : DifferentiableAt ℝ (φ t₀) x₀ := hφ.differentiableAt (by norm_num)
  have hgrad : ∇ (u t₀) x₀ = ∇ (φ t₀) x₀ := by
    have hf0 : fderiv ℝ (u t₀ - φ t₀) x₀ = 0 := hmax.fderiv_eq_zero
    rw [fderiv_sub hud hφd, sub_eq_zero] at hf0
    simp only [gradient, hf0]
  refine ⟨hgrad, ?_⟩
  rw [Matrix.le_iff]
  have hneg := posSemidef_neg_fderiv_fderiv hsub
    (TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax
      ((hsub.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)) hmax)
  have h2 : fderiv ℝ (fderiv ℝ (u t₀ - φ t₀)) x₀ =
      fderiv ℝ (fderiv ℝ (u t₀)) x₀ - fderiv ℝ (fderiv ℝ (φ t₀)) x₀ := by
    ext v w
    simpa [iteratedFDeriv_two_apply] using
      congrArg (· ![v, w]) (iteratedFDeriv_sub_apply hu hφ)
  convert hneg using 1
  ext i j
  simp [spatialHessianMatrix_apply, h2]

/-- Classical–viscosity equivalence for subsolutions on open `I ×ˢ Omega`: under degenerate
ellipticity of `F` on `I ×ˢ Omega`, a function `u` differentiable in time and `C²` in space on
`I ×ˢ Omega` is a parabolic viscosity subsolution if and only if it satisfies the pointwise
subsolution inequality everywhere on `I ×ˢ Omega`. -/
theorem isParabolicViscositySubsolutionOn_iff_classical
    {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)} (hI : IsOpen I) (hOmega : IsOpen Omega)
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    (hF : IsDegenerateEllipticOn (I ×ˢ Omega) F)
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_t : ∀ t₀ ∈ I, ∀ x₀ ∈ Omega, DifferentiableAt ℝ (fun s ↦ u s x₀) t₀)
    (hu_x : ∀ t₀ ∈ I, ∀ x₀ ∈ Omega, ContDiffAt ℝ 2 (u t₀) x₀) :
    IsParabolicViscositySubsolutionOn I Omega F u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Omega,
        deriv (fun s ↦ u s x₀) t₀ ≤
          F t₀ x₀ (u t₀ x₀) (∇ (u t₀) x₀) (spatialHessianMatrix u t₀ x₀) := by
  rw [isParabolicViscositySubsolutionOn_iff]
  rw [isDegenerateEllipticOn_iff] at hF
  refine ⟨fun hvisc t₀ ht₀ x₀ hx₀ ↦ ?_,
    fun hclass t₀ x₀ ht₀ hx₀ φ hφ_t hφ_x htouch ↦ ?_⟩
  · refine hvisc ht₀ hx₀ (hu_t t₀ ht₀ x₀ hx₀) (hu_x t₀ ht₀ x₀ hx₀) ?_
    rw [touchesParabolicallyFromAbove_iff]
    exact ⟨rfl, 1, zero_lt_one, fun _ _ _ _ _ _ ↦ le_rfl⟩
  · obtain ⟨heq, hδ⟩ := touchesParabolicallyFromAbove_iff.mp htouch
    obtain ⟨hloc_x, hdt⟩ := deriv_le_and_isLocalMax_of_parabolic_le hI hOmega ht₀ hx₀
      (hu_t t₀ ht₀ x₀ hx₀) hφ_t heq hδ
    have hux₀ := hu_x t₀ ht₀ x₀ hx₀
    obtain ⟨hgrad, hhess⟩ :=
      grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub hux₀ hφ_x hloc_x
    have hell := hF ⟨ht₀, hx₀⟩ (u t₀ x₀) (∇ (φ t₀) x₀)
      (spatialHessianMatrix_isSymm hux₀) (spatialHessianMatrix_isSymm hφ_x) hhess
    have hpde := hclass t₀ ht₀ x₀ hx₀
    rw [hgrad] at hpde
    exact hdt.trans (hpde.trans hell)

/-- Classical–viscosity equivalence for supersolutions on open `I ×ˢ Omega`: under degenerate
ellipticity of `F` on `I ×ˢ Omega`, a function `u` differentiable in time and `C²` in space on
`I ×ˢ Omega` is a parabolic viscosity supersolution if and only if it satisfies the pointwise
supersolution inequality everywhere on `I ×ˢ Omega`. -/
theorem isParabolicViscositySupersolutionOn_iff_classical
    {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)} (hI : IsOpen I) (hOmega : IsOpen Omega)
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    (hF : IsDegenerateEllipticOn (I ×ˢ Omega) F)
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_t : ∀ t₀ ∈ I, ∀ x₀ ∈ Omega, DifferentiableAt ℝ (fun s ↦ u s x₀) t₀)
    (hu_x : ∀ t₀ ∈ I, ∀ x₀ ∈ Omega, ContDiffAt ℝ 2 (u t₀) x₀) :
    IsParabolicViscositySupersolutionOn I Omega F u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Omega,
        F t₀ x₀ (u t₀ x₀) (∇ (u t₀) x₀) (spatialHessianMatrix u t₀ x₀) ≤
          deriv (fun s ↦ u s x₀) t₀ := by
  rw [isParabolicViscositySupersolutionOn_iff]
  rw [isDegenerateEllipticOn_iff] at hF
  refine ⟨fun hvisc t₀ ht₀ x₀ hx₀ ↦ ?_,
    fun hclass t₀ x₀ ht₀ hx₀ φ hφ_t hφ_x htouch ↦ ?_⟩
  · refine hvisc ht₀ hx₀ (hu_t t₀ ht₀ x₀ hx₀) (hu_x t₀ ht₀ x₀ hx₀) ?_
    rw [touchesParabolicallyFromBelow_iff]
    exact ⟨rfl, 1, zero_lt_one, fun _ _ _ _ _ _ ↦ le_rfl⟩
  · obtain ⟨heq, hδ⟩ := touchesParabolicallyFromBelow_iff.mp htouch
    obtain ⟨hloc_x, hdt⟩ := deriv_le_and_isLocalMax_of_parabolic_le hI hOmega ht₀ hx₀
      hφ_t (hu_t t₀ ht₀ x₀ hx₀) heq.symm hδ
    have hux₀ := hu_x t₀ ht₀ x₀ hx₀
    obtain ⟨hgrad, hhess⟩ :=
      grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub hφ_x hux₀ hloc_x
    have hell := hF ⟨ht₀, hx₀⟩ (u t₀ x₀) (∇ (u t₀) x₀)
      (spatialHessianMatrix_isSymm hφ_x) (spatialHessianMatrix_isSymm hux₀) hhess
    have hpde := hclass t₀ ht₀ x₀ hx₀
    rw [hgrad]
    exact (hell.trans hpde).trans hdt

/-- Classical–viscosity equivalence for solutions on open `I ×ˢ Omega`: under degenerate
ellipticity of `F` on `I ×ˢ Omega`, a function `u` differentiable in time and `C²` in space on
`I ×ˢ Omega` is a parabolic viscosity solution if and only if
`deriv (u · x₀) t₀ = F t₀ x₀ (u t₀ x₀) (∇ (u t₀) x₀) (spatialHessianMatrix u t₀ x₀)`
everywhere on `I ×ˢ Omega`. -/
theorem isParabolicViscositySolutionOn_iff_classical
    {I : Set ℝ} {Omega : Set (EuclideanSpace ℝ ι)} (hI : IsOpen I) (hOmega : IsOpen Omega)
    {F : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι →
      Matrix ι ι ℝ → ℝ}
    (hF : IsDegenerateEllipticOn (I ×ˢ Omega) F)
    {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hu_t : ∀ t₀ ∈ I, ∀ x₀ ∈ Omega, DifferentiableAt ℝ (fun s ↦ u s x₀) t₀)
    (hu_x : ∀ t₀ ∈ I, ∀ x₀ ∈ Omega, ContDiffAt ℝ 2 (u t₀) x₀) :
    IsParabolicViscositySolutionOn I Omega F u ↔
      ∀ t₀ ∈ I, ∀ x₀ ∈ Omega,
        deriv (fun s ↦ u s x₀) t₀ =
          F t₀ x₀ (u t₀ x₀) (∇ (u t₀) x₀) (spatialHessianMatrix u t₀ x₀) := by
  rw [isParabolicViscositySolutionOn_iff,
    isParabolicViscositySubsolutionOn_iff_classical hI hOmega hF hu_t hu_x,
    isParabolicViscositySupersolutionOn_iff_classical hI hOmega hF hu_t hu_x]
  exact ⟨fun ⟨hsub, hsup⟩ t₀ ht₀ x₀ hx₀ ↦
      le_antisymm (hsub t₀ ht₀ x₀ hx₀) (hsup t₀ ht₀ x₀ hx₀),
    fun heq ↦ ⟨fun t₀ ht₀ x₀ hx₀ ↦ (heq t₀ ht₀ x₀ hx₀).le,
      fun t₀ ht₀ x₀ hx₀ ↦ (heq t₀ ht₀ x₀ hx₀).ge⟩⟩

end Consistency

end TauCeti.PDE
