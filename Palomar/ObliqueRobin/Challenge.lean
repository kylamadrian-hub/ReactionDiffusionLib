/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Oblique derivative problems: Schauder theory and `W^2_p`, `W^{1,2}_p` theory

Statements of eight results on second-order elliptic and parabolic equations with an oblique
(or Robin) boundary condition `β·Du + γu = g`, `|β·ν| ≥ δ > 0`.

* The `C^{2,α}` theory of D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential
  Equations of Second Order* (Classics in Mathematics, Springer, 2001, reprint of the 1998
  edition), §6.7: the global Schauder estimate (Theorem 6.30, p. 127), unique solvability
  (Theorem 6.31, p. 128) and its extension in the remark after Theorem 6.31 (p. 130).
* An `L_p` theory on bounded `C^{1,1}` domains, modelled on N. V. Krylov, *Lectures on
  Elliptic and Parabolic Equations in Sobolev Spaces* (GSM 96, AMS, 2008): unique solvability
  and a priori estimates for the elliptic oblique/Robin problem in `W^2_p(Ω)` for a large shift
  `λ ≥ λ₀` (with Lipschitz `β, γ` on `Ω̄`, and a corollary with `β, γ` given on `∂Ω` only), for
  the backward parabolic problem in `W^{1,2}_p((T, ∞) × Ω)` (the oblique/Robin analogue of
  Krylov, Theorem 4.3.8), and for the forward initial-boundary value problem on `(0, T) × Ω`
  with zero initial value and with an initial value in Krylov's implicit form (the analogue of
  Krylov, Theorem 2.5.3). These five statements are not printed in this generality in the
  cited books; the books supply the model results, definitions and methods.

All definitions used by the statements are given below in the namespace `ObliqueRobin`;
their bodies are, character for character, those of the definitions of the same names in the
vendored PaperLib modules (namespace `TauCeti.PDE`) and in `ReactionDiffusionLib`
(`Krylov`, `ParabolicOblique`, `EllipticOblique`); the Solution repeats this block and
identifies the definitions with the library ones.

Conventions. In the Schauder statements functions are real-valued, `Du` is an explicit
continuous extension of the Fréchet derivative to the boundary, and Hölder norms are split into
their parts (sup bounds and `HolderOnWith` constants). In the `L_p` statements functions are
complex-valued as in Krylov (Preface, p. xv), points of `ℝ^{d+1}` are `(t, x)` with
`x ∈ Fin d → ℝ`, the domain `Ω` lives in `EuclideanSpace ℝ (Fin d)`, Sobolev derivatives are
explicit data, equations hold almost everywhere, boundary conditions are membership of
`β·Du + γu − g` in a zero-trace space, and norms are `eLpNorm` values in `[0, ∞]`.
-/

@[expose] public section

/-! ### Domains, normals and the operator

The bodies are those of the definitions of the same names in the namespace `TauCeti.PDE` of the
vendored PaperLib modules `PaperLib.Analysis.EllipticPDE.RegularDomains`,
`PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry`, `PaperLib.Analysis.EllipticPDE.NonDivergence`
and `PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain`,
`PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary`. -/

namespace ObliqueRobin

section Geometry

open Set Metric Filter Topology
open scoped NNReal ContDiff Gradient

/-- `ν` is an inward unit normal to `Ω` at `x₀` if `x₀ ∈ frontier Ω`, `‖ν‖ = 1`, the inward ray
`x₀ + r • ν` (`0 < r < ε`) lies in `Ω`, and every `τ` orthogonal to `ν` is tangent to a curve
in `frontier Ω` passing through `x₀` at parameter `0`. -/
def HasInwardUnitNormalAt {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₀ ∈ frontier Ω ∧ ‖ν‖ = 1 ∧
    (∃ ε > 0, ∀ r ∈ Set.Ioo (0 : ℝ) ε, x₀ + r • ν ∈ Ω) ∧
    ∀ τ : EuclideanSpace ℝ (Fin n), inner ℝ τ ν = 0 →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        γ 0 = x₀ ∧ HasDerivAt γ τ 0 ∧ ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ frontier Ω

/-- The inward unit normal to `Ω` at `z`: a vector `ν` with `HasInwardUnitNormalAt Ω ν z` when
one exists, and `0` otherwise. On a `C^{2,α}` domain it exists at every boundary point; the
outward unit normal is `-inwardUnitNormal Ω z`. -/
noncomputable def inwardUnitNormal {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ ν, HasInwardUnitNormalAt Ω ν z then Classical.choose h else 0

/-- A bounded nonempty open set `Ω ⊆ ℝⁿ` (`n ≥ 1`) is a **`C^{1,1}` domain** if every boundary
point `x₀ ∈ frontier Ω` admits a local `C^{1,1}` boundary-flattening diffeomorphism `(Φ, Ψ)`
between open neighbourhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`
(connectedness is not assumed). -/
def IsC11Domain {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
        LipschitzOnWith K (fderiv ℝ Φ) U ∧ LipschitzOnWith K (fderiv ℝ Ψ) V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

/-- A bounded nonempty open set `Ω ⊆ ℝⁿ` (`n ≥ 1`) is a **`C^{2,α}` domain** if every boundary
point `x₀ ∈ frontier Ω` admits a local `C^{2,α}` boundary-flattening diffeomorphism `(Φ, Ψ)`
between open neighbourhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`
(connectedness is not assumed). -/
def IsC2AlphaDomain {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U ∧ HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

/-- The outward unit normal `ν : ℝⁿ → ℝⁿ` of a `C¹` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`): on `frontier Ω`
it is `-‖∇ (fun z ↦ Φ z 0) x‖⁻¹ • ∇ (fun z ↦ Φ z 0) x` for a local `C¹` boundary-flattening chart
`(U, V, Φ, Ψ)` around `x` (the value does not depend on the chart), and `0` off `frontier Ω`. -/
noncomputable def c1OutwardNormal {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : x ∈ frontier Ω ∧
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧ LeftInvOn Ψ Φ U ∧
        RightInvOn Ψ Φ V ∧ ContDiffOn ℝ 1 Φ U ∧ ContDiffOn ℝ 1 Ψ V ∧
        ∀ z ∈ U, z ∈ Ω ↔ 0 < Φ z ⟨0, hn⟩ then
    -(‖∇ (fun z ↦ h.2.choose_spec.choose_spec.choose z ⟨0, hn⟩) x‖⁻¹ •
      ∇ (fun z ↦ h.2.choose_spec.choose_spec.choose z ⟨0, hn⟩) x)
  else 0

/-- The classical operator in non-divergence form on `ℝⁿ`,
`(L u)(x) = ∑ᵢ ∑ⱼ aᵢⱼ(x) D²u(x)(eᵢ, eⱼ) + Du(x)(b(x)) + c(x) u(x)` (Fréchet derivatives; junk
value `0` where `u` is not differentiable, which the theorems exclude by `C²` hypotheses). -/
noncomputable def nonDivergenceOp {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    fderiv ℝ u x (b x) + c x * u x

end Geometry

/-! ### Krylov's spaces on `ℝ^{d+1}` and cylinders

Bodies of the definitions of the same names in `ReactionDiffusionLib.Krylov` and
`ReactionDiffusionLib.ParabolicOblique`. Points of `ℝ^{d+1}` are `(t, x) ∈ ℝ × (Fin d → ℝ)`;
functions are complex-valued (Krylov, Preface, p. xv). -/

section Parabolic

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- **Krylov, p. 46.** `ℝ^{d+1}_T = {(t, x) ∈ ℝ^{d+1} : t > T}` for `T ∈ [−∞, ∞)`. -/
def halfSpace (d : ℕ) (T : WithBot ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  {z | T < (z.1 : WithBot ℝ)}

/-- `g` is bounded and continuous in `Ω` and extends to a function continuous in `Ω̄`
(Krylov, p. 46). -/
def IsBddContExtendsToClosure (Ω : Set (ℝ × (Fin d → ℝ))) (g : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∃ C : ℝ, ∀ z ∈ Ω, ‖g z‖ ≤ C) ∧ ContinuousOn g Ω ∧
    ∃ G : ℝ × (Fin d → ℝ) → ℂ, ContinuousOn G (closure Ω) ∧ Set.EqOn G g Ω

/-- **Krylov, p. 46: the class `C^{1,2}(Ω̄)`**, with the classical derivatives as witnesses:
at every point of `Ω`, `vt = ∂_t v`, `vx i = D_i v`, `vxx i j = D_j D_i v`; and `v`, `vt`,
`vx i`, `vxx i j` are bounded and continuous in `Ω` and extend continuously to `Ω̄`. -/
def IsC12BarWitness (Ω : Set (ℝ × (Fin d → ℝ))) (v vt : ℝ × (Fin d → ℝ) → ℂ)
    (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∀ z ∈ Ω, HasDerivAt (fun s : ℝ => v (s, z.2)) (vt z) z.1) ∧
  (∀ i, ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 i s)) (vx i z) (z.2 i)) ∧
  (∀ i j, ∀ z ∈ Ω,
    HasDerivAt (fun s : ℝ => vx i (z.1, Function.update z.2 j s)) (vxx i j z) (z.2 j)) ∧
  IsBddContExtendsToClosure Ω v ∧ IsBddContExtendsToClosure Ω vt ∧
  (∀ i, IsBddContExtendsToClosure Ω (vx i)) ∧ ∀ i j, IsBddContExtendsToClosure Ω (vxx i j)

/-- **Krylov, Definition 2.2.1 (p. 51), `r = 1`, `k = 0`.** `u ∈ W^{1,2}_p(Ω)` with Sobolev
derivatives `∂_t u = ut`, `D_i u = ux i`, `D_j D_i u = uxx i j`: `u` and these are in
`L_p(Ω)`, and there is a defining sequence `v n ∈ C^{1,2}(Ω̄)` with
`‖v n‖_{W^{1,2}_p(Ω)} < ∞` such that `v n → u`, `∂_t v n → ut`, `D_i v n → ux i`,
`D_j D_i v n → uxx i j` in `L_p(Ω)` ("Cauchy" read as convergence to the given limits). -/
def IsW12pSobolev (p : ENNReal) (Ω : Set (ℝ × (Fin d → ℝ))) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ MemLp ut p (volume.restrict Ω) ∧
  (∀ i, MemLp (ux i) p (volume.restrict Ω)) ∧ (∀ i j, MemLp (uxx i j) p (volume.restrict Ω)) ∧
  ∃ (v vt : ℕ → ℝ × (Fin d → ℝ) → ℂ) (vx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (vxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
    (∀ n, IsC12BarWitness Ω (v n) (vt n) (vx n) (vxx n)) ∧
    (∀ n, MemLp (v n) p (volume.restrict Ω) ∧ MemLp (vt n) p (volume.restrict Ω) ∧
      (∀ i, MemLp (vx n i) p (volume.restrict Ω)) ∧
      ∀ i j, MemLp (vxx n i j) p (volume.restrict Ω)) ∧
    Tendsto (fun n => eLpNorm (v n - u) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (vt n - ut) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun n => eLpNorm (vx n i - ux i) p (volume.restrict Ω)) atTop (𝓝 0)) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (vxx n i j - uxx i j) p (volume.restrict Ω)) atTop (𝓝 0)

/-- The pointwise norm `|u_xx| = (Σ_{i,j} |u_{x^i x^j}|²)^{1/2}` (Krylov, Preface, p. xiv:
"any fixed norm"). -/
noncomputable def hessNorm {X : Type*} (uxx : Fin d → Fin d → X → ℂ) (z : X) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖uxx i j z‖ ^ 2)

/-- The pointwise gradient norm `|Du| = (Σ_i |D_i u|²)^{1/2}`. -/
noncomputable def gradNorm {X : Type*} (ux : Fin d → X → ℂ) (z : X) : ℝ :=
  Real.sqrt (∑ i, ‖ux i z‖ ^ 2)

/-- The parabolic cylinder `(T, ∞) × Ω ⊆ ℝ^{d+1}_T` over a spatial set
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, in Krylov's carrier `ℝ × (Fin d → ℝ)`. For `T = ⊥ = −∞` it is
`ℝ × Ω`. -/
def parabolicCyl (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : WithBot ℝ) :
    Set (ℝ × (Fin d → ℝ)) :=
  halfSpace d T ∩ {z | WithLp.toLp 2 z.2 ∈ Ω}

/-- `h ∈ W̊^{0,1}_p(Q)`: `h ∈ L_p(Q)`, with spatial Sobolev derivatives `hx i = D_i h ∈ L_p(Q)`,
and a sequence of smooth functions with compact support in `Q` converging to `h` and whose
spatial derivatives converge to `hx i`, in `L_p(Q)`. Encodes the boundary condition `Bu = g` on
the lateral boundary as `Bu − g ∈ W̊^{0,1}_p(Q)`. -/
def IsW01pZero (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (h : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  MemLp h p (volume.restrict Q) ∧
    ∃ (hx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (φ : ℕ → ℝ × (Fin d → ℝ) → ℂ),
      (∀ i, MemLp (hx i) p (volume.restrict Q)) ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Q) ∧
      Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) p
        (volume.restrict Q)) atTop (𝓝 0)

/-- The lift class `G(Q)` of boundary data: `g ∈ L_p(Q)` with Sobolev derivatives `gt = g_t` and
`gx i = D_i g` in `L_p(Q)`, i.e. a sequence of smooth functions on `ℝ^{d+1}` converges to `g`,
with time and spatial derivatives converging to `gt`, `gx i`, in `L_p(Q)`. -/
def IsLiftClassG (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (g gt : ℝ × (Fin d → ℝ) → ℂ)
    (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  MemLp g p (volume.restrict Q) ∧ MemLp gt p (volume.restrict Q) ∧
    (∀ i, MemLp (gx i) p (volume.restrict Q)) ∧
    ∃ ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      Tendsto (fun n => eLpNorm (ψ n - g) p (volume.restrict Q)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (ψ n) z (1, 0) - gt z) p
        (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (ψ n) z (0, Pi.single i 1) - gx i z) p
        (volume.restrict Q)) atTop (𝓝 0)

/-- **Zero initial value (Krylov, Definition 2.5.1, p. 68, adapted to a cylinder).**
`(u, ut, ux, uxx)` is a `W^{1,2}_p((0, T) × Ω)` tuple whose extension by zero to `t ≤ 0` is a
`W^{1,2}_p((−∞, T) × Ω)` tuple ("`u ∈ W̊^{1,2}_p`", i.e. `u(0) = 0`). -/
def IsW12pZeroInitial (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx ∧
    IsW12pSobolev p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T}) ((halfSpace d (0 : ℝ)).indicator u)
      ((halfSpace d (0 : ℝ)).indicator ut)
      (fun i => (halfSpace d (0 : ℝ)).indicator (ux i))
      (fun i j => (halfSpace d (0 : ℝ)).indicator (uxx i j))

end Parabolic

/-! ### Sobolev spaces on a domain `Ω ⊆ ℝ^d`

Bodies of the definitions of the same names in `ReactionDiffusionLib.EllipticOblique`. -/

section Elliptic

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- `g` is bounded and continuous in `Ω` and extends to a function continuous in `Ω̄`
(Krylov, p. 8, and Preface, p. xvi). -/
def IsBddContExtendsToClosureOn {X : Type*} [TopologicalSpace X] (Ω : Set X) (g : X → ℂ) :
    Prop :=
  (∃ C : ℝ, ∀ x ∈ Ω, ‖g x‖ ≤ C) ∧ ContinuousOn g Ω ∧
    ∃ G : X → ℂ, ContinuousOn G (closure Ω) ∧ Set.EqOn G g Ω

/-- **The class `C^2(Ω̄)`** (Krylov, Preface, p. xvi, and p. 8) with the classical partial
derivatives `vx i = D_i v`, `vxx i j = D_j D_i v` as witnesses (derivatives along the coordinate
lines), all bounded and continuous in `Ω` and extending continuously to `Ω̄`. -/
def IsC2BarWitnessOn (Ω : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d) → ℂ)
    (vx : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (vxx : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ i, ∀ x ∈ Ω,
    HasDerivAt (fun s : ℝ => v (x + s • EuclideanSpace.single i (1 : ℝ))) (vx i x) 0) ∧
  (∀ i j, ∀ x ∈ Ω,
    HasDerivAt (fun s : ℝ => vx i (x + s • EuclideanSpace.single j (1 : ℝ))) (vxx i j x) 0) ∧
  IsBddContExtendsToClosureOn Ω v ∧ (∀ i, IsBddContExtendsToClosureOn Ω (vx i)) ∧
  ∀ i j, IsBddContExtendsToClosureOn Ω (vxx i j)

/-- **Krylov, Definitions 1.3.1–1.3.2 (pp. 8–9), `k = 2`.** `u ∈ W^2_p(Ω)` with Sobolev
derivatives `Du i = D_i u`, `D2u i j = D_j D_i u`: `u` and these are in `L_p(Ω)`, and a defining
sequence `v n ∈ C^2(Ω̄)` with `‖v n‖_{W^2_p(Ω)} < ∞` converges to them in `L_p(Ω)`. -/
def IsW2pSobolevOn (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (Du : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (D2u : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ (∀ i, MemLp (Du i) p (volume.restrict Ω)) ∧
    (∀ i j, MemLp (D2u i j) p (volume.restrict Ω)) ∧
    ∃ (v : ℕ → EuclideanSpace ℝ (Fin d) → ℂ) (vx : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
      (vxx : ℕ → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ n, IsC2BarWitnessOn Ω (v n) (vx n) (vxx n)) ∧
      (∀ n, MemLp (v n) p (volume.restrict Ω) ∧ (∀ i, MemLp (vx n i) p (volume.restrict Ω)) ∧
        ∀ i j, MemLp (vxx n i j) p (volume.restrict Ω)) ∧
      Tendsto (fun n => eLpNorm (v n - u) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (vx n i - Du i) p (volume.restrict Ω)) atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n => eLpNorm (vxx n i j - D2u i j) p (volume.restrict Ω)) atTop (𝓝 0)

/-- `g ∈ W^1_p(Ω)` with Sobolev derivatives `Dg i = D_i g`: `g`, `Dg i ∈ L_p(Ω)`, and a sequence
of smooth functions on `ℝ^d` converges to `g`, with first derivatives converging to `Dg i`, in
`L_p(Ω)` (Krylov, Definitions 1.3.1–1.3.2, `k = 1`, with approximants in `C^∞(ℝ^d)`). -/
def IsW1pSobolevOn (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (Dg : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemLp g p (volume.restrict Ω) ∧ (∀ i, MemLp (Dg i) p (volume.restrict Ω)) ∧
    ∃ ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      Tendsto (fun n => eLpNorm (ψ n - g) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x =>
          fderiv ℝ (ψ n) x (EuclideanSpace.single i 1) - Dg i x) p (volume.restrict Ω))
        atTop (𝓝 0)

/-- `h ∈ W̊^1_p(Ω)`, the closure of `C_c^∞(Ω)` in `W^1_p(Ω)`: `h ∈ L_p(Ω)` with Sobolev
derivatives `Dh i ∈ L_p(Ω)`, limits in `L_p(Ω)` of smooth functions with compact support in `Ω`
and of their derivatives. Encodes the boundary condition `Bu = g` on `∂Ω` as
`Bu − g ∈ W̊^1_p(Ω)`. -/
def IsW1pZeroOn (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemLp h p (volume.restrict Ω) ∧
    ∃ (Dh : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ i, MemLp (Dh i) p (volume.restrict Ω)) ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x =>
          fderiv ℝ (φ n) x (EuclideanSpace.single i 1) - Dh i x) p (volume.restrict Ω))
        atTop (𝓝 0)

end Elliptic

end ObliqueRobin

/-! ### The statements -/

namespace ObliqueRobin

open Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace

/-- **Gilbarg–Trudinger, Theorem 6.30** (p. 127): global Schauder estimate (6.77) for the
oblique derivative problem. Let `Ω ⊆ ℝⁿ` be a `C^{2,α}` domain (`0 < α < 1`), `L u = aⁱʲDᵢⱼu +
bⁱDᵢu + cu` with `aⁱʲξᵢξⱼ ≥ λ|ξ|²` in `Ω`, `aⁱʲ, bⁱ, c ∈ C^α(Ω̄)`, `γ, βᵢ ∈ C^{1,α}(Ω̄)`, all norms
`≤ Λ`, and `|β·ν| ≥ κ > 0` on `∂Ω` (6.76). If `u ∈ C^{2,α}(Ω̄)` satisfies `Lu = f` in `Ω` and
`γu + β·Du = φ` on `∂Ω`, then `|u|_{2,α;Ω} ≤ C(|u|_{0;Ω} + |φ|_{1,α;Ω} + |f|_{0,α;Ω})`,
`C = C(n, α, λ, Λ, κ, Ω)`.

Encoding: `M₀, Mφ, Mf` bound the parts of `|u|_{0;Ω}`, `|φ|_{1,α;Ω}`, `|f|_{0,α;Ω}`, and the
conclusion bounds each part `|Dᵢu|₀`, `|Dᵢⱼu|₀`, `[Dᵢⱼu]_α` of `|u|_{2,α;Ω}` (equivalent up to a
numerical factor in `C`); sup and Hölder seminorm of the coefficients are bounded separately by
`Λ`; `ν = -inwardUnitNormal Ω`; `Du` is the continuous extension of `fderiv ℝ u` to `Ω̄`.
Deviations: `n ≥ 1`; `Ω` need not be connected; `aⁱʲ = aʲⁱ` is not assumed; `γ, β, φ` are
functions on `ℝⁿ` (GT, Remark 2 after Theorem 6.30). -/
theorem gt_thm_6_30
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {lam Lam κ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c γ u φ : EuclideanSpace ℝ (Fin n) → ℝ}
        {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ},
        (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω) →
        (∀ i, (∀ x ∈ Ω, |b x i| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ b x i) Ω) →
        ((∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω) →
        ContinuousOn β (closure Ω) → ContDiffOn ℝ 1 β Ω →
        (∀ i, (∀ x ∈ Ω, |β x i| ≤ Lam) ∧
          ∀ j, (∀ x ∈ Ω, |fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)| ≤ Lam) ∧
            HolderOnWith Lam.toNNReal α
              (fun x ↦ fderiv ℝ (fun y ↦ β y i) x (EuclideanSpace.single j 1)) Ω) →
        ContinuousOn γ (closure Ω) → ContDiffOn ℝ 1 γ Ω →
        (∀ x ∈ Ω, |γ x| ≤ Lam) →
        (∀ j, (∀ x ∈ Ω, |fderiv ℝ γ x (EuclideanSpace.single j 1)| ≤ Lam) ∧
          HolderOnWith Lam.toNNReal α (fun x ↦ fderiv ℝ γ x (EuclideanSpace.single j 1)) Ω) →
        (∀ z ∈ frontier Ω, κ ≤ |⟪β z, -inwardUnitNormal Ω z⟫_ℝ|) →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) →
        ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 1 φ Ω →
        (∀ x ∈ Ω, |φ x| ≤ Mφ) →
        (∀ j, (∀ x ∈ Ω, |fderiv ℝ φ x (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) Ω) →
        (∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = φ z) →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        (∀ i, ∀ x ∈ Ω, |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ + Mf)) ∧
          ∀ i j,
            (∀ x ∈ Ω, |iteratedFDeriv ℝ 2 u x
                ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ C * (M₀ + Mφ + Mf)) ∧
              HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α
                (fun x ↦ iteratedFDeriv ℝ 2 u x
                  ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) Ω :=
  sorry

/-- **Gilbarg–Trudinger, Theorem 6.31** (p. 128): unique solvability in `C^{2,α}(Ω̄)` of the
oblique derivative problem (6.78) `Lu = f` in `Ω`, `γu + β·Du = φ` on `∂Ω`, for a strictly
elliptic `L` with `c ≤ 0` and `C^α(Ω̄)` coefficients on a `C^{2,α}` domain, `γ(β·ν) > 0` on `∂Ω`,
`γ, β ∈ C^{1,α}(∂Ω)`, `f ∈ C^α(Ω̄)`, `φ ∈ C^{1,α}(∂Ω)`.

Encoding: a function in `C^{1,α}(∂Ω)` is given with an extension in `C^{1,α}(Ω̄)` (equivalent on
`C^{2,α}` domains, GT p. 94 and Lemma 6.38). The solution `u` is in `C(Ω̄) ∩ C²(Ω)` with `u, Du,
D²u` bounded, `D²u` uniformly `α`-Hölder, and `Du` extending continuously to `Ω̄`. Deviations:
`n ≥ 1`; `Ω` need not be connected; `aⁱʲ = aʲⁱ` is not assumed; uniqueness holds in the larger
class `C(Ω̄) ∩ C²(Ω)` with a continuous gradient extension to `Ω̄`. -/
theorem gt_thm_6_31
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ f φ : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, ∃ K : ℝ≥0, (∀ x ∈ Ω, |a x i j| ≤ K) ∧ HolderOnWith K α (fun x ↦ a x i j) Ω)
    (hb : ∀ i, ∃ K : ℝ≥0, (∀ x ∈ Ω, |b x i| ≤ K) ∧ HolderOnWith K α (fun x ↦ b x i) Ω)
    (hc : ∃ K : ℝ≥0, (∀ x ∈ Ω, |c x| ≤ K) ∧ HolderOnWith K α c Ω)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (hβ : ∃ (β' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      EqOn β' β (frontier Ω) ∧ ContinuousOn β' (closure Ω) ∧ ContDiffOn ℝ 1 β' Ω ∧
        (∀ x ∈ Ω, ‖β' x‖ ≤ K ∧ ‖fderiv ℝ β' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ β') Ω)
    (hγ : ∃ (γ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn γ' γ (frontier Ω) ∧ ContinuousOn γ' (closure Ω) ∧ ContDiffOn ℝ 1 γ' Ω ∧
        (∀ x ∈ Ω, |γ' x| ≤ K ∧ ‖fderiv ℝ γ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ γ') Ω)
    (hobl : ∀ z ∈ frontier Ω, 0 < γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hf : ∃ K : ℝ≥0, (∀ x ∈ Ω, |f x| ≤ K) ∧ HolderOnWith K α f Ω)
    (hφ : ∃ (φ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn φ' φ (frontier Ω) ∧ ContinuousOn φ' (closure Ω) ∧ ContDiffOn ℝ 1 φ' Ω ∧
        (∀ x ∈ Ω, |φ' x| ≤ K ∧ ‖fderiv ℝ φ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ φ') Ω) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
        (∃ M_u : ℝ, ∀ x ∈ Ω, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
        (∀ x ∈ Ω, nonDivergenceOp a b c u x = f x) ∧
        (∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = φ z)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
        (∀ x ∈ Ω, nonDivergenceOp a b c v x = f x) →
        (∀ z ∈ frontier Ω, γ z * v z + Dv z (β z) = φ z) →
        EqOn v u (closure Ω) :=
  sorry

/-- **Gilbarg–Trudinger, remark after Theorem 6.31** (p. 130): the conclusion of Theorem 6.31
holds if `γ(β·ν) > 0` is weakened to `β·ν ≠ 0` and `γ(β·ν) ≥ 0` on `∂Ω` (GT's `γ ≥ 0` after
the normalisation `β·ν > 0`), provided `c ≢ 0` in `Ω` or `γ ≢ 0` on `∂Ω`. `Ω` is a domain,
hence connected (stated as `IsPreconnected Ω`). Encoding and deviations as in `gt_thm_6_31`. -/
theorem gt_thm_6_31_remark
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    (hΩconn : IsPreconnected Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c γ f φ : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, ∃ K : ℝ≥0, (∀ x ∈ Ω, |a x i j| ≤ K) ∧ HolderOnWith K α (fun x ↦ a x i j) Ω)
    (hb : ∀ i, ∃ K : ℝ≥0, (∀ x ∈ Ω, |b x i| ≤ K) ∧ HolderOnWith K α (fun x ↦ b x i) Ω)
    (hc : ∃ K : ℝ≥0, (∀ x ∈ Ω, |c x| ≤ K) ∧ HolderOnWith K α c Ω)
    (hc_nonpos : ∀ x ∈ Ω, c x ≤ 0)
    (hβ : ∃ (β' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0),
      EqOn β' β (frontier Ω) ∧ ContinuousOn β' (closure Ω) ∧ ContDiffOn ℝ 1 β' Ω ∧
        (∀ x ∈ Ω, ‖β' x‖ ≤ K ∧ ‖fderiv ℝ β' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ β') Ω)
    (hγ : ∃ (γ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn γ' γ (frontier Ω) ∧ ContinuousOn γ' (closure Ω) ∧ ContDiffOn ℝ 1 γ' Ω ∧
        (∀ x ∈ Ω, |γ' x| ≤ K ∧ ‖fderiv ℝ γ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ γ') Ω)
    (hobl : ∀ z ∈ frontier Ω, ⟪β z, -inwardUnitNormal Ω z⟫_ℝ ≠ 0)
    (hγ_sign : ∀ z ∈ frontier Ω, 0 ≤ γ z * ⟪β z, -inwardUnitNormal Ω z⟫_ℝ)
    (hnondeg : (∃ x ∈ Ω, c x ≠ 0) ∨ (∃ z ∈ frontier Ω, γ z ≠ 0))
    (hf : ∃ K : ℝ≥0, (∀ x ∈ Ω, |f x| ≤ K) ∧ HolderOnWith K α f Ω)
    (hφ : ∃ (φ' : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      EqOn φ' φ (frontier Ω) ∧ ContinuousOn φ' (closure Ω) ∧ ContDiffOn ℝ 1 φ' Ω ∧
        (∀ x ∈ Ω, |φ' x| ≤ K ∧ ‖fderiv ℝ φ' x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ φ') Ω) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        ContinuousOn Du (closure Ω) ∧ EqOn Du (fderiv ℝ u) Ω ∧
        (∃ M_u : ℝ, ∀ x ∈ Ω, |u x| ≤ M_u ∧ ‖fderiv ℝ u x‖ ≤ M_u ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ M_u) ∧
        (∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) Ω) ∧
        (∀ x ∈ Ω, nonDivergenceOp a b c u x = f x) ∧
        (∀ z ∈ frontier Ω, γ z * u z + Du z (β z) = φ z)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ)
        (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        ContinuousOn Dv (closure Ω) → EqOn Dv (fderiv ℝ v) Ω →
        (∀ x ∈ Ω, nonDivergenceOp a b c v x = f x) →
        (∀ z ∈ frontier Ω, γ z * v z + Dv z (β z) = φ z) →
        EqOn v u (closure Ω) :=
  sorry

/-- **Elliptic oblique/Robin problem on a bounded `C^{1,1}` domain, `W^2_p` theory** (a
formulation not printed in this generality; modelled on Krylov, GSM 96, Theorem 9.3.5, (9.3.10)
and Exercises 9.3.6–9.3.7). Let `1 < p < ∞`, `κ ∈ (0, 1)`, `a` symmetric, `κ`-elliptic on `Ω` and
continuous on `Ω̄`, `b, c` measurable and bounded by `K` on `Ω`, `β, γ` Lipschitz on `Ω̄` with
`|β·ν| ≥ δ > 0` on `∂Ω` (`ν = c1OutwardNormal`). Then there are `λ₀ > 0` and `N` such that for
all `λ ≥ λ₀`: (i) for every `f ∈ L_p(Ω)` and `g ∈ W^1_p(Ω)` there is a unique `u ∈ W^2_p(Ω)` with
`aⁱʲDᵢⱼu + bⁱDᵢu + cu − λu = f` a.e. and `β·Du + γu − g ∈ W̊^1_p(Ω)`; (ii) every `u ∈ W^2_p(Ω)`
with `β·Du + γu − g ∈ W̊^1_p(Ω)` satisfies
`‖D²u‖ + √λ‖Du‖ + λ‖u‖ ≤ N(‖Lu − λu‖ + ‖Dg‖ + √λ‖g‖)` (norms in `L_p(Ω)`, valued in `[0, ∞]`).
`λ₀` and `N` are chosen after the coefficients and before `λ`, `f`, `g`, `u`. -/
theorem elliptic_obliqueRobin_W2p (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_symm : ∀ x ∈ Ω, ∀ i j, a x i j = a x j i)
    (ha_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_cont : ContinuousOn a (closure Ω))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict Ω))
    (hb_bdd : ∀ i, ∀ x ∈ Ω, |b i x| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict Ω))
    (hc_bdd : ∀ x ∈ Ω, |c x| ≤ K)
    (hβ_lip : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i x - β i y| ≤ L * dist x y)
    (hγ_lip : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ x - γ y| ≤ L * dist x y)
    (hobl : ∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f p (volume.restrict Ω) →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          ∃ u Du D2u, IsW2pSobolevOn p Ω u Du D2u ∧
            (∀ᵐ x ∂(volume.restrict Ω),
              ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x + ∑ i, (b i x : ℂ) * Du i x +
                (c x : ℂ) * u x - (lam : ℂ) * u x = f x) ∧
            IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x) ∧
            ∀ u' Du' D2u', IsW2pSobolevOn p Ω u' Du' D2u' →
              (∀ᵐ x ∂(volume.restrict Ω),
                ∑ i, ∑ j, (a x i j : ℂ) * D2u' i j x + ∑ i, (b i x : ℂ) * Du' i x +
                  (c x : ℂ) * u' x - (lam : ℂ) * u' x = f x) →
              IsW1pZeroOn p Ω
                (fun x => ∑ i, (β i x : ℂ) * Du' i x + (γ x : ℂ) * u' x - g x) →
              u' =ᵐ[volume.restrict Ω] u) ∧
      ∀ u Du D2u, IsW2pSobolevOn p Ω u Du D2u →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x) →
          eLpNorm (hessNorm D2u) p (volume.restrict Ω) +
              ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm Du) p (volume.restrict Ω) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun x => ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
                  ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x) p
                  (volume.restrict Ω) +
                eLpNorm (gradNorm Dg) p (volume.restrict Ω) +
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω)) :=
  sorry

/-- **Elliptic oblique/Robin problem with `β, γ` given on `∂Ω` only** (corollary of
`elliptic_obliqueRobin_W2p`). As there, except that `β, γ` are only assumed Lipschitz on `∂Ω`;
the boundary operator is formed with any Lipschitz extension `(β', γ')` of `(β, γ)` to `Ω̄` (one
exists by McShane's theorem). The solution of (i) satisfies the boundary condition for every
such extension and is unique among solutions satisfying it for some extension; the estimate (ii)
holds for every `u` satisfying the boundary condition for some extension. -/
theorem elliptic_obliqueRobin_W2p_of_frontier (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha_symm : ∀ x ∈ Ω, ∀ i j, a x i j = a x j i)
    (ha_ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_cont : ContinuousOn a (closure Ω))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict Ω))
    (hb_bdd : ∀ i, ∀ x ∈ Ω, |b i x| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict Ω))
    (hc_bdd : ∀ x ∈ Ω, |c x| ≤ K)
    (hβ_lip : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |β i x - β i y| ≤ L * dist x y)
    (hγ_lip : ∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      |γ x - γ y| ≤ L * dist x y)
    (hobl : ∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f p (volume.restrict Ω) →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          ∃ u Du D2u, IsW2pSobolevOn p Ω u Du D2u ∧
            (∀ᵐ x ∂(volume.restrict Ω),
              ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x + ∑ i, (b i x : ℂ) * Du i x +
                (c x : ℂ) * u x - (lam : ℂ) * u x = f x) ∧
            (∀ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
              (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
                |β' i x - β' i y| ≤ L * dist x y) →
              (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) →
              (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) →
              IsW1pZeroOn p Ω
                (fun x => ∑ i, (β' i x : ℂ) * Du i x + (γ' x : ℂ) * u x - g x)) ∧
            ∀ u' Du' D2u', IsW2pSobolevOn p Ω u' Du' D2u' →
              (∀ᵐ x ∂(volume.restrict Ω),
                ∑ i, ∑ j, (a x i j : ℂ) * D2u' i j x + ∑ i, (b i x : ℂ) * Du' i x +
                  (c x : ℂ) * u' x - (lam : ℂ) * u' x = f x) →
              (∃ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
                (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
                  |β' i x - β' i y| ≤ L * dist x y) ∧
                (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
                (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) ∧
                IsW1pZeroOn p Ω
                  (fun x => ∑ i, (β' i x : ℂ) * Du' i x + (γ' x : ℂ) * u' x - g x)) →
              u' =ᵐ[volume.restrict Ω] u) ∧
      ∀ u Du D2u, IsW2pSobolevOn p Ω u Du D2u →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          (∃ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
            (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
              |β' i x - β' i y| ≤ L * dist x y) ∧
            (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
            (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) ∧
            IsW1pZeroOn p Ω
              (fun x => ∑ i, (β' i x : ℂ) * Du i x + (γ' x : ℂ) * u x - g x)) →
          eLpNorm (hessNorm D2u) p (volume.restrict Ω) +
              ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm Du) p (volume.restrict Ω) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun x => ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
                  ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x) p
                  (volume.restrict Ω) +
                eLpNorm (gradNorm Dg) p (volume.restrict Ω) +
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω)) :=
  sorry

/-- **Parabolic oblique/Robin problem on a bounded `C^{1,1}` domain, `W^{1,2}_p` theory** (a
formulation not printed in this generality; it extends Krylov, GSM 96, Theorem 4.3.8 to
`(T, ∞) × Ω` with an oblique/Robin condition). Let `1 < p < ∞`, `κ ∈ (0, 1)`, `K ≥ 0`, `δ > 0`,
`θ ∈ (1/2, 1]`; `a` symmetric, `κ`-elliptic and uniformly continuous on `ℝ × Ω`; `b, c`
measurable and bounded by `K`; `β, γ` bounded by `K` on `ℝ × Ω̄`, Lipschitz in `x` uniformly in
`t` and `θ`-Hölder in `t` uniformly in `x`, with `|β·ν| ≥ δ` on `ℝ × ∂Ω`. Then there are `λ₀ > 0`
and `N` such that for every `T ∈ [−∞, ∞)` and `λ ≥ λ₀`, with `Q = (T, ∞) × Ω`:
(i) for every `f ∈ L_p(Q)` and `g ∈ G(Q)` there is a unique `u ∈ W^{1,2}_p(Q)` with
`u_t + aⁱʲDᵢⱼu + bⁱDᵢu + cu − λu = f` a.e. in `Q` and `β·Du + γu − g ∈ W̊^{0,1}_p(Q)`;
(ii) every such `u` satisfies `‖u_t‖ + ‖D²u‖ + √λ‖Du‖ + λ‖u‖ ≤
N(‖u_t + Lu − λu‖ + ‖Dg‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖)` (norms in `L_p(Q)`, valued in `[0, ∞]`).
The equation is backward in time, with no condition at `t = T` (Krylov's form of
Theorem 4.3.8). -/
theorem parabolic_obliqueRobin_W12p (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (parabolicCyl Ω T)) →
        ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
          ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
              ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
                (c z : ℂ) * u z - (lam : ℂ) * u z = f z) ∧
            IsW01pZero p (parabolicCyl Ω T)
              (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (parabolicCyl Ω T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
                ut' z + ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                  (c z : ℂ) * u' z - (lam : ℂ) * u' z = f z) →
              IsW01pZero p (parabolicCyl Ω T)
                (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
              u' =ᵐ[volume.restrict (parabolicCyl Ω T)] u) ∧
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
          IsW01pZero p (parabolicCyl Ω T)
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
          eLpNorm ut p (volume.restrict (parabolicCyl Ω T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω T)) +
              ENNReal.ofReal (Real.sqrt lam) *
                eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (parabolicCyl Ω T)) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
                  ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
                  (volume.restrict (parabolicCyl Ω T)) +
                eLpNorm (gradNorm gx) p (volume.restrict (parabolicCyl Ω T)) +
                ENNReal.ofReal (Real.sqrt lam) *
                  eLpNorm g p (volume.restrict (parabolicCyl Ω T)) +
                ENNReal.ofReal (Real.sqrt lam)⁻¹ *
                  eLpNorm gt p (volume.restrict (parabolicCyl Ω T))) :=
  sorry

/-- **(A) Forward oblique/Robin problem with zero initial value** (Krylov, GSM 96, Theorem 2.5.3
with `v = 0` is the case `p = 2` on `ℝ^d`). Hypotheses as in `parabolic_obliqueRobin_W12p`. For
every `T > 0` there is `N` such that, with `Q_T = (0, T) × Ω`: (i) for every `f ∈ L_p(Q_T)` and
every `g` whose extension by zero to `t ≤ 0` lies in `G((−∞, T) × Ω)` there is a unique
`u ∈ W̊^{1,2}_p(Q_T)` (`IsW12pZeroInitial`) with `u_t = aⁱʲDᵢⱼu + bⁱDᵢu + cu + f` a.e. in `Q_T`
and `β·Du + γu − g ∈ W̊^{0,1}_p(Q_T)`; (ii) every such `u` satisfies
`‖u_t‖ + ‖D²u‖ + ‖Du‖ + ‖u‖ ≤ N(‖u_t − Au‖ + ‖Dg‖ + ‖g‖ + ‖g_t‖)` (norms in `L_p(Q_T)`). -/
theorem parabolic_obliqueRobin_ivp_zeroInitial
    (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|)
    (T : ℝ) (hT : 0 < T) :
    ∃ N : ℝ≥0,
      (∀ f : ℝ × (Fin d → ℝ) → ℂ,
        MemLp f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) →
        ∀ (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsLiftClassG p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T})
            ((halfSpace d (0 : ℝ)).indicator g) ((halfSpace d (0 : ℝ)).indicator gt)
            (fun i => (halfSpace d (0 : ℝ)).indicator (gx i)) →
          ∃ u ut ux uxx, IsW12pZeroInitial p Ω T u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
              ut z = ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
                (c z : ℂ) * u z + f z) ∧
            IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
              (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
            ∀ u' ut' ux' uxx', IsW12pZeroInitial p Ω T u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
                ut' z = ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                  (c z : ℂ) * u' z + f z) →
              IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
                (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
              u' =ᵐ[volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})] u) ∧
      ∀ u ut ux uxx, IsW12pZeroInitial p Ω T u ut ux uxx →
        ∀ (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsLiftClassG p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T})
            ((halfSpace d (0 : ℝ)).indicator g) ((halfSpace d (0 : ℝ)).indicator gt)
            (fun i => (halfSpace d (0 : ℝ)).indicator (gx i)) →
          IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
          eLpNorm ut p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm u p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun z => ut z - (∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
                  ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z)) p
                  (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm (gradNorm gx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm g p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm gt p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) :=
  sorry

/-- **(B) Forward oblique/Robin problem with initial value, in Krylov's implicit form**
(Krylov, GSM 96, Theorem 2.5.3, (1), (3), (4), p. 68, is the case `p = 2` on `ℝ^d`). Hypotheses
as in `parabolic_obliqueRobin_W12p`. For every `T > 0` there is `N` such that for every
`f ∈ L_p(Q_T)`, every `g` and every `v ∈ W^{1,2}_p(Q_T)` with `β·Dv + γv − g ∈ W̊^{0,1}_p(Q_T)`
(`v` carries the initial value and the boundary datum) there is a unique `u ∈ W^{1,2}_p(Q_T)`
with `u_t = Au + f` a.e., `β·Du + γu − g ∈ W̊^{0,1}_p(Q_T)` and `u − v ∈ W̊^{1,2}_p(Q_T)`, and
`‖u_t‖ + ‖D²u‖ + ‖Du‖ + ‖u‖ ≤ N(‖f‖ + ‖v_t‖ + ‖D²v‖ + ‖Dv‖ + ‖v‖)`. -/
theorem parabolic_obliqueRobin_ivp
    (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|)
    (T : ℝ) (hT : 0 < T) :
    ∃ N : ℝ≥0, ∀ f : ℝ × (Fin d → ℝ) → ℂ,
      MemLp f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) →
      ∀ g : ℝ × (Fin d → ℝ) → ℂ, ∀ v vt vx vxx,
        IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) v vt vx vxx →
        IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
          (fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z) →
        ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx ∧
          (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
            ut z = ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
              (c z : ℂ) * u z + f z) ∧
          IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
          IsW12pZeroInitial p Ω T (u - v) (ut - vt) (ux - vx) (uxx - vxx) ∧
          eLpNorm ut p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm u p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
            (N : ℝ≥0∞) * (eLpNorm f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm vt p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm vxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm vx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm v p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) ∧
          ∀ u' ut' ux' uxx',
            IsW12pSobolev p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u' ut' ux' uxx' →
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
              ut' z = ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                (c z : ℂ) * u' z + f z) →
            IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
              (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
            IsW12pZeroInitial p Ω T (u' - v) (ut' - vt) (ux' - vx) (uxx' - vxx) →
            u' =ᵐ[volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})] u :=
  sorry

end ObliqueRobin

end
