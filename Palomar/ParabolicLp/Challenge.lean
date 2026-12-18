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
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.WithBot

/-!
# Parabolic `L_p` theory: Krylov's model theorems and parabolic Sobolev embeddings

Statements of three results of N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in
Sobolev Spaces*, Graduate Studies in Mathematics 96, AMS, 2008, Chapter 4: the mean-oscillation
estimate for `u_t + a^{ij}(t)D_{ij}u = 0` (Theorem 4.2.6, p. 103), the unique solvability in
`W^{1,2}_p(ℝ^{d+1}_T)` and the `L_p` estimate for the model operator `u_t + a^{ij}(t)D_{ij}u − λu`
with coefficients depending only on `t` (Theorem 4.3.8, p. 109), and the independence of the
solution from `p` (Theorem 4.3.12, p. 111), the last two together with their elliptic parts for
constant coefficients; and of four parabolic Sobolev embeddings of `W^{2,1}_p`
in the formulation of Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial
Differential Equations] (in Chinese), Peking University Press, 2003, Chapter 2 (Theorem 2.3,
p. 29, and Theorem 3.4, p. 38); the classical source of these embeddings is
O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations of
Parabolic Type*, AMS, 1968, Chapter II, Lemma 3.3, p. 80.

`TauCeti.HasWeakLineDerivOn` (the weak line derivative of the Tau Ceti library) and the
definitions in the namespace `ReactionDiffusionLib.ParabolicEmbedding` are, name for name and
body for body, those of the libraries; Comparator checks that they are identical to the ones the
proofs use. The definitions in the namespace `ParabolicLp` have the bodies of the definitions of
the same names in `ReactionDiffusionLib.Krylov` (Krylov's spaces, operators and cylinders) and,
for `ParabolicLp.IsC2Domain`, of `EllipticPDE.IsC2Domain` of PaperLib
(google-deepmind/formal-papers); the Solution states them again and identifies them with the
library definitions by unfolding.

Conventions. Krylov's functions are complex-valued (Preface, p. xv); points of `ℝ^{d+1}` are
`(t, x) ∈ ℝ × ℝ^d` with `ℝ^d = Fin d → ℝ`; equations hold almost everywhere, with the Sobolev
derivatives of `u` given as explicit data. In Chen's setting points are `(x, t)`,
`Q_T = Ω × (0, T]` and the dependence of the constants on `T^{-1}` is read as one constant for
all `T ≥ T₀`. Norms that may be infinite are taken in `[0, ∞]`.
-/

@[expose] public section

/-! ### Weak derivatives -/

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [MeasurableSpace E]

/-- `HasWeakLineDerivOn μ Ω u u' v`: `u'` is a weak derivative of `u` in the direction `v` on
the open set `Ω`, relative to `μ`: the codomain `F` is complete, `u` and `u'` are locally
integrable on `Ω`, and `∫ (∂_v φ) • u ∂μ = - ∫ φ • u' ∂μ` for every test function
`φ ∈ 𝓓(Ω, ℝ)` (smooth, with compact support contained in `Ω`). -/
def HasWeakLineDerivOn (μ : Measure E) (Ω : Opens E) (u u' : E → F) (v : E) : Prop :=
  CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn u' Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ = -∫ x, (φ : E → ℝ) x • u' x ∂μ

end TauCeti

/-! ### Chen's spaces and norms -/

noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Chen, Ch. 1, (1.1), p. 1: the parabolic distance**
`δ(X, Y) = max {|x − y|, |t − s|^{1/2}}` for `X = (x, t)`, `Y = (y, s)`. -/
def parabolicDist (X Y : E × ℝ) : ℝ :=
  max ‖X.1 - Y.1‖ (Real.sqrt |X.2 - Y.2|)

/-- **Chen, (3.10), p. 37:** `|f|_{0;Q} = sup_Q |f|` (valued in `[0, ∞]`). -/
def supNormOn (Q : Set (E × ℝ)) (f : E × ℝ → F) : ℝ≥0∞ :=
  ⨆ X ∈ Q, ‖f X‖ₑ

/-- **Chen, (3.10), p. 37:** `[f]_{α;Q} = sup_{X, Y ∈ Q, X ≠ Y} |f(X) − f(Y)| / δ(X, Y)^α`
(valued in `[0, ∞]`; `δ(X, Y) > 0` for `X ≠ Y`). -/
def holderSeminormOn (α : ℝ) (Q : Set (E × ℝ)) (f : E × ℝ → F) : ℝ≥0∞ :=
  ⨆ X ∈ Q, ⨆ Y ∈ Q, ⨆ (_ : X ≠ Y),
    ENNReal.ofReal (‖f X - f Y‖ / parabolicDist X Y ^ α)

/-- **Chen, (3.10), p. 37:** the time Hölder seminorm
`[f]^t_{β} = sup_{x ∈ Ω; t, τ ∈ I, t ≠ τ} |f(x, t) − f(x, τ)| / |t − τ|^β`
(Chen: `x ∈ Ω`, `t, τ ∈ [0, T]`). -/
def timeHolderSeminormOn (β : ℝ) (Ω : Set E) (I : Set ℝ) (f : E × ℝ → F) : ℝ≥0∞ :=
  ⨆ x ∈ Ω, ⨆ t ∈ I, ⨆ τ ∈ I, ⨆ (_ : t ≠ τ),
    ENNReal.ofReal (‖f (x, t) - f (x, τ)‖ / |t - τ| ^ β)

/-- **Chen, Ch. 1, Definition 1.3, p. 3, and (3.10), p. 37:** the norm of `C^α(Q̄; δ)`,
`|f|_{α;Q} = |f|_{0;Q} + [f]_{α;Q}`, `0 < α < 1`. -/
def holderNorm (α : ℝ) (Q : Set (E × ℝ)) (f : E × ℝ → F) : ℝ≥0∞ :=
  supNormOn Q f + holderSeminormOn α Q f

/-- **Chen, (3.11)–(3.12), p. 38, `k = 1`:** the norm of `C^{1+α,(1+α)/2}` on `Q = Ω × J`,
`|f|_{1+α;Q} = |f|_{0;Q} + Σ_i |D_i f|_{0;Q} + Σ_i [D_i f]_{α;Q} + [f]^t_{(1+α)/2}`, where the
time seminorm is taken over `x ∈ Ω`, `t, τ ∈ I` (Chen: `I = [0, T]`, `J = (0, T]`), and
`G i` stands for the spatial derivative `D_i f`. -/
def holderNormOnePlus {ι : Type*} [Fintype ι] (α : ℝ) (Ω : Set E) (J I : Set ℝ)
    (f : E × ℝ → F) (G : ι → E × ℝ → F) : ℝ≥0∞ :=
  supNormOn (Ω ×ˢ J) f + ∑ i, supNormOn (Ω ×ˢ J) (G i) +
    ∑ i, holderSeminormOn α (Ω ×ˢ J) (G i) + timeHolderSeminormOn ((1 + α) / 2) Ω I f

/-- **Chen, Definition 1.1, p. 16, `l = 2`, norm (1.3):**
`‖u‖_{W^{2,1}_p} = (‖u‖_p^p + Σ_i ‖D_i u‖_p^p + Σ_{i ≤ j} ‖D_i D_j u‖_p^p + ‖D_t u‖_p^p)^{1/p}`
(the second-order sum runs over multi-indices `|β| = 2`, i.e. pairs `i ≤ j`, p. 15). Here
`ux i = D_i u`, `uxx i j = D_j D_i u`, `ut = D_t u`, all norms in `L^p(μ)`. -/
def w21Norm {X : Type*} [MeasurableSpace X] {n : ℕ} (μ : Measure X) (p : ℝ) (u ut : X → F)
    (ux : Fin n → X → F) (uxx : Fin n → Fin n → X → F) : ℝ≥0∞ :=
  (eLpNorm u (ENNReal.ofReal p) μ ^ p + ∑ i, eLpNorm (ux i) (ENNReal.ofReal p) μ ^ p +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), eLpNorm (uxx i j) (ENNReal.ofReal p) μ ^ p +
      eLpNorm ut (ENNReal.ofReal p) μ ^ p) ^ (1 / p)

/-- **Chen, Definition 1.1, p. 16, `l = 2`:** `u ∈ W^{2,1}_p(Q)` with generalised (weak)
derivatives `ux i = D_i u`, `uxx i j = D_j D_i u`, `ut = D_t u` on the interior of `Q ⊆ ℝⁿ × ℝ`:
`u` and these derivatives are in `L^p(Q)`, and the integration-by-parts identities hold against
every test function supported in `interior Q` (`TauCeti.HasWeakLineDerivOn` in the directions
`(e_i, 0)` and `(0, 1)`). -/
def IsW21pSobolev {n : ℕ} (p : ℝ) (Q : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ) (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
    (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict Q) ∧
    (∀ i, MemLp (ux i) (ENNReal.ofReal p) (volume.restrict Q)) ∧
    (∀ i j, MemLp (uxx i j) (ENNReal.ofReal p) (volume.restrict Q)) ∧
    MemLp ut (ENNReal.ofReal p) (volume.restrict Q) ∧
    (∀ i, HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ u (ux i)
      (EuclideanSpace.single i 1, 0)) ∧
    (∀ i j, HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ (ux i) (uxx i j)
      (EuclideanSpace.single j 1, 0)) ∧
    HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ u ut (0, 1)

end ReactionDiffusionLib.ParabolicEmbedding

end

/-! ### Krylov's spaces, operators and cylinders -/

namespace ParabolicLp

section Krylov

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- **Krylov, p. 93 (with pp. xvi, 45).** The coefficients `a = (a^{ij}(t))` of the Chapter 4
operator: Lebesgue measurable in `t`, symmetric, and `κ|ξ|² ≤ a^{ij}(t) ξ^i ξ^j ≤ κ^{-1}|ξ|²`
for all `t ∈ ℝ`, `ξ ∈ ℝ^d`. (The standing assumption `κ ∈ (0,1)` is a hypothesis of each
theorem.) -/
def IsCh4Coeff (κ : ℝ) (a : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, AEMeasurable (fun t => a t i j) volume) ∧ (∀ t i j, a t i j = a t j i) ∧
  ∀ (t : ℝ) (ξ : Fin d → ℝ),
    κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a t i j * ξ i * ξ j ∧
      ∑ i, ∑ j, a t i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2

/-- **Krylov, p. 46.** `ℝ^{d+1}_T = {(t, x) ∈ ℝ^{d+1} : t > T}` for `T ∈ [−∞, ∞)`. -/
def halfSpace (d : ℕ) (T : WithBot ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  {z | T < (z.1 : WithBot ℝ)}

/-- `g` is bounded and continuous in `Ω` and extends to a function continuous in `Ω̄`
(Krylov, p. 46). -/
def IsBddContExtendsToClosure (Ω : Set (ℝ × (Fin d → ℝ))) (g : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  (∃ C : ℝ, ∀ z ∈ Ω, ‖g z‖ ≤ C) ∧ ContinuousOn g Ω ∧
    ∃ G : ℝ × (Fin d → ℝ) → ℂ, ContinuousOn G (closure Ω) ∧ Set.EqOn G g Ω

/-- **Krylov, p. 46: the class `C^{1,2}(Ω̄)`** (`r = 1`, `k = 0`), with the classical
derivatives as witnesses: at every point of `Ω`, `vt = ∂_t v`, `vx i = D_i v`,
`vxx i j = D_j D_i v = v_{x^i x^j}`; and `v`, `vt`, `vx i`, `vxx i j` are bounded and
continuous in `Ω` and extend to functions continuous in `Ω̄`. -/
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
`D_j D_i v n → uxx i j` in `L_p(Ω)` ("Cauchy in `L_p(Ω)`" read as convergence to the given
limit, `L_p` being complete). -/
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

/-- `u ∈ W^{1,2}_p(Ω)` (Krylov, Definition 2.2.1, p. 51, `r = 1`, `k = 0`). -/
def MemW12p (p : ENNReal) (Ω : Set (ℝ × (Fin d → ℝ))) (u : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  ∃ ut ux uxx, IsW12pSobolev p Ω u ut ux uxx

/-- **Krylov, Preface p. xvi and p. 8: the class `C^2(ℝ^d)`**, with the classical partial
derivatives as witnesses: `vx i` is `D_i v` and `vxx i j` is `D_j D_i v = v_{x^i x^j}`; `v`,
`vx i`, `vxx i j` are continuous and bounded on `ℝ^d` (finite `C^2` norm). -/
def IsC2Witness (v : (Fin d → ℝ) → ℂ) (vx : Fin d → (Fin d → ℝ) → ℂ)
    (vxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) : Prop :=
  (∀ i x, HasDerivAt (fun s : ℝ => v (Function.update x i s)) (vx i x) (x i)) ∧
  (∀ i j x, HasDerivAt (fun s : ℝ => vx i (Function.update x j s)) (vxx i j x) (x j)) ∧
  Continuous v ∧ (∀ i, Continuous (vx i)) ∧ (∀ i j, Continuous (vxx i j)) ∧
  (∃ C : ℝ, ∀ x, ‖v x‖ ≤ C) ∧ (∀ i, ∃ C : ℝ, ∀ x, ‖vx i x‖ ≤ C) ∧
  ∀ i j, ∃ C : ℝ, ∀ x, ‖vxx i j x‖ ≤ C

/-- **Krylov, Definitions 1.3.1–1.3.2 (pp. 8–9), `k = 2`, `Ω = ℝ^d`.** `u ∈ W^2_p(ℝ^d)` with
generalized derivatives `D_i u = ux i` and `D_j D_i u = uxx i j`: `u ∈ L_p` and there is a
defining sequence `v n ∈ C^2(ℝ^d)` with `‖v n‖_{W^2_p} < ∞` such that `v n → u`,
`D_i v n → ux i` and `D_j D_i v n → uxx i j` in `L_p(ℝ^d)`. -/
def IsW2pSobolev (p : ENNReal) (u : (Fin d → ℝ) → ℂ) (ux : Fin d → (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) : Prop :=
  MemLp u p volume ∧ (∀ i, MemLp (ux i) p volume) ∧ (∀ i j, MemLp (uxx i j) p volume) ∧
  ∃ (v : ℕ → (Fin d → ℝ) → ℂ) (vx : ℕ → Fin d → (Fin d → ℝ) → ℂ)
    (vxx : ℕ → Fin d → Fin d → (Fin d → ℝ) → ℂ),
    (∀ n, IsC2Witness (v n) (vx n) (vxx n)) ∧
    (∀ n, MemLp (v n) p volume ∧ (∀ i, MemLp (vx n i) p volume) ∧
      ∀ i j, MemLp (vxx n i j) p volume) ∧
    Tendsto (fun n => eLpNorm (v n - u) p volume) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun n => eLpNorm (vx n i - ux i) p volume) atTop (𝓝 0)) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (vxx n i j - uxx i j) p volume) atTop (𝓝 0)

/-- `u ∈ W^2_p = W^2_p(ℝ^d)` (Krylov, Definition 1.3.1, p. 8). -/
def MemW2p (p : ENNReal) (u : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ ux uxx, IsW2pSobolev p u ux uxx

/-- `Lu(t,x) = a^{ij}(t) u_{x^i x^j}(t,x)` (Krylov, p. 93, (1)), in terms of a matrix
`uxx i j = u_{x^i x^j}` of (Sobolev) second derivatives. -/
noncomputable def modelOp (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∑ i, ∑ j, (a z.1 i j : ℂ) * uxx i j z

/-- The elliptic operator `Lu(x) = a^{ij} u_{x^i x^j}(x)` with constant coefficients
(Krylov, Theorem 4.3.8(ii), p. 109). -/
noncomputable def constOp (A : Matrix (Fin d) (Fin d) ℝ) (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ i, ∑ j, (A i j : ℂ) * uxx i j x

/-- The pointwise norm `|u_xx| = (Σ_{i,j} |u_{x^i x^j}|²)^{1/2}` (Krylov, Preface, p. xiv:
"By `|D^n u(x)|` we mean any fixed norm of `D^n u(x)`"). -/
noncomputable def hessNorm {X : Type*} (uxx : Fin d → Fin d → X → ℂ) (z : X) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖uxx i j z‖ ^ 2)

/-- `B_r(x) = {y ∈ ℝ^d : |y − x| < r}`, `|·|` the Euclidean norm (Krylov, p. 87). -/
def euclBall (x : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {y | Real.sqrt (∑ i, (y i - x i) ^ 2) < r}

/-- **Krylov, p. 87.** The cylinder `Q_r(t,x) = (t, t + r²) × B_r(x)` (`Q_r = Q_r(0,0)` in
Chapter 4, p. 93). -/
def parabolicCylinder (r : ℝ) (z : ℝ × (Fin d → ℝ)) : Set (ℝ × (Fin d → ℝ)) :=
  Set.Ioo z.1 (z.1 + r ^ 2) ×ˢ euclBall z.2 r

/-- `∂_t u(z) = (d/ds) u(t + s, x)|_{s=0}` for `z = (t, x)` (Krylov, p. 45). -/
noncomputable def dTc (u : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  lineDeriv ℝ u z ((1 : ℝ), 0)

/-- `D_i u(z) = (d/ds) u(t, x + s e_i)|_{s=0}` for `z = (t, x)` (Krylov, Preface,
p. xiv). -/
noncomputable def dXc (u : ℝ × (Fin d → ℝ) → ℂ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  lineDeriv ℝ u z ((0 : ℝ), Pi.single i 1)

/-- `dXXc u i j = D_j D_i u = u_{x^i x^j}` (Krylov, Preface, p. xiv). -/
noncomputable def dXXc (u : ℝ × (Fin d → ℝ) → ℂ) (i j : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  lineDeriv ℝ (dXc u i) z ((0 : ℝ), Pi.single j 1)

end Krylov

/-! ### Bounded `C²` domains -/

section Domains

open Set

/-- The numeral `2` is at least two, as a named instance: with it, the numeral `2` in
`IsC2Domain` contains no automatically generated auxiliary proof. -/
theorem atLeastTwo_two : Nat.AtLeastTwo 2 := inferInstance

attribute [local instance high] atLeastTwo_two

/-- A bounded nonempty open domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) is of class `C²` if every boundary point
`x₀ ∈ ∂Ω` admits a local `C²` boundary-flattening diffeomorphism `(Φ, Ψ)` between open
neighbourhoods `U ∋ x₀` and `V` mapping `Ω ∩ U` onto `{y ∈ V | 0 < y₀}`. -/
def IsC2Domain {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
        (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

end Domains

end ParabolicLp

/-! ### The statements -/

namespace ParabolicLp

open MeasureTheory Set ReactionDiffusionLib.ParabolicEmbedding
open scoped NNReal ENNReal

open scoped ContDiff in
/-- **Krylov, Theorem 4.2.6 (p. 103).** "Let `ν ≥ 2` and `r ∈ (0,∞)` be some constants and let
`u ∈ C^∞_loc(ℝ^{d+1})` be such that `f := Lu + u_t` vanishes in `Q_{νr}`. Then there is a
constant `N = N(d,κ)` such that
`⨍_{Q_r} |u_xx(t,x) − (u_xx)_{Q_r}|² dxdt ≤ N ν^{−2} ⨍_{Q_{νr}} |u_xx|² dxdt`. (10)"
Here `L = a^{ij}(t)D_{ij}` with `a` as on p. 93 (`IsCh4Coeff`), `κ ∈ (0,1)`,
`Q_r = (0, r²) × B_r(0)`; `u` is complex valued and smooth, `u_t = dTc u`,
`u_{x^i x^j} = dXXc u i j`;
"vanishes in `Q_{νr}`" is read almost everywhere; `(u_xx)_{Q_r}` is the matrix of averages and
`|·|` is `hessNorm`; `N` is chosen after `d, κ` and before `a, ν, r, u`. -/
theorem krylov_thm_4_2_6 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν r : ℝ, 2 ≤ ν → 0 < r →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u →
        (∀ᵐ z ∂(volume.restrict (parabolicCylinder (ν * r) 0)),
          modelOp a (dXXc u) z + dTc u z = 0) →
        ⨍ z in parabolicCylinder r (0 : ℝ × (Fin d → ℝ)),
            hessNorm (fun i j z => dXXc u i j z - ⨍ w in parabolicCylinder r 0, dXXc u i j w) z ^ 2
          ≤ N * ν ^ (-2 : ℤ) * ⨍ z in parabolicCylinder (ν * r) 0, hessNorm (dXXc u) z ^ 2 := by
  sorry

/-- **Krylov, Theorem 4.3.8 (p. 109).** "Let `p ∈ (1,∞)`, `λ > 0`, `T ∈ [−∞,∞)`.
(i) Then for any `f ∈ L_p(ℝ^{d+1}_T)` there is a unique `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` such that
`Lu + u_t − λu = f`. (6) Furthermore, for an `N = N(d,κ,p)` and any `u ∈ W^{1,2}_p(ℝ^{d+1}_T)`
we have `‖u_t‖_{L_p} + ‖u_xx‖_{L_p} + λ‖u‖_{L_p} ≤ N‖Lu + u_t − λu‖_{L_p}`. (7)
(ii) Assume that the coefficients of `L` are independent of `t` (that is, they are constant).
Then for any `f ∈ L_p` there is a unique `u ∈ W^2_p` such that `Lu − λu = f`. Furthermore, for
an `N = N(d,κ,p)` and any `u ∈ W^2_p` we have `‖u_xx‖_{L_p} + λ‖u‖_{L_p} ≤ N‖Lu − λu‖_{L_p}`.
(8)" Here `L = a^{ij}(t)D_{ij}` with `a` as on p. 93 (`IsCh4Coeff`), `κ ∈ (0,1)`; each part has
its own constant `N`, chosen after `d, κ, p` and before `a`, `λ`, `T` and the data. -/
theorem krylov_thm_4_3_8 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) :
    (∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
        (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (halfSpace d T)) →
          ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
              modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
                modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) →
              u' =ᵐ[volume.restrict (halfSpace d T)] u) ∧
        ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
          eLpNorm ut p (volume.restrict (halfSpace d T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
              (volume.restrict (halfSpace d T))) ∧
    (∃ N : ℝ≥0, ∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 0 < lam →
        (∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
          ∃ u ux uxx, IsW2pSobolev p u ux uxx ∧
            (∀ᵐ x ∂volume, constOp A uxx x - (lam : ℂ) * u x = f x) ∧
            ∀ u' ux' uxx', IsW2pSobolev p u' ux' uxx' →
              (∀ᵐ x ∂volume, constOp A uxx' x - (lam : ℂ) * u' x = f x) →
              u' =ᵐ[volume] u) ∧
        ∀ u ux uxx, IsW2pSobolev p u ux uxx →
          eLpNorm (hessNorm uxx) p volume + ENNReal.ofReal lam * eLpNorm u p volume ≤
            (N : ℝ≥0∞) * eLpNorm (fun x => constOp A uxx x - (lam : ℂ) * u x) p volume) := by
  sorry

/-- **Krylov, Theorem 4.3.12 (p. 111).** "Let `p, q ∈ (1,∞)`, `λ > 0`, `T ∈ [−∞,∞)`.
(i) If `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` and `Lu + u_t − λu ∈ L_q(ℝ^{d+1}_T)`, then
`u ∈ W^{1,2}_q(ℝ^{d+1}_T)`. (ii) Assume that the coefficients of `L` are independent of `t`,
`u ∈ W^2_p`, and `Lu − λu ∈ L_q`. Then `u ∈ W^2_q`." Here `L = a^{ij}(t)D_{ij}` with `a` as on
p. 93 (`IsCh4Coeff`), `κ ∈ (0,1)`; `Lu + u_t − λu` and `Lu − λu` are formed with the Sobolev
derivatives of `u`. -/
theorem krylov_thm_4_3_12 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p q : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (hq : 1 < q) (hq' : q < ∞) {lam : ℝ} (hlam : 0 < lam) :
    (∀ (T : WithBot ℝ) (a : ℝ → Matrix (Fin d) (Fin d) ℝ), IsCh4Coeff κ a →
      ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev p (halfSpace d T) u ut ux uxx →
        MemLp (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) q
          (volume.restrict (halfSpace d T)) →
        MemW12p q (halfSpace d T) u) ∧
    (∀ A : Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ (u : (Fin d → ℝ) → ℂ) (ux : Fin d → (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ),
        IsW2pSobolev p u ux uxx →
        MemLp (fun x => constOp A uxx x - (lam : ℂ) * u x) q volume →
        MemW2p q u) := by
  sorry

/-- **Parabolic Sobolev embedding on a bounded `C²` cylinder:**
`W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)` (Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II, Lemma 3.3,
p. 80, the second (unnumbered) inequality). In the formulation of Chen, Ch. 2, Theorem 3.4,
p. 38: "Let `u ∈ W^{2,1}_p(Q_T)`, `∂Ω ∈ C²`. Then, when `m = 2 − (n+2)/p` is not an integer,
`u ∈ C^{m,m/2}(Q̄_T)` and `|u|_{m;Q_T} ≤ C ‖u‖_{W^{2,1}_p(Q_T)}` (3.13), where `C` depends only
on `n, p, ∂Ω, (diam Ω)^{-1}, T^{-1}`."
Here `Q_T = Ω × (0, T]`, `1 ≤ p`, `m > 0` (the range in which `C^{m,m/2}` is defined). The
conclusion is: a representative `U = u` a.e. on `Q_T`, continuous on `Q̄_T`, with finite norm
(3.13): `|U|_{0} + [U]_{m}` for `0 < m < 1`, and for `1 < m < 2` the `k = 1`, `α = m − 1` norm
(3.12), with spatial derivatives `G i = D_i U` at every point of `Q_T`. -/
theorem parabolic_sobolev_embedding {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC2Domain hn Ω) {p : ℝ} (hp : 1 ≤ p)
    (hm0 : 0 < 2 - (n + 2 : ℝ) / p) (hmZ : ∀ k : ℤ, 2 - (n + 2 : ℝ) / p ≠ k)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        ∃ U : EuclideanSpace ℝ (Fin n) × ℝ → ℂ,
          ContinuousOn U (closure (Ω ×ˢ Ioc 0 T)) ∧
          U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∧
          (2 - (n + 2 : ℝ) / p < 1 →
            holderNorm (2 - (n + 2 : ℝ) / p) (Ω ×ˢ Ioc 0 T) U ≤
              C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) ∧
          (1 < 2 - (n + 2 : ℝ) / p →
            ∃ G : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ,
              (∀ i, ∀ X ∈ Ω ×ˢ Ioc 0 T,
                HasDerivAt (fun s : ℝ => U (X.1 + s • EuclideanSpace.single i 1, X.2))
                  (G i X) 0) ∧
              holderNormOnePlus (1 - (n + 2 : ℝ) / p) Ω (Ioc 0 T) (Icc 0 T) U G ≤
                C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) := by
  sorry

/-- **Parabolic Sobolev embedding on the whole space** (a formulation of the classical embedding
with Chen's norms). For `p > d + 2` and `α = 1 − (d+2)/p`, every `u ∈ W^{1,2}_p(ℝ^{d+1})` in
Krylov's sense (`IsW12pSobolev`, time first) has a continuous representative
`U(x, t) = u(t, x)` a.e. (space first, as in Chen) with classical spatial derivatives
`G j = D_j U` everywhere and `|U|_{1+α;ℝ^{d+1}} ≤ C(d, p) ‖u‖_{W^{2,1}_p(ℝ^{d+1})}`, the norm
(3.12) over all of `ℝ^{d+1}` with the parabolic distance of Chen, Ch. 1, (1.1), and the norm
(1.3). The spatial variable lives in `Fin d → ℝ` with Mathlib's sup norm, which is equivalent to
Chen's Euclidean `|x − y|` in (1.1); the constant absorbs the difference. -/
theorem parabolic_sobolev_embedding_wholeSpace {d : ℕ} {p : ℝ} (hp : (d : ℝ) + 2 < p) :
    ∃ C : ℝ≥0, ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx →
      ∃ (U : (Fin d → ℝ) × ℝ → ℂ) (G : Fin d → (Fin d → ℝ) × ℝ → ℂ),
        Continuous U ∧ (∀ᵐ z ∂volume, U (z.2, z.1) = u z) ∧
        (∀ j (X : (Fin d → ℝ) × ℝ),
          HasDerivAt (fun s : ℝ => U (X.1 + s • Pi.single j 1, X.2)) (G j X) 0) ∧
        holderNormOnePlus (1 - (d + 2 : ℝ) / p) univ univ univ U G ≤
          C * w21Norm volume p u ut ux uxx := by
  sorry

/-- **Parabolic Sobolev embedding for the gradient on a bounded `C²` cylinder.** In the
formulation of Chen, Ch. 2, Theorem 2.3 (1), p. 29: "Let `u ∈ W^{2,1}_p(Q_T)`, `p ≥ 1`, `n ≥ 2`,
`∂Ω ∈ C²`. Then, when `p < n + 2`, for `q = (n+2)p/(n+2−p)`,
`‖Du‖_{L^q(Q_T)} ≤ C‖u‖_{W^{2,1}_p(Q_T)}` (2.21), where `C` depends on `n, p, ∂Ω,
(diam Ω)^{-1}` and `T^{-1}`." Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II, Lemma 3.3, (3.15)
with `r = 0`, `s = 1`, `l = 1`, gives the same bound on domains with a cone condition.
Here `Q_T = Ω × (0, T]`, `n ≥ 1`, and `‖Du‖_{L^q} = (Σ_i ‖D_i u‖_{L^q}^q)^{1/q}`. -/
theorem parabolic_sobolev_embedding_gradient {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω) {p : ℝ}
    (hp : 1 ≤ p) (hpn : p < n + 2) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        (∑ i, eLpNorm (ux i) (ENNReal.ofReal ((n + 2) * p / (n + 2 - p)))
              (volume.restrict (Ω ×ˢ Ioc 0 T)) ^ ((n + 2) * p / (n + 2 - p))) ^
            (1 / ((n + 2) * p / (n + 2 - p))) ≤
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx := by
  sorry

/-- **Parabolic Sobolev embedding into `L^{q̃}` on a bounded `C²` cylinder.** In the formulation
of Chen, Ch. 2, Theorem 2.3 (2), p. 29: "Let `u ∈ W^{2,1}_p(Q_T)`, `p ≥ 1`, `n ≥ 2`,
`∂Ω ∈ C²`. Then, when `p < (n + 2)/2`, for `q̃ = (n+2)p/(n+2−2p)`,
`‖u‖_{L^q̃(Q_T)} ≤ C‖u‖_{W^{2,1}_p(Q_T)}` (2.22), where `C` depends on `n, p, ∂Ω,
(diam Ω)^{-1}` and `T^{-1}`." Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II, Lemma 3.3, (3.15)
with `r = 0`, `s = 0`, `l = 1`, gives the same bound on domains with a cone condition.
Here `Q_T = Ω × (0, T]` and `n ≥ 1`. -/
theorem parabolic_sobolev_embedding_lp {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2Domain hn Ω) {p : ℝ}
    (hp : 1 ≤ p) (hpn : p < (n + 2) / 2) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
        (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        eLpNorm u (ENNReal.ofReal ((n + 2) * p / (n + 2 - 2 * p)))
            (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx := by
  sorry

end ParabolicLp

end
