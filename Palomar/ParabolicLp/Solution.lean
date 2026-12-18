/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.Theorem4_2_6
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.Theorem4_3_8
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.Theorem4_3_12
public import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
public import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingWholeSpace
public import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingGradient
public import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingLp

/-!
# Parabolic `L_p` theory: proofs

Each theorem of `Palomar.ParabolicLp.Challenge` is the sealed theorem of the same name in
`ReactionDiffusionLib.Krylov` or `ReactionDiffusionLib.ParabolicEmbedding`.
`TauCeti.HasWeakLineDerivOn` and the definitions of `ReactionDiffusionLib.ParabolicEmbedding` are
imported from the libraries unchanged; Comparator checks that they are identical to the
Challenge's. The definitions of the namespace `ParabolicLp` below are the Challenge's, in the
same order; they have the bodies of the library definitions of the same names in
`ReactionDiffusionLib.Krylov`, and the library theorems apply to them by unfolding.
`ParabolicLp.IsC2Domain` has the body of PaperLib's `EllipticPDE.IsC2Domain`
(`ParabolicLp.IsC2Domain.toEllipticPDE`).
-/

@[expose] public section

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

/-- `IsC2Domain` is PaperLib's `EllipticPDE.IsC2Domain` (the same body). -/
theorem IsC2Domain.toEllipticPDE {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsC2Domain hn Ω) : EllipticPDE.IsC2Domain hn Ω :=
  (EllipticPDE.isC2Domain_iff hn Ω).2 h

open scoped ContDiff in
theorem krylov_thm_4_2_6 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν r : ℝ, 2 ≤ ν → 0 < r →
      ∀ u : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ u →
        (∀ᵐ z ∂(volume.restrict (parabolicCylinder (ν * r) 0)),
          modelOp a (dXXc u) z + dTc u z = 0) →
        ⨍ z in parabolicCylinder r (0 : ℝ × (Fin d → ℝ)),
            hessNorm (fun i j z => dXXc u i j z - ⨍ w in parabolicCylinder r 0, dXXc u i j w) z ^ 2
          ≤ N * ν ^ (-2 : ℤ) * ⨍ z in parabolicCylinder (ν * r) 0, hessNorm (dXXc u) z ^ 2 :=
  ReactionDiffusionLib.Krylov.krylov_thm_4_2_6 d hκ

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
            (N : ℝ≥0∞) * eLpNorm (fun x => constOp A uxx x - (lam : ℂ) * u x) p volume) :=
  ReactionDiffusionLib.Krylov.krylov_thm_4_3_8 d hκ hp hp'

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
        MemW2p q u) :=
  ReactionDiffusionLib.Krylov.krylov_thm_4_3_12 d hκ hp hp' hq hq' hlam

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
                C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) :=
  ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding hn
    hΩ.toEllipticPDE hp hm0 hmZ hT₀

theorem parabolic_sobolev_embedding_wholeSpace {d : ℕ} {p : ℝ} (hp : (d : ℝ) + 2 < p) :
    ∃ C : ℝ≥0, ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx →
      ∃ (U : (Fin d → ℝ) × ℝ → ℂ) (G : Fin d → (Fin d → ℝ) × ℝ → ℂ),
        Continuous U ∧ (∀ᵐ z ∂volume, U (z.2, z.1) = u z) ∧
        (∀ j (X : (Fin d → ℝ) × ℝ),
          HasDerivAt (fun s : ℝ => U (X.1 + s • Pi.single j 1, X.2)) (G j X) 0) ∧
        holderNormOnePlus (1 - (d + 2 : ℝ) / p) univ univ univ U G ≤
          C * w21Norm volume p u ut ux uxx :=
  ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_wholeSpace hp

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
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx :=
  ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_gradient hn
    hΩ.toEllipticPDE hp hpn hT₀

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
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx :=
  ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_lp hn
    hΩ.toEllipticPDE hp hpn hT₀

end ParabolicLp

end
