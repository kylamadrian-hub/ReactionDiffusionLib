/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ChartNormalisation
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.FlatBoundaryCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.RobinPiece
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.OperatorPullback
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Lift.Multipliers
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.DataClassG
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.FlatPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.PushForwardCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.BoundaryValue
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Oblique
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaRW
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.InverseFamily

/-!
# The boundary condition of the back-transport

The reverse normalisation, the boundary condition transported back to the original
coordinates, the inverse Robin gauge applied to a Neumann solution, and the boundary chain.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* From the normalised boundary condition back to the flattened one
* The reverse normalisation for every `T ∈ [−∞, ∞)`
* The boundary condition transported back to the original coordinates
* The boundary chain of the back-transport
* The inverse Robin gauge applied to a Neumann solution
* The chart-normalised coefficients on the cut-off set
* The boundary chain of the back-transport, wired to the chart normalisation

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## From the normalised boundary condition back to the flattened one

The forward step `exists_normalised_flat_bdry` passes from the flattened condition
`W̊(Σ_i F_i D_i v + γ̂ v − g)` to the normalised condition, whose coefficients are `s` times the
boundary values of `F_i`, `γ̂` (`s = ±1`). The back-transport needs the converse.

* `isW01pZero_of_bdryVal`: the converse of `isW01pZero_bdryVal`: for global coefficients
  (continuous, bounded, Lipschitz in `y`), `W̊(Σ_i (β_i)|_{y_k=0} D_i v + γ|_{y_k=0} v − g)`
  implies `W̊(Σ_i β_i D_i v + γ v − g)` on `{t > T, y_k > 0}`: the differences
  `(β_i − β_i|_{y_k=0}) D_i v` and `(γ − γ|_{y_k=0}) v` are in `W̊^{0,1}_p`
  (`isW01pZero_sub_bdryVal_mul`).
* `isW01pZero_flat_of_normalised`: if `W̊(Σ_i A_i D_i v + m v − s g)` with `s² = 1` and, at every
  point where `v` or `Dv` does not vanish, `A_i = s F_i|_{y_k=0}` and `m = s γ̂|_{y_k=0}`, then
  `W̊(Σ_i F_i D_i v + γ̂ v − g)`.

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems).
- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Boundary values back to the coefficients** (converse of `isW01pZero_bdryVal`). -/
theorem isW01pZero_of_bdryVal {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) v vt vx vxx)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ}
    (hβc : ∀ i, Continuous (β i)) (hβK : ∀ i z, |β i z| ≤ K)
    (hβL : ∀ i t (x y : Fin d → ℝ), |β i (t, x) - β i (t, y)| ≤ L * ‖x - y‖)
    (hγc : Continuous γ) (hγK : ∀ z, |γ z| ≤ K)
    (hγL : ∀ t (x y : Fin d → ℝ), |γ (t, x) - γ (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    {g : ℝ × (Fin d → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (bdryVal k (β i) z : ℂ) * vx i z + (bdryVal k γ z : ℂ) * v z - g z) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z := by
  have h1 : IsW01pZero p (neumannCyl k (T : WithBot ℝ)) fun z =>
      ∑ i, ((β i z - bdryVal k (β i) z : ℝ) : ℂ) * vx i z :=
    IsW01pZero.finset_sum _ fun i _ => isW01pZero_sub_bdryVal_mul hp1 hp k T (hv.2.2.1 i)
      (fun j => hv.2.2.2.1 i j) (Assembly.IsW12pSobolev.exists_smooth_seq_dx_neumannCyl hp1 hp
        T hv i) (hβc i) (hβK i) hL0 (hβL i)
  have h2 : IsW01pZero p (neumannCyl k (T : WithBot ℝ)) fun z =>
      ((γ z - bdryVal k γ z : ℝ) : ℂ) * v z :=
    isW01pZero_sub_bdryVal_mul hp1 hp k T hv.1 hv.2.2.1
      (Assembly.IsW12pSobolev.exists_smooth_seq_neumannCyl hp1 hp T hv) hγc hγK hL0 hγL
  have H := hB.add' (h1.add' h2)
  refine H.congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Complex.ofReal_sub]
  rw [← sub_eq_zero]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- **The normalised condition back to the flattened one.** `v ∈ W^{1,2}_p(Q_T)`,
`W̊(Σ_i A_i D_i v + m v − s g)` with `s² = 1`; global coefficients `F_i`, `γ̂` (continuous,
bounded, Lipschitz in `y`); at each point of `Q_T` either `A_i = s F_i|_{y_k=0}` and
`m = s γ̂|_{y_k=0}`, or `v` and `Dv` vanish. Then `W̊(Σ_i F_i D_i v + γ̂ v − g)`. -/
theorem isW01pZero_flat_of_normalised {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    (T : ℝ) {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) v vt vx vxx)
    {F : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ}
    (hFc : ∀ i, Continuous (F i)) (hFK : ∀ i z, |F i z| ≤ K)
    (hFL : ∀ i t (x y : Fin d → ℝ), |F i (t, x) - F i (t, y)| ≤ L * ‖x - y‖)
    (hγc : Continuous γ) (hγK : ∀ z, |γ z| ≤ K)
    (hγL : ∀ t (x y : Fin d → ℝ), |γ (t, x) - γ (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    {s : ℝ} (hs : s * s = 1) {A : Fin d → ℝ × (Fin d → ℝ) → ℝ} {m : ℝ × (Fin d → ℝ) → ℝ}
    {g : ℝ × (Fin d → ℝ) → ℂ}
    (hagree : ∀ z ∈ neumannCyl k (T : WithBot ℝ),
      ((∀ i, A i z = s * bdryVal k (F i) z) ∧ m z = s * bdryVal k γ z) ∨
        (v z = 0 ∧ ∀ i, vx i z = 0))
    (hN : IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (A i z : ℂ) * vx i z + (m z : ℂ) * v z - (s : ℂ) * g z) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (F i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z := by
  have hs' : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hs
  have h1 := hN.smul (s : ℂ)
  have h2 : IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (bdryVal k (F i) z : ℂ) * vx i z + (bdryVal k γ z : ℂ) * v z - g z := by
    refine h1.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k _)] with z hz
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases hagree z hz with ⟨hA, hm⟩ | ⟨hv0, hvx0⟩
    · simp only [hA, hm, Complex.ofReal_mul, Finset.mul_sum, mul_add, mul_sub]
      have e : ∀ x : ℂ, (s : ℂ) * ((s : ℂ) * x) = x := fun x => by
        rw [← mul_assoc, hs', one_mul]
      have e2 : ∀ (x y : ℂ), (s : ℂ) * ((s : ℂ) * x * y) = x * y := fun x y => by
        rw [mul_assoc, e]
      simp only [e, e2]
    · simp [hv0, hvx0, ← mul_assoc, hs']
  exact isW01pZero_of_bdryVal hp1 hp k T hv hFc hFK hFL hγc hγK hγL hL0 h2

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The reverse normalisation for every `T ∈ [−∞, ∞)`

`isW01pZero_of_bdryVal` and `isW01pZero_flat_of_normalised` (`ReverseNormal`) are stated on
`Q_T = {t > T, x_k > 0}` with `T ∈ ℝ`. This section gives the same statements for every
`T : WithBot ℝ` (`isW01pZero_of_bdryVal_all`, `isW01pZero_flat_of_normalised_all`); for `T = −∞`
the cylinder is the half-space `{x_k > 0}` (`HalfSpaceOblique.neumannCyl_bot`), with the smooth
approximations `BoundaryStraightening.IsW12pSobolev.exists_smooth_seq`, `…_dx` and the half-space
form
`isW01pZero_sub_bdryVal_mul_halfCyl` of the boundary-value lemma (as in `isW01pZero_bdryVal_all`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Boundary values back to the coefficients, every `T : WithBot ℝ`.** -/
theorem isW01pZero_of_bdryVal_all {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k T) v vt vx vxx)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ}
    (hβc : ∀ i, Continuous (β i)) (hβK : ∀ i z, |β i z| ≤ K)
    (hβL : ∀ i t (x y : Fin d → ℝ), |β i (t, x) - β i (t, y)| ≤ L * ‖x - y‖)
    (hγc : Continuous γ) (hγK : ∀ z, |γ z| ≤ K)
    (hγL : ∀ t (x y : Fin d → ℝ), |γ (t, x) - γ (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    {g : ℝ × (Fin d → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k T)
      fun z => ∑ i, (bdryVal k (β i) z : ℂ) * vx i z + (bdryVal k γ z : ℂ) * v z - g z) :
    IsW01pZero p (neumannCyl k T)
      fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z := by
  induction T using WithBot.recBotCoe with
  | coe T => exact isW01pZero_of_bdryVal hp1 hp k T hv hβc hβK hβL hγc hγK hγL hL0 hB
  | bot =>
    rw [HalfSpaceOblique.neumannCyl_bot] at hv hB ⊢
    have h1 : IsW01pZero p (BoundaryStraightening.halfCyl k) fun z =>
        ∑ i, ((β i z - bdryVal k (β i) z : ℝ) : ℂ) * vx i z :=
      IsW01pZero.finset_sum _ fun i _ => isW01pZero_sub_bdryVal_mul_halfCyl hp1 hp k
        (hv.2.2.1 i) (fun j => hv.2.2.2.1 i j)
        (BoundaryStraightening.IsW12pSobolev.exists_smooth_seq_dx hp1 hp hv i) (hβc i) (hβK i) hL0
            (hβL i)
    have h2 : IsW01pZero p (BoundaryStraightening.halfCyl k) fun z =>
        ((γ z - bdryVal k γ z : ℝ) : ℂ) * v z :=
      isW01pZero_sub_bdryVal_mul_halfCyl hp1 hp k hv.1 hv.2.2.1
        (BoundaryStraightening.IsW12pSobolev.exists_smooth_seq hp1 hp hv) hγc hγK hL0 hγL
    have H := hB.add' (h1.add' h2)
    refine H.congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, Complex.ofReal_sub]
    rw [← sub_eq_zero]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring

/-- **The normalised condition back to the flattened one, every `T : WithBot ℝ`**
(`isW01pZero_flat_of_normalised` for `T = −∞` included). -/
theorem isW01pZero_flat_of_normalised_all {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k T) v vt vx vxx)
    {F : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ}
    (hFc : ∀ i, Continuous (F i)) (hFK : ∀ i z, |F i z| ≤ K)
    (hFL : ∀ i t (x y : Fin d → ℝ), |F i (t, x) - F i (t, y)| ≤ L * ‖x - y‖)
    (hγc : Continuous γ) (hγK : ∀ z, |γ z| ≤ K)
    (hγL : ∀ t (x y : Fin d → ℝ), |γ (t, x) - γ (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    {s : ℝ} (hs : s * s = 1) {A : Fin d → ℝ × (Fin d → ℝ) → ℝ} {m : ℝ × (Fin d → ℝ) → ℝ}
    {g : ℝ × (Fin d → ℝ) → ℂ}
    (hagree : ∀ z ∈ neumannCyl k T,
      ((∀ i, A i z = s * bdryVal k (F i) z) ∧ m z = s * bdryVal k γ z) ∨
        (v z = 0 ∧ ∀ i, vx i z = 0))
    (hN : IsW01pZero p (neumannCyl k T)
      fun z => ∑ i, (A i z : ℂ) * vx i z + (m z : ℂ) * v z - (s : ℂ) * g z) :
    IsW01pZero p (neumannCyl k T)
      fun z => ∑ i, (F i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z := by
  have hs' : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hs
  have h1 := hN.smul (s : ℂ)
  have h2 : IsW01pZero p (neumannCyl k T)
      fun z => ∑ i, (bdryVal k (F i) z : ℂ) * vx i z + (bdryVal k γ z : ℂ) * v z - g z := by
    refine h1.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k _)] with z hz
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases hagree z hz with ⟨hA, hm⟩ | ⟨hv0, hvx0⟩
    · simp only [hA, hm, Complex.ofReal_mul, Finset.mul_sum, mul_add, mul_sub]
      have e : ∀ x : ℂ, (s : ℂ) * ((s : ℂ) * x) = x := fun x => by
        rw [← mul_assoc, hs', one_mul]
      have e2 : ∀ (x y : ℂ), (s : ℂ) * ((s : ℂ) * x * y) = x * y := fun x y => by
        rw [mul_assoc, e]
      simp only [e, e2]
    · simp [hv0, hvx0, ← mul_assoc, hs']
  exact isW01pZero_of_bdryVal_all hp1 hp k T hv hFc hFK hFL hγc hγK hγL hL0 h2

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The boundary condition transported back to the original coordinates

The forward boundary transports of the boundary piece (`isW01pZero_flat_bdry`: original →
flattened; `isW01pZero_straight_bdry`: flattened → straightened) are stated in one direction.
The back-transport of a flat solution runs them in reverse.

* Reverse straightening. For a `C^{1,1}` family `Φ′` (in the application the inverse family
  `invFam Φ̃` of the straightening) and coefficients `a_i` with
  `Σ_i a_i D_iΦ′^k = δ_{k j₀}` (`sum_mul_dPhiT_eq`), the first-order expression
  `Σ_i a_i D_i(U ∘ Ψ̃′)` equals `(D_{j₀} U) ∘ Ψ̃′` (`sum_mul_chainDXT_eq`). For the inverse family
  the coefficients are `a_i(t, y) = (D_xΦ(t, Φ′(t, y)) e_{j₀})_i`
  (`sum_mul_dPhiT_DinvFam_eq`, `D_xΦ` invertible). Hence a Robin condition
  `W̊(D_0U + m U − G)` on `Q_T` becomes `W̊(Σ_i a_i D_i u + (m ∘ Ψ̃′) u − G ∘ Ψ̃′)` for
  `u = U ∘ Ψ̃′` (`isW01pZero_straight_bdry_inv`, every `T : WithBot ℝ`).
* Reverse flattening. With `R(y) = DΨ(y)⁻¹` and `Ψ ∘ Φ = id` on the chart, the flattened
  expression `Σ_i F_i D_i v + (γ ∘ Ψ) v − g` (`F_i = flatCoeff β Ψ DΨ i`) composed with
  `(t, x) ↦ (t, Φ x)` is the original oblique expression `Σ_m β_m D_m(v ∘ Φ) + γ (v ∘ Φ) − g ∘ Φ`
  (`flat_bdry_expr_comp_eq`). Hence the flattened condition on `{t > T, y_k > 0}` gives the
  original one on `Q_T = parabolicCyl Ω T` (`isW01pZero_bdry_of_flat`, every `T`), for data
  supported in a compact set of the chart.

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary flattening) and Section 6.7 (oblique derivative
  problems).
- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Reverse straightening -/

/-- **The first-order expression of a composition.** If `Σ_i a_i D_iΦ′^k = δ_{k j₀}` at `z`,
then `Σ_i a_i D_i(U ∘ Ψ̃′)(z) = D_{j₀}U(Ψ̃′ z)`. -/
theorem sum_mul_chainDXT_eq {Φ' : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ' : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (a : Fin d → ℝ × (Fin d → ℝ) → ℝ) (j₀ : Fin d) {z : ℝ × (Fin d → ℝ)}
    (ha : ∀ k, ∑ i, a i z * dPhiT DΦ' i k z = if k = j₀ then 1 else 0) :
    ∑ i, (a i z : ℂ) * chainDXT Ux Φ' DΦ' i z = Ux j₀ (timeMap Φ' z) := by
  simp only [chainDXT, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ k, ∑ i, (a i z : ℂ) * (Ux k (timeMap Φ' z) * (dPhiT DΦ' i k z : ℂ)) =
      Ux k (timeMap Φ' z) * ((∑ i, a i z * dPhiT DΦ' i k z : ℝ) : ℂ) := by
    intro k
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [e, ha]
  rw [Finset.sum_eq_single j₀ (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- **The coefficients for the inverse family.** If `D_xΦ(t, x)` is invertible for all
`(t, x)`, then `a_i(t, y) = (D_xΦ(t, Φ′(t, y)) e_{j₀})_i`, `Φ′ = invFam Φ`, satisfies
`Σ_i a_i D_iΦ′^k = δ_{k j₀}` for the derivative `DinvFam` of the inverse family. -/
theorem sum_mul_dPhiT_DinvFam_eq {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hinv : ∀ t x, (DΦ t x).IsInvertible) (j₀ : Fin d) (z : ℝ × (Fin d → ℝ)) (k : Fin d) :
    ∑ i, DΦ z.1 (invFam Φ z.1 z.2) (Pi.single j₀ 1) i * dPhiT (DinvFam DΦ Φ) i k z =
      if k = j₀ then 1 else 0 := by
  set A := DΦ z.1 (invFam Φ z.1 z.2)
  set w : Fin d → ℝ := A (Pi.single j₀ 1)
  have hw : w = ∑ i, w i • (Pi.single i 1 : Fin d → ℝ) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : DinvFam DΦ Φ z.1 z.2 w = Pi.single j₀ 1 :=
    (hinv z.1 (invFam Φ z.1 z.2)).inverse_apply_self _
  have h2 : DinvFam DΦ Φ z.1 z.2 w =
      ∑ i, w i • DinvFam DΦ Φ z.1 z.2 (Pi.single i 1) := by
    conv_lhs => rw [hw]
    simp [map_sum, map_smul]
  have h3 := congrFun (h1.symm.trans h2) k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  simp only [dPhiT]
  rw [← h3, Pi.single_apply]

/-- **Reverse straightening of the Robin condition.** `Φ′` a sign-preserving `C^{1,1}` family,
`U` on `Q_T` (any `T : WithBot ℝ`) with `W̊(D_0U + m U − G)`, and coefficients `a_i`
with `Σ_i a_i D_iΦ′^k = δ_{k0}` on `Q_T`. Then for `u = U ∘ Ψ̃′`:
`W̊(Σ_i a_i D_i u + (m ∘ Ψ̃′) u − G ∘ Ψ̃′)` on `Q_T`. -/
theorem isW01pZero_straight_bdry_inv {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (T : WithBot ℝ) {Φ' Φt' : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ' : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {K L : ℝ≥0}
    {M H : ℝ} (hfam : IsC11Family Φ' DΦ' Φt' K L M H) (hΦk : ∀ t x, 0 < Φ' t x 0 ↔ 0 < x 0)
    {U G : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {m : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hB : IsW01pZero p (neumannCyl 0 T) fun z => Ux 0 z + (m z : ℂ) * U z - G z)
    (a : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (ha : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, ∀ k,
      ∑ i, a i z * dPhiT DΦ' i k z = if k = 0 then 1 else 0) :
    IsW01pZero p (neumannCyl 0 T) fun z =>
      ∑ i, (a i z : ℂ) * chainDXT Ux Φ' DΦ' i z + (m (timeMap Φ' z) : ℂ) * U (timeMap Φ' z) -
        G (timeMap Φ' z) := by
  have h1 := IsW01pZero.comp_timeMap_neumannCyl hp1 hp hB hfam hΦk
  refine h1.congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 T)] with z hz
  rw [sum_mul_chainDXT_eq Ux a 0 (ha z hz)]

/-! ### Reverse flattening -/

/-- **The flattened expression composed with the inverse chart.** If `Ψ(Φ x) = x` and
`Φ ∘ Ψ = id` near `Φ x`, then at `(t, Φ x)` the flattened boundary expression equals the
original oblique expression of `v ∘ Φ` at `(t, x)`. -/
theorem flat_bdry_expr_comp_eq {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) (v g : ℝ × (Fin d → ℝ) → ℂ) (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (t : ℝ) {x : Fin d → ℝ} (hΨΦ : Ψ (Φ x) = x) (hloc : ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y) :
    ∑ i, (flatCoeff β Ψ DΨ i (t, Φ x) : ℂ) * vx i (t, Φ x) +
        (γ (spaceMap Ψ (t, Φ x)) : ℂ) * v (t, Φ x) - g (t, Φ x) =
      ∑ m, (β m (t, x) : ℂ) * chainDX vx Φ DΦ m (t, x) + (γ (t, x) : ℂ) * v (spaceMap Φ (t, x)) -
        g (spaceMap Φ (t, x)) := by
  have hR : invCoeff DΨ (Φ x) = Matrix.of fun m i => dPhi DΦ m i (Ψ (Φ x)) :=
    invCoeff_eq_of_comp (comp_eq_id_of_eventually hΨ hΦ hloc)
  rw [hΨΦ] at hR
  simp only [flatCoeff, hR, Matrix.of_apply, chainDX, spaceMap, hΨΦ]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **Reverse flattening of the oblique condition.** Let `Φ` be a global `C^{1,1}`
antilipschitz chart (curved → flat) with derivative `DΦ`, `Ψ` the flat → curved chart, `U` open
with `Ψ ∘ Φ = id` on `U` and `Φ ∘ Ψ = id` near `Φ(U)`, `S ⊆ U` compact, and
`(t, Φ x) ∈ N_T ↔ (t, x) ∈ Q_T` for `x ∈ U` (`N_T = neumannCyl k T`, `Q_T = parabolicCyl Ω T`).
If the flattened condition `W̊(Σ_i F_i D_i v + (γ ∘ Ψ) v − g)` holds on `N_T` and `v`, `D v`, `g`
vanish at `(t, Φ y)` for `y ∉ S`, then the oblique condition
`W̊(Σ_m β_m D_m(v ∘ Φ) + γ (v ∘ Φ) − g ∘ Φ)` holds on `Q_T`. -/
theorem isW01pZero_bdry_of_flat {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : WithBot ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {v g : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ)
    {U S : Set (Fin d → ℝ)} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hΨΦ : ∀ x ∈ U, Ψ (Φ x) = x) (hloc : ∀ x ∈ U, ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y)
    (hflat : ∀ t, ∀ x ∈ U, (t, Φ x) ∈ neumannCyl k T ↔ (t, x) ∈ parabolicCyl Ω T)
    (hsupp : ∀ t y, y ∉ S → v (t, Φ y) = 0 ∧ (∀ i, vx i (t, Φ y) = 0) ∧ g (t, Φ y) = 0)
    (hB : IsW01pZero p (neumannCyl k T) fun z =>
      ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * vx i z + (γ (spaceMap Ψ z) : ℂ) * v z - g z) :
    IsW01pZero p (parabolicCyl Ω T) fun z =>
      ∑ m, (β m z : ℂ) * chainDX vx Φ DΦ m z + (γ z : ℂ) * v (spaceMap Φ z) -
        g (spaceMap Φ z) := by
  have h1 := IsW01pZero.comp_flatU hp1 hp (isOpen_neumannCyl k T) hB hΦ hDΦ hM hanti hU hS
    hSU (N := parabolicCyl Ω T) (fun t x hx => hflat t x hx) fun t y hy => by
      obtain ⟨h0, hx0, hg0⟩ := hsupp t y hy
      simp [h0, hx0, hg0]
  refine h1.congr_ae (Eventually.of_forall fun z => ?_)
  obtain ⟨t, x⟩ := z
  by_cases hx : x ∈ S
  · exact flat_bdry_expr_comp_eq hΨ hΦ β γ v g vx t (hΨΦ x (hSU hx)) (hloc x (hSU hx))
  · obtain ⟨h0, hx0, hg0⟩ := hsupp t x hx
    simp [spaceMap, chainDX, h0, hx0, hg0]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The boundary chain of the back-transport

The back-transport of a flat piece `U` of the boundary regulariser (the `hback` input of
`locChartBody_of_backTransport`) must produce a function `u` on `Q_T = parabolicCyl Ω T` with
`W̊(Bu)`, `Bu = Σ_m β_m D_m u + γ u` (`obliqueOpB`). This section composes the boundary transports
(each proved for every `T : WithBot ℝ`):

1. `isW01pZero_robin_gauge`: Neumann for `U` gives Robin for `V = gU`, in the form
   `W̊(D_0V + mV)` with the Leibniz derivative (`isW01pZero_robin_of_neumann`).
2. `isW01pZero_flat_of_straight_robin`: the reverse straightening `w = V ∘ Ψ̃′`,
   `Ψ̃′ = (t, Φ̃(t, ·)⁻¹)`, `Φ̃ = straightenGlob` (`isW01pZero_straight_bdry_inv` with the
   coefficients `invRow`), boundary values (`isW01pZero_bdryVal_all`), the coefficient link
   `â = (1 + V¹, V′)` on the straightening cylinder (`bdryVal_invRow_straightenGlob`), and the
   normalisation step in reverse (`isW01pZero_flat_of_normalised_all`). The relation between the
   normalised coefficients `(1 + V¹, V′, m)` and the boundary values of global flat coefficients
   `F_i`, `γ̂` enters as the hypothesis `hagree` (in the application: the chart normalisation of
   `exists_chart_normalised_flat_bdry`, where the blends equal `s F̂`, `s γ̂` on the cut-off set,
   and `w` vanishes elsewhere).
3. `isW01pZero_obliqueOpB_of_flat`: the global `F_i`, `γ̂` are replaced by `flatCoeff β Ψ DΨ`,
   `γ ∘ Ψ` where `w` does not vanish (`hrepl`), the flattening is reversed
   (`isW01pZero_bdry_of_flat`), and a spatial chart cut-off `φ` with `Dφ = 0` wherever
   `w ∘ Φ ≠ 0` is applied (`IsW01pZero.lipschitz_mul`). The result is `W̊(Bu)` for exactly the
   function `u = zext U ((w ∘ Φ) φ)` and derivatives of `isW12pSobolev_reverse_flat`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

/-- **Step 1: Robin form of the gauge identity.** If `D_kU ∈ W̊^{0,1}_p`, `V = gU`,
`D_kV = g D_kU + gk U`, and `g`, `gk + m g` are continuous, bounded, Lipschitz in `y` with
`gk + m g = 0` on `{y_k = 0}`, then `W̊(D_kV + mV)`. -/
theorem isW01pZero_robin_gauge {d : ℕ} (k : Fin d) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {U Ut : ℝ × (Fin d → ℝ) → ℂ} {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : IsW12pSobolev p (neumannCyl k T) U Ut Ux Uxx)
    (hB : IsW01pZero p (neumannCyl k T) (Ux k)) {g gk m : ℝ × (Fin d → ℝ) → ℝ}
    (hg : Continuous g) {K₁ L₁ : ℝ} (hgK : ∀ z, |g z| ≤ K₁) (hL₁ : 0 ≤ L₁)
    (hgL : ∀ t (x y : Fin d → ℝ), |g (t, x) - g (t, y)| ≤ L₁ * ‖x - y‖)
    (hn : Continuous fun z => gk z + m z * g z) {K₂ L₂ : ℝ}
    (hnK : ∀ z, |gk z + m z * g z| ≤ K₂) (hL₂ : 0 ≤ L₂)
    (hnL : ∀ t (x y : Fin d → ℝ),
      |(gk (t, x) + m (t, x) * g (t, x)) - (gk (t, y) + m (t, y) * g (t, y))| ≤ L₂ * ‖x - y‖)
    (hzero : ∀ t (x : Fin d → ℝ), x k = 0 → gk (t, x) + m (t, x) * g (t, x) = 0)
    {V : ℝ × (Fin d → ℝ) → ℂ} {Vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hV : ∀ z, V z = (g z : ℂ) * U z) (hVx : ∀ z, Vx k z = (g z : ℂ) * Ux k z + (gk z : ℂ) * U z) :
    IsW01pZero p (neumannCyl k T) fun z => Vx k z + (m z : ℂ) * V z - 0 := by
  have H := isW01pZero_robin_of_neumann k T hp1 hp hU hB hg hgK hL₁ hgL hn hnK hL₂ hnL hzero
  convert H using 1
  funext z
  rw [hV, hVx, sub_zero]

/-- **Step 2: reverse straightening and reverse normalisation.** `V ∈ W^{1,2}_p(Q_T)` (any
`T : WithBot ℝ`, `Q_T = neumannCyl 0 T`) with `W̊(D_0V + mV)`; the straightening
`Φ̃ = straightenGlob ψ V¹ V′ r τ t₀ y₀` with its inverse family `Φ̃′` (`C^{1,1}`, onto, sign
preserving, as given by `exists_isC11Family_straightenGlob_inv`); `m` continuous, bounded,
Lipschitz in `y`; global flat coefficients `F_i`, `γ̂` (continuous, bounded, Lipschitz in `y`),
`s² = 1`. If at each point of `Q_T` either the boundary projection lies in the straightening
cylinder and `(1 + V¹, V′) = s F̂`, `m̂ = s γ̂̂`, or `w = V ∘ Ψ̃′` and its gradient vanish, then
`W̊(Σ_i F_i D_i w + γ̂ w)` for `w = V ∘ Ψ̃′`. -/
theorem isW01pZero_flat_of_straight_robin {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (T : WithBot ℝ) {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ KV LV HV : ℝ}
    (hV1 : IsBoundaryCoeff θ KV LV HV V1) (hV' : ∀ j, IsBoundaryCoeff θ KV LV HV (V' j))
    (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {r τ t₀ : ℝ} (hr : 0 < r) (y₀ : EuclideanSpace ℝ (Fin n))
    {Φt Φt' : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {K₁ L₁ K₂ L₂ : ℝ≥0} {M₁ H₁ M₂ H₂ : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
      Φt K₁ L₁ M₁ H₁)
    (hfamI : IsC11Family (invFam (straightenGlob ψ V1 V' r τ t₀ y₀))
      (DinvFam (straightenGlobD ψ V1 V' r τ t₀ y₀) (straightenGlob ψ V1 V' r τ t₀ y₀))
      Φt' K₂ L₂ M₂ H₂)
    (hsurj : ∀ t y, straightenGlob ψ V1 V' r τ t₀ y₀ t
      (invFam (straightenGlob ψ V1 V' r τ t₀ y₀) t y) = y)
    (hsign : ∀ t y, 0 < invFam (straightenGlob ψ V1 V' r τ t₀ y₀) t y 0 ↔ 0 < y 0)
    {V Vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {Vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hV : IsW12pSobolev p (neumannCyl 0 T) V Vt Vx Vxx) {m : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hB : IsW01pZero p (neumannCyl 0 T) fun z => Vx 0 z + (m z : ℂ) * V z - 0)
    {Km Lm : ℝ} (hmc : Continuous m) (hmK : ∀ z, |m z| ≤ Km) (hLm : 0 ≤ Lm)
    (hmL : ∀ t (x y : Fin (n + 1) → ℝ), |m (t, x) - m (t, y)| ≤ Lm * ‖x - y‖)
    {F : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γh : ℝ × (Fin (n + 1) → ℝ) → ℝ} {K L : ℝ}
    (hFc : ∀ i, Continuous (F i)) (hFK : ∀ i z, |F i z| ≤ K)
    (hFL : ∀ i t (x y : Fin (n + 1) → ℝ), |F i (t, x) - F i (t, y)| ≤ L * ‖x - y‖)
    (hγc : Continuous γh) (hγK : ∀ z, |γh z| ≤ K)
    (hγL : ∀ t (x y : Fin (n + 1) → ℝ), |γh (t, x) - γh (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    {s : ℝ} (hs : s * s = 1)
    (hagree : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      ((|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₀) < r) ∧
          (∀ i, normalVec V1 V' z i = s * bdryVal 0 (F i) z) ∧
          bdryVal 0 m z = s * bdryVal 0 γh z) ∨
        (V (timeMap (invFam (straightenGlob ψ V1 V' r τ t₀ y₀)) z) = 0 ∧
          ∀ i, chainDXT Vx (invFam (straightenGlob ψ V1 V' r τ t₀ y₀))
            (DinvFam (straightenGlobD ψ V1 V' r τ t₀ y₀) (straightenGlob ψ V1 V' r τ t₀ y₀))
            i z = 0)) :
    IsW01pZero p (neumannCyl 0 T) fun z =>
      ∑ i, (F i z : ℂ) * chainDXT Vx (invFam (straightenGlob ψ V1 V' r τ t₀ y₀))
          (DinvFam (straightenGlobD ψ V1 V' r τ t₀ y₀) (straightenGlob ψ V1 V' r τ t₀ y₀)) i z +
        (γh z : ℂ) * V (timeMap (invFam (straightenGlob ψ V1 V' r τ t₀ y₀)) z) - 0 := by
  set Φ := straightenGlob ψ V1 V' r τ t₀ y₀
  set DΦ := straightenGlobD ψ V1 V' r τ t₀ y₀
  have hs' : ∀ t, (Φ t).Surjective := fun t y => ⟨_, hsurj t y⟩
  have hinv : ∀ t x, (DΦ t x).IsInvertible := fun t x =>
    ⟨hfam.derivEquiv t x, hfam.coe_derivEquiv t x⟩
  -- reverse straightening
  have h1 := isW01pZero_straight_bdry_inv hp1 hp T hfamI hsign (G := 0) hB (invRow Φ DΦ 0)
    fun z _ k => sum_mul_dPhiT_DinvFam_eq hinv 0 z k
  have hw := IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hV hfamI hsign
  -- boundary values
  set Kb := max M₁ Km
  set Lb := max ((K₁ : ℝ) * L₁) (Lm * L₁)
  have hLb : 0 ≤ Lb := le_max_of_le_left (by positivity)
  have h2 := isW01pZero_bdryVal_all hp1 hp 0 T hw (β := invRow Φ DΦ 0)
    (γ := fun z => m (timeMap (invFam Φ) z)) (K := Kb) (L := Lb)
    (fun i => continuous_invRow hfam hs' 0 i)
    (fun i z => (abs_invRow_le hfam 0 i z).trans (le_max_left _ _))
    (fun i t x y => (abs_invRow_sub_le hfam hs' 0 i t x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (continuous_comp_invFam hfam hs' hmc) (fun z => (hmK _).trans (le_max_right _ _))
    (fun t x y => (abs_comp_invFam_sub_le hfam hs' hLm hmL t x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hLb
    (g := fun z => (0 : ℝ × (Fin (n + 1) → ℝ) → ℂ) (timeMap (invFam Φ) z)) h1
  -- reverse normalisation
  have h3 := isW01pZero_flat_of_normalised_all hp1 hp 0 T hw hFc hFK hFL hγc hγK hγL hL0 hs
    (A := fun i => bdryVal 0 (invRow Φ DΦ 0 i))
    (m := bdryVal 0 fun z => m (timeMap (invFam Φ) z)) (g := 0) ?_ ?_
  · exact h3
  · intro z hz
    rcases hagree z hz with ⟨⟨ht, hx⟩, hF, hm⟩ | h0
    · left
      refine ⟨fun i => ?_, ?_⟩
      · rw [bdryVal_invRow_straightenGlob hV1 hV' hθ hψ hψc hψ1 hr y₀ hfam ht hx i, hF i]
      · rw [bdryVal_comp_invFam_straightenGlob hr y₀ hfam m ht hx.le, hm]
    · right
      exact h0
  · refine h2.congr_ae (Eventually.of_forall fun z => ?_)
    simp

/-- **Step 3: global flat coefficients replaced, flattening reversed, chart cut-off applied.**
From `W̊(Σ_i F_i D_i w + γ̂ w)` on `{t > T, y_k > 0}`, where at each point either
`F = flatCoeff β Ψ DΨ` and `γ̂ = γ ∘ Ψ` or `w` and `Dw` vanish (`hrepl`), the chart data of
`isW01pZero_bdry_of_flat`, and a cut-off `φ` (continuous, bounded, Lipschitz in `x`, `φ = 0`
off `S`) with `D_iφ = 0` wherever `w ∘ Φ ≠ 0`: `W̊(Bu)` on `Q_T = parabolicCyl Ω T` for
`u = zext U ((w ∘ Φ) φ)` with the derivatives of `isW12pSobolev_reverse_flat`. -/
theorem isW01pZero_obliqueOpB_of_flat {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {k : Fin d} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : WithBot ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {w : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {F : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γh : ℝ × (Fin d → ℝ) → ℝ}
    (hF : IsW01pZero p (neumannCyl k T) fun z =>
      ∑ i, (F i z : ℂ) * wx i z + (γh z : ℂ) * w z - 0)
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hrepl : ∀ z ∈ neumannCyl k T,
      ((∀ i, F i z = flatCoeff β Ψ DΨ i z) ∧ γh z = γ (spaceMap Ψ z)) ∨
        (w z = 0 ∧ ∀ i, wx i z = 0))
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ)
    {U S : Set (Fin d → ℝ)} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hΨΦ : ∀ x ∈ U, Ψ (Φ x) = x) (hloc : ∀ x ∈ U, ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y)
    (hflat : ∀ t, ∀ x ∈ U, (t, Φ x) ∈ neumannCyl k T ↔ (t, x) ∈ parabolicCyl Ω T)
    (hsupp : ∀ t y, y ∉ S → w (t, Φ y) = 0 ∧ ∀ i, wx i (t, Φ y) = 0)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφc : Continuous φ) {Kφ Lφ : ℝ} (hφK : ∀ z, |φ z| ≤ Kφ)
    (hLφ : 0 ≤ Lφ) (hφL : ∀ t (x y : Fin d → ℝ), |φ (t, x) - φ (t, y)| ≤ Lφ * ‖x - y‖)
    (hφS : ∀ z, z.2 ∉ S → φ z = 0)
    (hDφ : ∀ z, w (spaceMap Φ z) ≠ 0 → ∀ i, dX φ i z = 0) :
    IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ
      (zext U fun z => w (spaceMap Φ z) * φ z)
      (fun i => zext U fun z => chainDX wx Φ DΦ i z * φ z + w (spaceMap Φ z) * dX φ i z)) := by
  have hF' : IsW01pZero p (neumannCyl k T) fun z =>
      ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * wx i z + (γ (spaceMap Ψ z) : ℂ) * w z - 0 := by
    refine hF.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k T)] with z hz
    rcases hrepl z hz with ⟨hFi, hγ⟩ | ⟨h0, hx0⟩
    · simp only [hFi, hγ]
    · simp [h0, hx0]
  have H := isW01pZero_bdry_of_flat hp1 hp hΨ hΦ hDΦ hM hanti hU hS hSU hΨΦ hloc hflat
    (fun t y hy => ⟨(hsupp t y hy).1, (hsupp t y hy).2, rfl⟩) hF'
  have H2 := H.lipschitz_mul hp1 hp hφc hφK hLφ hφL
  refine H2.congr_ae (Eventually.of_forall fun z => ?_)
  simp only [obliqueOpB, sub_zero]
  by_cases hz : z.2 ∈ U
  · simp only [zext_of_mem hz]
    by_cases hw0 : w (spaceMap Φ z) = 0
    · simp only [hw0, zero_mul, add_zero, mul_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp only [hDφ z hw0, Complex.ofReal_zero, mul_zero, add_zero]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        ring
      · ring
  · have hφ0 : φ z = 0 := hφS z fun h => hz (hSU h)
    simp [zext_of_notMem hz, hφ0]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The inverse Robin gauge applied to a Neumann solution

Back-transport of a flat piece of the boundary regulariser, first step. For a boundary
coefficient `m` on `ℝ × E` (`θ > ½`), a mollifier `ψ` and a `C²` cut-off `η` of compact support,
vanishing on `{|y_0| ≥ 1}` and with `D_0 η = 0` on `{y_0 = 0}`, the inverse gauge
`g = η e^{−y_0 E_ψ m}` (`invGauge ψ m η = robinMul ψ (−m) η`) satisfies the gauge identity
`D_0 g + m g = 0` on `{y_0 = 0}` (`dX_invGauge_add_eq_zero`). Hence, for `U ∈ W^{1,2}_p` on
`{t > T, y_0 > 0}` with the Neumann condition `W̊(D_0 U)`, the product `V = g U` lies in
`W^{1,2}_p` with the Leibniz derivatives and satisfies the Robin condition `W̊(D_0 V + m V)`
(`isW01pZero_invGauge_mul`), for every `T ∈ [−∞, ∞)`.

The gauge is `C¹` with compact support and Lipschitz spatial derivatives
(`isW12pSobolev_mul_extExpMul`), so no `C¹` replacement of the multiplier is needed.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The inverse Robin gauge `η e^{−y_0 E_ψ m}`. -/
noncomputable abbrev invGauge (ψ : ℝ × (Fin n → ℝ) → ℝ) (m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (η : ℝ × (Fin (n + 1) → ℝ) → ℝ) : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  robinMul ψ (fun q => -m q) η

/-- The Robin coefficient `m(t, y′)` read on `ℝ × ℝ^{n+1}`. -/
noncomputable abbrev tailCoeff (m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  fun z => m (z.1, WithLp.toLp 2 (Fin.tail z.2))

theorem norm_tail_sub_le (x y : Fin (n + 1) → ℝ) : ‖Fin.tail x - Fin.tail y‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm (x - y) j.succ

/-- `m(t, y′)` on `ℝ × ℝ^{n+1}` is continuous, bounded and Lipschitz in `y`. -/
theorem tailCoeff_bounds {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) (hL : 0 ≤ L) :
    Continuous (tailCoeff m) ∧ (∀ z, |tailCoeff m z| ≤ K) ∧
      ∀ t (x y : Fin (n + 1) → ℝ), |tailCoeff m (t, x) - tailCoeff m (t, y)| ≤
        L * Flatten.eucC n * ‖x - y‖ := by
  have hm' := isBoundaryCoeff_comp_toLp hm hL
  refine ⟨?_, fun z => hm.abs_le _, fun t x y => ?_⟩
  · have hc : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => (z.1, Fin.tail z.2) := by
      refine continuous_fst.prodMk ?_
      exact continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd
    exact (hm'.continuous hθ).comp hc
  · have h := hm'.lip t (Fin.tail x) (Fin.tail y)
    have hL' : 0 ≤ L * Flatten.eucC n := mul_nonneg hL (Flatten.eucC n).coe_nonneg
    exact h.trans (mul_le_mul_of_nonneg_left (norm_tail_sub_le x y) hL')

/-- **The gauge identity on the flat boundary.** `D_0 g + m g = 0` on `{y_0 = 0}` for
`g = invGauge ψ m η`, provided `D_0 η = 0` there. -/
theorem dX_invGauge_add_eq_zero {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) (hL : 0 ≤ L) {ψ : ℝ × (Fin n → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : Differentiable ℝ η)
    (hη0 : ∀ t (x : Fin (n + 1) → ℝ), x 0 = 0 → dX η 0 (t, x) = 0) (t : ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x 0 = 0) :
    dX (invGauge ψ m η) 0 (t, x) + tailCoeff m (t, x) * invGauge ψ m η (t, x) = 0 := by
  have hm' := isBoundaryCoeff_comp_toLp (isBoundaryCoeff_neg hm) hL
  rw [invGauge, robinMul, dX_extExpMul hm' hθ hψ hψc hψ1 hη 0 0 (t, x), extExpMul,
    extMulCoef_boundary hψ hψc hψ1 0 t hx, extProd_split_boundary 0 t hx, hη0 t x hx]
  simp only [Real.exp_zero, zero_add, one_mul, mul_one]
  rw [tailCoeff]
  have e : (WithLp.toLp 2 fun j : Fin n => x ((0 : Fin (n + 1)).succAbove j)) =
      WithLp.toLp 2 (Fin.tail x) := by
    congr 1
  simp only [e]
  ring

/-- **The inverse gauge turns Neumann into Robin.** For `U ∈ W^{1,2}_p(Q_T)`,
`Q_T = {t > T, y_0 > 0}` (any `T ∈ [−∞, ∞)`), with `W̊(D_0 U)`, the product `V = U g`,
`g = invGauge ψ m η`, lies in `W^{1,2}_p(Q_T)` with the Leibniz derivatives and
`W̊(D_0 V + m(t, y′) V)`. -/
theorem isW01pZero_invGauge_mul {θ K L H : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0)
    (hη0 : ∀ t (x : Fin (n + 1) → ℝ), x 0 = 0 → dX η 0 (t, x) = 0)
    (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {U Ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {Uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hU : IsW12pSobolev p (neumannCyl 0 T) U Ut Ux Uxx)
    (hB : IsW01pZero p (neumannCyl 0 T) (Ux 0)) :
    IsW12pSobolev p (neumannCyl 0 T) (fun z => U z * invGauge ψ m η z)
        (fun z => Ut z * invGauge ψ m η z + U z * dT (invGauge ψ m η) z)
        (fun i z => Ux i z * invGauge ψ m η z + U z * dX (invGauge ψ m η) i z)
        (fun i j z => Uxx i j z * invGauge ψ m η z + Ux i z * dX (invGauge ψ m η) j z +
          (Ux j z * dX (invGauge ψ m η) i z +
            U z * sliceDeriv (dX (invGauge ψ m η) i) j z)) ∧
      IsW01pZero p (neumannCyl 0 T) fun z =>
        (Ux 0 z * invGauge ψ m η z + U z * dX (invGauge ψ m η) 0 z) +
          (tailCoeff m z : ℂ) * (U z * invGauge ψ m η z) - 0 := by
  have hθ0 : 0 < θ := by linarith
  have hL' : 0 ≤ L * Flatten.eucC n := mul_nonneg hL (Flatten.eucC n).coe_nonneg
  have hm' := isBoundaryCoeff_comp_toLp (isBoundaryCoeff_neg hm) hL
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  set g := invGauge ψ m η with hg_def
  have hW := isW12pSobolev_mul_extExpMul hm' hθ hH hL' hψ hψc hψ1 hη hηR 0 hηk hp1 hp hU
  refine ⟨hW, ?_⟩
  -- regularity of the gauge
  have hgC : ContDiff ℝ 1 g := hη1.mul (Real.contDiff_exp.comp
    ((contDiff_extProd hm' hθ hH hL' hψ1' hψc hψ1).comp (splitMap 0).contDiff))
  have hgR : ∀ z, R < ‖z‖ → g z = 0 := fun z hz => by
    simp [hg_def, invGauge, robinMul, extExpMul, hηR z hz]
  have hgcs := hasCompactSupport_of_far hgR
  obtain ⟨Bg, Lg, hBg, hLg, hgB, hgL⟩ := exists_bound_lip_of_contDiff hgC hgcs
  obtain ⟨B₁, hB₁, -, -, hgX⟩ := exists_bound_dT_dX hgC hgcs
  obtain ⟨Lf, hLf, hlip⟩ := exists_lip_dX_extExpMul hm' hθ hH hL' hψ hψc hψ1 hη hηR 0 hηk
  obtain ⟨hmc, hmK, hmL⟩ := tailCoeff_bounds hm hθ0 hL
  have hK : 0 ≤ K := hm.nonneg_K
  have hdXc : Continuous (dX g 0) := (hgC.continuous_fderiv one_ne_zero).clm_apply
    continuous_const
  -- the Robin multiplier `n = D_0 g + m g`
  have hnL : ∀ t (x y : Fin (n + 1) → ℝ),
      |(dX g 0 (t, x) + tailCoeff m (t, x) * g (t, x)) -
        (dX g 0 (t, y) + tailCoeff m (t, y) * g (t, y))| ≤
        (Lf + (L * Flatten.eucC n * Bg + K * Lg)) * ‖x - y‖ := by
    intro t x y
    have h1 := hlip 0 t x y
    obtain ⟨-, h2⟩ := lip_mul_on (S := univ) (a := fun x => tailCoeff m (t, x))
      (b := fun x => g (t, x)) hK hBg (fun x _ => hmK _)
      (fun x _ y _ => by rw [dist_eq_norm]; exact hmL t x y) (fun x _ => hgB _)
      (fun x _ y _ => hgL t x y)
    have h2' := h2 x (mem_univ _) y (mem_univ _)
    rw [dist_eq_norm] at h2'
    calc _ = |(dX g 0 (t, x) - dX g 0 (t, y)) +
          (tailCoeff m (t, x) * g (t, x) - tailCoeff m (t, y) * g (t, y))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ Lf * ‖x - y‖ + (L * Flatten.eucC n * Bg + K * Lg) * ‖x - y‖ := add_le_add h1 h2'
      _ = _ := by ring
  have H := isW01pZero_robin_gauge 0 T hp1 hp hU hB (g := g) (gk := dX g 0)
    (m := tailCoeff m) hgC.continuous (fun z => hgB z) hLg
    (fun t x y => by rw [← dist_eq_norm]; exact hgL t x y)
    (hdXc.add (hmc.mul hgC.continuous)) (K₂ := B₁ + K * Bg)
    (fun z => (abs_add_le _ _).trans (add_le_add (hgX 0 z) (by
      rw [abs_mul]; exact mul_le_mul (hmK z) (hgB z) (abs_nonneg _) hK)))
    (by positivity) hnL
    (fun t x hx => dX_invGauge_add_eq_zero hm hθ0 hL hψ1' hψc hψ1
      (hη1.differentiable one_ne_zero) hη0 t hx)
    (V := fun z => U z * g z) (Vx := fun i z => Ux i z * g z + U z * dX g i z)
    (fun z => mul_comm _ _) (fun z => by ring)
  exact H

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The chart-normalised coefficients on the cut-off set

The reverse normalisation step of the back-transport (`isW01pZero_flat_of_straight_robin`)
needs, at the points where the chart cut-off equals one, the identities
`(1 + V¹, V′) = s F̂` and `m̂ = s γ̂̂` between the chart-normalised coefficients
`V¹ = chartV1 f s y₀ ρ`, `V′ = chartV' f s y₀ ρ`, `m = chartM γ Ψ s y₀ ρ` of
`exists_chart_normalised_flat_bdry` and the boundary values of the flattened coefficients
`flatCoeff β Ψ DΨ`, `γ ∘ Ψ`. This section proves them (`normalVec_chart_eq`,
`normalVec_chart_eq_bdryVal_flatCoeff`, `bdryVal_chartM_eq`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open ReactionDiffusionLib.ParabolicOblique.Flatten
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables

variable {n : ℕ}

/-- Where the chart cut-off is one, `(1 + V¹, V′) = s f`. -/
theorem normalVec_chart_eq (f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ) {z : ℝ × (Fin (n + 1) → ℝ)}
    (hcut : chartCut y₀ ρ (WithLp.toLp 2 (Fin.tail z.2)) = 1) (i : Fin (n + 1)) :
    normalVec (chartV1 f s y₀ ρ) (chartV' f s y₀ ρ) z i =
      s * f i (z.1, WithLp.toLp 2 (Fin.tail z.2)) := by
  induction i using Fin.cases with
  | zero =>
    rw [normalVec_zero, chartV1, blend_eq_of_mem hcut]
    ring
  | succ j =>
    rw [normalVec_succ, chartV', blend_eq_of_mem hcut]

/-- Where the chart cut-off is one, `(1 + V¹, V′) = s · (flatCoeff β Ψ DΨ)^`. -/
theorem normalVec_chart_eq_bdryVal_flatCoeff (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (s : ℝ)
    (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ) {z : ℝ × (Fin (n + 1) → ℝ)}
    (hcut : chartCut y₀ ρ (WithLp.toLp 2 (Fin.tail z.2)) = 1) (i : Fin (n + 1)) :
    normalVec (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ) z i =
      s * bdryVal 0 (flatCoeff β Ψ DΨ i) z := by
  rw [normalVec_chart_eq _ s y₀ ρ hcut i]
  have h := bdryVal_flatCoeff β Ψ DΨ i z
  exact congrArg (s * ·) h.symm

/-- Where the chart cut-off is one, `m̂ = s · (γ ∘ Ψ)^` for `m = chartM γ Ψ s y₀ ρ` read in
`Fin (n + 1)` coordinates. -/
theorem bdryVal_chartM_eq (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (s : ℝ) (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ)
    {z : ℝ × (Fin (n + 1) → ℝ)} (hcut : chartCut y₀ ρ (WithLp.toLp 2 (Fin.tail z.2)) = 1) :
    bdryVal 0 (fun w => chartM γ Ψ s y₀ ρ (w.1, WithLp.toLp 2 (Fin.tail w.2))) z =
      s * bdryVal 0 (fun w => γ (spaceMap Ψ w)) z := by
  have e : Fin.tail (Function.update z.2 0 0) = Fin.tail z.2 := by
    funext j
    simp [Fin.tail]
  have h := bdryVal_flatVal γ Ψ z
  simp only [bdryVal] at h ⊢
  rw [e, chartM, blend_eq_of_mem hcut]
  exact congrArg (s * ·) h.symm

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The boundary chain of the back-transport, wired to the chart normalisation

The boundary part of the back-transport (`hback` of `locChartBody_of_backTransport`): a flat
piece `U ∈ W^{1,2}_p(Q_T)`, `Q_T = {t > T, y_0 > 0}`, with the Neumann condition `W̊(D_0 U)` is
mapped to a function `u` on `parabolicCyl Ω T` with `u ∈ W^{1,2}_p` and `W̊(Bu)`:

1. inverse gauge `V = U g`, `g = invGauge ψ_g m η` (`isW01pZero_invGauge_mul`);
2. reverse straightening `w = V ∘ Ψ̃′` and reverse normalisation
   (`isW01pZero_flat_of_straight_robin`), with the normalised coefficients
   `V¹ = chartV1 …`, `V′ = chartV' …`, `m = chartM …` of `exists_chart_normalised_flat_bdry` and
   the global coefficients `F_i`, `γ̂` of `chartGlob_bounds`; the agreement `hagree` is
   discharged by `chartGlob_agree` from the geometric condition `hgeo`;
3. replacement of `F_i`, `γ̂` by `flatCoeff β Ψ DΨ`, `γ ∘ Ψ` (`chartGlob_eq`), reverse
   flattening and chart cut-off (`isW01pZero_obliqueOpB_of_flat`, `isW12pSobolev_reverse_flat`).

The geometric condition `hgeo` says: at each point of `Q_T`, either `w` and `Dw` vanish, or the
boundary projection lies in the straightening cylinder and in `B̄_ρ(y₀)`, and the point itself
lies in `B̄_ρ(y₀)` (the chart normalisation ball).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The back-transported flat function `w = (U g) ∘ Ψ̃′`, `Ψ̃′ = (t, Φ̃(t, ·)⁻¹)`. -/
noncomputable abbrev backW (U : ℝ × (Fin (n + 1) → ℝ) → ℂ) (g : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (Φs : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) : ℝ × (Fin (n + 1) → ℝ) → ℂ :=
  fun z => U (timeMap (invFam Φs) z) * g (timeMap (invFam Φs) z)

/-- The chain-rule gradient of `backW`. -/
noncomputable abbrev backWx (U : ℝ × (Fin (n + 1) → ℝ) → ℂ)
    (Ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ) (g : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (Φs : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΦs : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :
    Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ :=
  chainDXT (fun i z => Ux i z * g z + U z * dX g i z) (invFam Φs) (DinvFam DΦs Φs)

/-- **`hagree` from the chart normalisation.** Where the boundary projection of `z` lies in
`B̄_ρ(y₀)`, the chart-normalised coefficients satisfy `(1 + V¹, V′) = s F̂` and `m̂ = s γ̂̂` for
the global coefficients `F_i = globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ`,
`γ̂ = globCoeff (γ ∘ Ψ) y₀ ρ`. -/
theorem chartGlob_agree (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ) (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (s : ℝ)
    {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℝ × (Fin (n + 1) → ℝ)}
    (hb : Function.update z.2 0 0 ∈ closedBall y₀ ρ) :
    (∀ i, normalVec (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ) z i =
      s * bdryVal 0 (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ) z) ∧
    bdryVal 0 (tailCoeff (chartM γ Ψ s y₀ ρ)) z =
      s * bdryVal 0 (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ) z := by
  have hcut : chartCut y₀ ρ (WithLp.toLp 2 (Fin.tail z.2)) = 1 :=
    chartCut_eq_one hρ (by rw [← update_zero_eq_slice]; exact hb)
  exact ⟨fun i => (normalVec_chart_eq_bdryVal_flatCoeff β Ψ DΨ s y₀ ρ hcut i).trans
      (congrArg (s * ·) (bdryVal_globCoeff hρ hb).symm),
    (bdryVal_chartM_eq γ Ψ s y₀ ρ hcut).trans
      (congrArg (s * ·) (bdryVal_globCoeff hρ hb).symm)⟩

/-- **The boundary part of `hback`.** A flat Neumann piece `U` is transported to `u` on
`parabolicCyl Ω T` (any `T ∈ [−∞, ∞)`) with `u ∈ W^{1,2}_p` and `W̊(Bu)`, where
`u = zext W (w ∘ Φ · φ)`, `w = backW U g Φ̃`, `g = invGauge ψ_g m η`,
`Φ̃ = straightenGlob ψ V¹ V′ …`, and `V¹`, `V′`, `m` are the chart-normalised coefficients. -/
theorem backTransport_bdry {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : WithBot ℝ)
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {s : ℝ} (hs : s * s = 1) {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hV1e : V1 = chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    (hV'e : V' = chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ ρ)
    {θ KV LV HV : ℝ} (hV1 : IsBoundaryCoeff θ KV LV HV V1)
    (hV' : ∀ j, IsBoundaryCoeff θ KV LV HV (V' j))
    {mc : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hmce : mc = chartM γ Ψ s y₀ ρ) {Km Lm Hm : ℝ}
    (hmc : IsBoundaryCoeff θ Km Lm Hm mc) (hθ : 1 / 2 < θ) (hHm : 0 ≤ Hm) (hLm : 0 ≤ Lm)
    {KG LG HG : ℝ}
    (hFB : ∀ i, IsBoundaryCoeff θ KG LG HG (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ))
    (hGB : IsBoundaryCoeff θ KG LG HG (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ))
    (hLG : 0 ≤ LG)
    {ψg : ℝ × (Fin n → ℝ) → ℝ} (hψg : ContDiff ℝ 2 ψg) (hψgc : HasCompactSupport ψg)
    (hψg1 : ∫ q, ψg q = 1) {η : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hη : ContDiff ℝ 2 η) {R : ℝ}
    (hηR : ∀ z, R < ‖z‖ → η z = 0) (hηk : ∀ z, 1 ≤ |z.2 0| → η z = 0)
    (hη0 : ∀ t (x : Fin (n + 1) → ℝ), x 0 = 0 → dX η 0 (t, x) = 0)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) {rs τ t₀ : ℝ} (hrs : 0 < rs) (y₁ : EuclideanSpace ℝ (Fin n))
    {Φt Φt' : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {K₁ L₁ K₂ L₂ : ℝ≥0} {M₁ H₁ M₂ H₂ : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' rs τ t₀ y₁)
      (straightenGlobD ψ V1 V' rs τ t₀ y₁) Φt K₁ L₁ M₁ H₁)
    (hfamI : IsC11Family (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁))
      (DinvFam (straightenGlobD ψ V1 V' rs τ t₀ y₁) (straightenGlob ψ V1 V' rs τ t₀ y₁))
      Φt' K₂ L₂ M₂ H₂)
    (hsurj : ∀ t y, straightenGlob ψ V1 V' rs τ t₀ y₁ t
      (invFam (straightenGlob ψ V1 V' rs τ t₀ y₁) t y) = y)
    (hsign : ∀ t y, 0 < invFam (straightenGlob ψ V1 V' rs τ t₀ y₁) t y 0 ↔ 0 < y 0)
    {U Ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {Uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hU : IsW12pSobolev p (neumannCyl 0 T) U Ut Ux Uxx)
    (hB : IsW01pZero p (neumannCyl 0 T) (Ux 0))
    (hgeo : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      ((|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₁) < rs) ∧
          Function.update z.2 0 0 ∈ closedBall y₀ ρ ∧ z.2 ∈ closedBall y₀ ρ) ∨
        (backW U (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁) z = 0 ∧
          ∀ i, backWx U Ux (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁)
            (straightenGlobD ψ V1 V' rs τ t₀ y₁) i z = 0))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M) (hanti : AntilipschitzWith L Φ)
    {Wo S : Set (Fin (n + 1) → ℝ)} (hWo : IsOpen Wo) (hS : IsCompact S) (hSW : S ⊆ Wo)
    (hΨΦ : ∀ x ∈ Wo, Ψ (Φ x) = x) (hloc : ∀ x ∈ Wo, ∀ᶠ y in 𝓝 (Φ x), Φ (Ψ y) = y)
    (hflat : ∀ t, ∀ x ∈ Wo, (t, Φ x) ∈ neumannCyl 0 T ↔ (t, x) ∈ parabolicCyl Ω T)
    (hsupp : ∀ t y, y ∉ S →
      backW U (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁) (t, Φ y) = 0 ∧
        ∀ i, backWx U Ux (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁)
          (straightenGlobD ψ V1 V' rs τ t₀ y₁) i (t, Φ y) = 0)
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hφ : IsC2Bdd φ) {Kφ Λ : ℝ} (hφK : ∀ z, |φ z| ≤ Kφ)
    (hΛ : 0 ≤ Λ) (hφX : ∀ i z, |dX φ i z| ≤ Λ) (hφS : ∀ z, z.2 ∉ S → φ z = 0)
    (hDφ : ∀ z, backW U (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁)
      (spaceMap Φ z) ≠ 0 → ∀ i, dX φ i z = 0) :
    ∃ (ut : ℝ × (Fin (n + 1) → ℝ) → ℂ) (uxx : Fin (n + 1) → Fin (n + 1) →
        ℝ × (Fin (n + 1) → ℝ) → ℂ),
      IsW12pSobolev p (parabolicCyl Ω T)
        (zext Wo fun z => backW U (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁)
          (spaceMap Φ z) * φ z) ut
        (fun i => zext Wo fun z => chainDX (backWx U Ux (invGauge ψg mc η)
          (straightenGlob ψ V1 V' rs τ t₀ y₁) (straightenGlobD ψ V1 V' rs τ t₀ y₁)) Φ DΦ i z *
            φ z + backW U (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁)
              (spaceMap Φ z) * dX φ i z) uxx ∧
      IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ
        (zext Wo fun z => backW U (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁)
          (spaceMap Φ z) * φ z)
        (fun i => zext Wo fun z => chainDX (backWx U Ux (invGauge ψg mc η)
          (straightenGlob ψ V1 V' rs τ t₀ y₁) (straightenGlobD ψ V1 V' rs τ t₀ y₁)) Φ DΦ i z *
            φ z + backW U (invGauge ψg mc η) (straightenGlob ψ V1 V' rs τ t₀ y₁)
              (spaceMap Φ z) * dX φ i z)) := by
  have hθ0 : 0 < θ := by linarith
  -- step 1: the inverse gauge
  obtain ⟨hV, hVB⟩ := isW01pZero_invGauge_mul hmc hθ hHm hLm hψg hψgc hψg1 hη hηR hηk hη0 T
    hp1 hp hU hB
  -- step 2: reverse straightening and normalisation
  obtain ⟨hmc', hmK, hmL⟩ := tailCoeff_bounds hmc hθ0 hLm
  have hLm' : 0 ≤ Lm * eucC n := mul_nonneg hLm (eucC n).coe_nonneg
  have h2 := isW01pZero_flat_of_straight_robin hp1 hp T hV1 hV' hθ0 hψ hψc hψ1 hrs y₁ hfam hfamI
    hsurj hsign hV hVB hmc' hmK hLm' hmL (fun i => (hFB i).continuous hθ0)
    (fun i z => (hFB i).abs_le z) (fun i t x y => (hFB i).lip t x y) (hGB.continuous hθ0)
    (fun z => hGB.abs_le z) (fun t x y => hGB.lip t x y) hLG hs ?_
  swap
  · intro z hz
    rcases hgeo z hz with ⟨hcyl, hb, -⟩ | h0
    · left
      subst hV1e hV'e hmce
      obtain ⟨hF, hm⟩ := chartGlob_agree β γ Ψ DΨ s hρ hb
      exact ⟨hcyl, hF, hm⟩
    · right
      exact h0
  -- step 3: replacement, reverse flattening, chart cut-off
  have hφL : ∀ t (x y : Fin (n + 1) → ℝ), |φ (t, x) - φ (t, y)| ≤
      (((n + 1 : ℕ) : ℝ) * Λ) * ‖x - y‖ :=
    abs_sub_le_of_dX (hφ.1.differentiable (by norm_num)) hΛ hφX
  have h3 := isW01pZero_obliqueOpB_of_flat hp1 hp h2 (k := 0) (Ω := Ω) (β := β) (γ := γ)
    (Ψ := Ψ) (DΨ := DΨ) ?_ hΨ hΦ hDΦ hM hanti hWo hS hSW hΨΦ hloc hflat hsupp
    hφ.1.continuous hφK (by positivity) hφL hφS hDφ
  swap
  · intro z hz
    rcases hgeo z hz with ⟨-, -, hzb⟩ | h0
    · left
      exact chartGlob_eq β γ Ψ DΨ hρ hzb hz.2.le
    · right
      exact h0
  have hw := IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hV hfamI hsign
  have hu := isW12pSobolev_reverse_flat hp1 hp hw hΦ hDΦ hM hanti (isOpen_parabolicCyl_of hΩ T)
    hWo hS hSW (fun t x hx hN => (hflat t x hx).2 hN) hφ hφS
  exact ⟨_, _, hu, h3⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
