/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.FlatBoundaryCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.OperatorPullback
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.BoundaryValue
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExt
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.DensityW1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Normalisation of the boundary condition in a chart

Changing boundary coefficients that only matter through their boundary values, the
straightened boundary condition for every `T`, and the normalisation of the flattened
boundary condition once per chart.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Changing a boundary coefficient that only matters through its boundary values
* The straightened boundary condition for every `T ∈ [−∞, ∞)`
* Normalisation of the flattened boundary condition, once per chart
* The global flat coefficients of the chart normalisation
* A boundary point in the chart neighbourhood gives a flat point

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## Changing a boundary coefficient that only matters through its boundary values

For `Y ∈ W^{1,2}_p(Q_T)` and coefficients `c₁, c₂` that are continuous, bounded and Lipschitz
in `x`, the products `c₁ Y` and `c₂ Y` have the same boundary trace as soon as the boundary
values `c₁(t, (0, x′))`, `c₂(t, (0, x′))` agree wherever `Y(t, x) ≠ 0`: `D_0 X − c₁ Y ∈ W̊`
implies `D_0 X − c₂ Y ∈ W̊` (`isW01pZero_corr_congr` for `T ∈ ℝ`, `isW01pZero_corr_congr_all`
for `T ∈ ℝ ∪ {−∞}`, via `isW01pZero_sub_bdryVal_mul_halfCyl`). In the boundary piece this
identifies the datum `f (β·Dφ)∘Ψ∘Φ̃ · Y` produced by the localisation with the datum
`η_C M(t, x′) Y` removed by Lemma C, where `M(t, x′)` is the boundary value of the transported
coefficient.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Congruence of boundary data through boundary values.** On `Q_T = {t > T, x_k > 0}`
(`T ∈ ℝ`), with `Y ∈ W^{1,2}_p(Q_T)` and `c₁, c₂` continuous, bounded by `K`, `L`-Lipschitz in
`x`: if `(c₁ − c₂)(t, x with x_k = 0) · Y(t, x) = 0` on `Q_T`, then
`h − c₁ Y ∈ W̊` implies `h − c₂ Y ∈ W̊`. -/
theorem isW01pZero_corr_congr {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {Y Yt : ℝ × (Fin d → ℝ) → ℂ} {Yx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Yxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hY : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) Y Yt Yx Yxx)
    {c₁ c₂ : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hK₁ : ∀ z, |c₁ z| ≤ K) (hK₂ : ∀ z, |c₂ z| ≤ K) (hL0 : 0 ≤ L)
    (hL₁ : ∀ t (x y : Fin d → ℝ), |c₁ (t, x) - c₁ (t, y)| ≤ L * ‖x - y‖)
    (hL₂ : ∀ t (x y : Fin d → ℝ), |c₂ (t, x) - c₂ (t, y)| ≤ L * ‖x - y‖)
    (hbd : ∀ z ∈ neumannCyl k (T : WithBot ℝ), (bdryVal k c₁ z - bdryVal k c₂ z) * Y z = 0)
    {h : ℝ × (Fin d → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k (T : WithBot ℝ)) fun z => h z - (c₁ z : ℂ) * Y z) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ)) fun z => h z - (c₂ z : ℂ) * Y z := by
  have happ := IsW12pSobolev.exists_smooth_seq_neumannCyl hp1 hp T hY
  have h₁ := isW01pZero_sub_bdryVal_mul hp1 hp k T hY.1 hY.2.2.1 happ hc₁ hK₁ hL0 hL₁
  have h₂ := isW01pZero_sub_bdryVal_mul hp1 hp k T hY.1 hY.2.2.1 happ hc₂ hK₂ hL0 hL₂
  have H := (hB.add' h₁).sub h₂
  refine H.congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k (T : WithBot ℝ))] with z hz
  have e := hbd z hz
  simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_sub]
  linear_combination (-1 : ℂ) * e

/-- `(c − ĉ) w ∈ W̊^{0,1}_p` on the half-cylinder `{x_k > 0}` (`T = −∞`) for `w` with a
first-order smooth approximation; the half-cylinder form of `isW01pZero_sub_bdryVal_mul`. -/
theorem isW01pZero_sub_bdryVal_mul_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    {w : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : MemLp w p (volume.restrict (BoundaryStraightening.halfCyl k)))
    (hwx : ∀ i, MemLp (wx i) p (volume.restrict (BoundaryStraightening.halfCyl k)))
    (happ : ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - w) p
        (volume.restrict (BoundaryStraightening.halfCyl k))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - wx i z) p
        (volume.restrict (BoundaryStraightening.halfCyl k))) atTop (𝓝 0))
    {c : ℝ × (Fin d → ℝ) → ℝ} (hc : Continuous c) {K L : ℝ} (hK : ∀ z, |c z| ≤ K)
    (hL0 : 0 ≤ L) (hL : ∀ t (x y : Fin d → ℝ), |c (t, x) - c (t, y)| ≤ L * ‖x - y‖) :
    IsW01pZero p (BoundaryStraightening.halfCyl k) fun z => ((c z - bdryVal k c z : ℝ) : ℂ) * w z :=
        by
  obtain ⟨φ, hφ, hφw, hφwx⟩ := happ
  have hcu : Continuous fun z : ℝ × (Fin d → ℝ) => bdryVal k c z :=
    hc.comp (continuous_fst.prodMk (continuous_snd.update k continuous_const))
  refine BoundaryStraightening.isW01pZero_lipschitz_mul k hp1 hp hw hwx (fun n => (hφ n).1)
    (fun n => (hφ n).2) hφw hφwx (hc.sub hcu) (K := K + K)
    (fun z => (abs_sub _ _).trans (add_le_add (hK z) (hK _))) (by linarith : 0 ≤ L + L)
    (fun t x y => ?_) fun t x hx => ?_
  · simp only [bdryVal]
    calc |c (t, x) - c (t, Function.update x k 0) - (c (t, y) - c (t, Function.update y k 0))|
        = |(c (t, x) - c (t, y)) - (c (t, Function.update x k 0) -
            c (t, Function.update y k 0))| := by ring_nf
      _ ≤ |c (t, x) - c (t, y)| + |c (t, Function.update x k 0) -
            c (t, Function.update y k 0)| := abs_sub _ _
      _ ≤ L * ‖x - y‖ + L * ‖x - y‖ := add_le_add (hL t x y)
            ((hL t _ _).trans (mul_le_mul_of_nonneg_left (norm_update_sub_update_le k x y) hL0))
      _ = (L + L) * ‖x - y‖ := by ring
  · have : Function.update x k 0 = x := by rw [← hx]; exact Function.update_eq_self k x
    simp [bdryVal, this]

/-- **Congruence of boundary data through boundary values, every `T ∈ ℝ ∪ {−∞}`.** -/
theorem isW01pZero_corr_congr_all {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {Y Yt : ℝ × (Fin d → ℝ) → ℂ} {Yx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Yxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hY : IsW12pSobolev p (neumannCyl k T) Y Yt Yx Yxx)
    {c₁ c₂ : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hK₁ : ∀ z, |c₁ z| ≤ K) (hK₂ : ∀ z, |c₂ z| ≤ K) (hL0 : 0 ≤ L)
    (hL₁ : ∀ t (x y : Fin d → ℝ), |c₁ (t, x) - c₁ (t, y)| ≤ L * ‖x - y‖)
    (hL₂ : ∀ t (x y : Fin d → ℝ), |c₂ (t, x) - c₂ (t, y)| ≤ L * ‖x - y‖)
    (hbd : ∀ z ∈ neumannCyl k T, (bdryVal k c₁ z - bdryVal k c₂ z) * Y z = 0)
    {h : ℝ × (Fin d → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k T) fun z => h z - (c₁ z : ℂ) * Y z) :
    IsW01pZero p (neumannCyl k T) fun z => h z - (c₂ z : ℂ) * Y z := by
  induction T using WithBot.recBotCoe with
  | coe T =>
    exact isW01pZero_corr_congr hp1 hp k T hY hc₁ hc₂ hK₁ hK₂ hL0 hL₁ hL₂ hbd hB
  | bot =>
    rw [HalfSpaceOblique.neumannCyl_bot] at hY hbd hB ⊢
    have happ := BoundaryStraightening.IsW12pSobolev.exists_smooth_seq hp1 hp (k := k) hY
    have h₁ := isW01pZero_sub_bdryVal_mul_halfCyl hp1 hp k hY.1 hY.2.2.1 happ hc₁ hK₁ hL0 hL₁
    have h₂ := isW01pZero_sub_bdryVal_mul_halfCyl hp1 hp k hY.1 hY.2.2.1 happ hc₂ hK₂ hL0 hL₂
    have H := (hB.add' h₁).sub h₂
    refine H.congr_ae ?_
    filter_upwards [ae_restrict_mem (BoundaryStraightening.isOpen_halfCyl k).measurableSet] with z
        hz
    have e := hbd z hz
    simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_sub]
    linear_combination (-1 : ℂ) * e

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The straightened boundary condition for every `T ∈ [−∞, ∞)`

`isW01pZero_bdryVal`, `isW01pZero_straight_bdry` and `isW01pZero_straightenGlob_bdry` are stated
on `Q_T = {t > T, x_0 > 0}` with `T ∈ ℝ`. This section gives the same statements for every
`T : WithBot ℝ`; for `T = −∞` the cylinder is the half-space `{x_k > 0}`
(`HalfSpaceOblique.neumannCyl_bot`), and the smooth approximations of `v` and `D_j v` are those
of `BoundaryStraightening.IsW12pSobolev.exists_smooth_seq`, `…_dx`, with the half-space form
`isW01pZero_sub_bdryVal_mul_halfCyl` of the boundary-value lemma.

* `isW01pZero_bdryVal_all`: coefficients may be replaced by their boundary values;
* `isW01pZero_straight_bdry_all`: the Robin condition after a sign-preserving `C^{1,1}` change of
  variables (coefficient hypotheses as in `isW01pZero_straight_bdry`);
* `isW01pZero_straightenGlob_bdry_all`: the normalised condition becomes
  `D_0(u ∘ Ψ̃) + m (u ∘ Ψ̃) − g ∘ Ψ̃ ∈ W̊^{0,1}_p` after straightening.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Chapter 2, §2 (the spaces `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

/-- **Boundary values of the coefficients, every `T : WithBot ℝ`** (`isW01pZero_bdryVal` for
`T ∈ ℝ`; the half-space for `T = ⊥`). -/
theorem isW01pZero_bdryVal_all {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d)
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
      fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z) :
    IsW01pZero p (neumannCyl k T)
      fun z => ∑ i, (bdryVal k (β i) z : ℂ) * vx i z + (bdryVal k γ z : ℂ) * v z - g z := by
  induction T using WithBot.recBotCoe with
  | coe T => exact isW01pZero_bdryVal hp1 hp k T hv hβc hβK hβL hγc hγK hγL hL0 hB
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
    have H := hB.sub (h1.add' h2)
    refine H.congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Complex.ofReal_sub]
    rw [← sub_eq_zero]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring

variable {n : ℕ}

/-- **`isW01pZero_straight_bdry` for every `T : WithBot ℝ`.** -/
theorem isW01pZero_straight_bdry_all {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : WithBot ℝ)
    {Φ Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {KΦ LΦ : ℝ≥0}
    {MΦ HΦ : ℝ} (hfam : IsC11Family Φ DΦ Φt KΦ LΦ MΦ HΦ) (hΦk : ∀ t x, 0 < Φ t x 0 ↔ 0 < x 0)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx)
    {h g : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl 0 T) fun z => h z - g z)
    {a : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {mh : ℝ × (Fin (n + 1) → ℝ) → ℝ} {K L : ℝ}
    (hac : ∀ i, Continuous (a i)) (haK : ∀ i z, |a i z| ≤ K)
    (haL : ∀ i t (x y : Fin (n + 1) → ℝ), |a i (t, x) - a i (t, y)| ≤ L * ‖x - y‖)
    (hmc : Continuous mh) (hmK : ∀ z, |mh z| ≤ K)
    (hmL : ∀ t (x y : Fin (n + 1) → ℝ), |mh (t, x) - mh (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    (hid : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      ∑ i, (a i z : ℂ) * chainDXT ux Φ DΦ i z + (mh z : ℂ) * u (timeMap Φ z) = h (timeMap Φ z))
    (hbd : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      (bdryVal 0 (a 0) z = 1 ∧ ∀ j : Fin n, bdryVal 0 (a j.succ) z = 0) ∨
        (u (timeMap Φ z) = 0 ∧ ∀ i, chainDXT ux Φ DΦ i z = 0)) :
    IsW01pZero p (neumannCyl 0 T) fun z =>
      chainDXT ux Φ DΦ 0 z + (bdryVal 0 mh z : ℂ) * u (timeMap Φ z) - g (timeMap Φ z) := by
  have h1 := IsW01pZero.comp_timeMap_neumannCyl hp1 hp hB hfam hΦk
  have hw := IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hu hfam hΦk
  have h2 : IsW01pZero p (neumannCyl 0 T) fun z =>
      ∑ i, (a i z : ℂ) * chainDXT ux Φ DΦ i z + (mh z : ℂ) * u (timeMap Φ z) -
        g (timeMap Φ z) := by
    refine h1.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
    rw [hid z hz]
  have h3 := isW01pZero_bdryVal_all hp1 hp 0 T hw hac haK haL hmc hmK hmL hL0 h2
  refine h3.congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
  rcases hbd z hz with ⟨h0, hj⟩ | ⟨hu0, hux0⟩
  · rw [Fin.sum_univ_succ, h0]
    simp [hj]
  · simp [hu0, hux0]

variable {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- **`isW01pZero_straightenGlob_bdry` for every `T : WithBot ℝ`.** Same hypotheses, with
`T : WithBot ℝ`; the proof is that of the `T ∈ ℝ` statement with
`isW01pZero_straight_bdry_all`. -/
theorem isW01pZero_straightenGlob_bdry_all {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {r τ t₀ : ℝ}
    (hr : 0 < r) (y₀ : EuclideanSpace ℝ (Fin n)) {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {KΦ LΦ : ℝ≥0} {MΦ HΦ : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
      Φt KΦ LΦ MΦ HΦ)
    (hΦk : ∀ t x, 0 < straightenGlob ψ V1 V' r τ t₀ y₀ t x 0 ↔ 0 < x 0)
    {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {Km Lm Hm : ℝ} (hm : IsBoundaryCoeff θ Km Lm Hm m)
    (hLm : 0 ≤ Lm) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : WithBot ℝ)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx)
    {g : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl 0 T) fun z =>
      ((1 + V1 (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℝ) : ℂ) * ux 0 z +
        ∑ j : Fin n, (V' j (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * ux j.succ z +
        (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * u z - g z)
    (hsupp : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      ¬(|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₀) < r) →
        u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) = 0 ∧
          ∀ k, ux k (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) = 0) :
    IsW01pZero p (neumannCyl 0 T) fun z =>
      chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀) 0 z +
        (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) *
          u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) -
        g (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) := by
  set Φ := straightenGlob ψ V1 V' r τ t₀ y₀ with hΦ_def
  set DΦ := straightenGlobD ψ V1 V' r τ t₀ y₀
  have hK : 0 ≤ K := (abs_nonneg _).trans (hV.abs_le 0)
  have hKm : 0 ≤ Km := (abs_nonneg _).trans (hm.abs_le 0)
  have hM := hfam.M_nonneg
  set mh : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z => m (z.1, WithLp.toLp 2 (Fin.tail (Φ z.1 z.2)))
  set Ka := LΦ * (1 + K) + Km
  set La := (LΦ * (L * eucC n) * MΦ + LΦ * KΦ * LΦ * (1 + K)) + Lm * eucC n * MΦ
  have hLa1 : LΦ * (L * eucC n) * MΦ + LΦ * KΦ * LΦ * (1 + K) ≤ La :=
    le_add_of_nonneg_right (by positivity)
  have hLa2 : Lm * eucC n * MΦ ≤ La := le_add_of_nonneg_left (by positivity)
  have hcK := norm_normalVec_le (V1 := V1) (V' := V') hV hV'
  have hcL : ∀ t (x y : Fin (n + 1) → ℝ),
      ‖normalVec V1 V' (t, x) - normalVec V1 V' (t, y)‖ ≤ L * eucC n * ‖x - y‖ :=
    norm_normalVec_sub_le hV hV' hL
  have hfix : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      (|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₀) < r) →
        Φ z.1 (Function.update z.2 0 0) = Function.update z.2 0 0 := fun z _ hin =>
    straightenGlob_bdry_fix hr y₀ hin.1 hin.2.le (by simp)
  have H := isW01pZero_straight_bdry_all hp1 hp T hfam hΦk hu
    (h := fun z => ((1 + V1 (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℝ) : ℂ) * ux 0 z +
        ∑ j : Fin n, (V' j (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * ux j.succ z +
        (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * u z) hB
    (a := pullCoeff Φ DΦ (normalVec V1 V')) (mh := mh) (K := Ka) (L := La)
    (fun i => continuous_pullCoeff hfam (continuous_normalVec hV hV' hθ) i)
    (fun i z => (abs_pullCoeff_le hfam hcK i z).trans (le_add_of_nonneg_right hKm))
    (fun i t x y => (abs_pullCoeff_sub_le hfam hcK (by positivity) hcL i t x y).trans
      (mul_le_mul_of_nonneg_right hLa1 (norm_nonneg _)))
    ((hm.continuous hθ).comp (continuous_fst.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j : Fin n =>
        (continuous_apply j.succ).comp (continuous_snd.comp hfam.continuous_timeMap)))))
    (fun z => (hm.abs_le _).trans (le_add_of_nonneg_left (by positivity)))
    (fun t x y => by
      refine (hm.lip _ _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hLa2 (norm_nonneg _))
      have h1 := norm_tail_toLp_sub_le (Φ t x) (Φ t y)
      have h2 := hfam.norm_sub_le t x y
      calc Lm * ‖WithLp.toLp 2 (Fin.tail (Φ t x)) - WithLp.toLp 2 (Fin.tail (Φ t y))‖
          ≤ Lm * (eucC n * (MΦ * ‖x - y‖)) := by gcongr; exact h1.trans (by gcongr)
        _ = Lm * eucC n * MΦ * ‖x - y‖ := by ring)
    (by positivity)
    (fun z _ => by
      rw [sum_pullCoeff_mul_chainDXT hfam, Fin.sum_univ_succ, normalVec_zero]
      simp only [normalVec_succ, timeMap, mh])
    (fun z hz => by
      by_cases hin : |z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₀) < r
      · left
        have hD : DΦ (z.1, Function.update z.2 0 0).1 (z.1, Function.update z.2 0 0).2
            (Pi.single 0 1) = normalVec V1 V' (timeMap Φ (z.1, Function.update z.2 0 0)) := by
          simp only [timeMap]
          rw [hfix z hz hin]
          exact straightenGlobD_bdry_single hV hV' hθ hψ hψc hψ1 hr y₀ hin.1 hin.2 (by simp)
        refine ⟨?_, fun j => ?_⟩
        · simp only [bdryVal]; rw [pullCoeff_eq_single hfam hD]; simp
        · simp only [bdryVal]; rw [pullCoeff_eq_single hfam hD]
          simp [Fin.succ_ne_zero]
      · right
        obtain ⟨h0, h1⟩ := hsupp z hz hin
        exact ⟨h0, fun i => by simp [chainDXT, h1]⟩)
  refine H.congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
  by_cases hin : |z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₀) < r
  · simp only [bdryVal, mh, hfix z hz hin, Fin.tail_update_zero]
  · simp [(hsupp z hz hin).1]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Normalisation of the flattened boundary condition, once per chart

Boundary piece of the bounded-domain assembly, original coordinates. For a flattening chart
pair `(Ψ, Φ)` with chart ball `B_r(y₀)` (sup norm) the boundary coefficients after flattening are
`f_i = sliceCoeff β Ψ (invCoeff DΨ) i` on the flat boundary. Obliqueness gives `|f_0| ≥ δ′ > 0`
at EVERY flat point of `B_{r/2}(y₀)` (`oblique_flat_le_of_mem_ball`; the chart neighbourhood is
replaced by the image `Ψ(B_{r/8}(y))`, which is open because `Ψ` is a `C¹` map with invertible
derivative, `isOpenMap_of_antilipschitz`). The set of these flat points is convex, so `f_0` has
one sign `s` there, and the normalised coefficients

* `V¹ = blend(s f_0 − 1, 0)`, `V′_j = blend(s f_{j+1}, 0)`, `m = blend(s γ(t, Ψ(0, y′)), 0)`,

blended with the sup-norm cut-off `chartCut y₀ (r/4)` (`= 1` where `(0, y′) ∈ B̄_{r/4}(y₀)`,
`= 0` off `B_{r/2}(y₀)`) are fixed by the chart alone: they do not depend on a base point. For
`v` supported over `B̄_{r/4}(y₀)`, which contains the flat image of the chart neighbourhood, the
flattened boundary condition implies the normalised one (`exists_chart_normalised_flat_bdry`),
for every `T ∈ [−∞, ∞)`.

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### The chart map is open -/

/-- A `C¹` antilipschitz map of `ℝ^d` is open (inverse function theorem). -/
theorem isOpenMap_of_antilipschitz {d : ℕ} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hDΨ : Continuous DΨ) {L : ℝ≥0} (hanti : AntilipschitzWith L Ψ) : IsOpenMap Ψ := by
  have hinj : ∀ y, Function.Injective (DΨ y : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := fun y v w h => by
    have := norm_le_mul_norm_fderiv_of_antilipschitz (hΨ y) hanti (v - w)
    have h' : DΨ y v = DΨ y w := h
    rw [map_sub, h', sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  let e : (Fin d → ℝ) → (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) := fun y =>
    (LinearEquiv.ofInjectiveEndo _ (hinj y)).toContinuousLinearEquiv
  refine isOpenMap_of_hasStrictFDerivAt_equiv (f' := e) fun y => ?_
  have he : ((e y : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) = DΨ y := by
    ext v; rfl
  rw [he]
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Filter.Eventually.of_forall hΨ)
    hDΨ.continuousAt

/-- **Obliqueness at every flat point of the half chart ball.** For a chart pair on `B_r(y₀)`
and a flat point `y ∈ B_{r/2}(y₀)`, `y_0 = 0`, the flattened normal component satisfies the
bound of `oblique_flat_le` (no chart neighbourhood needed). -/
theorem oblique_flat_le_of_mem_ball {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : Continuous DΨ) {M : ℝ} (hM : ∀ y, ‖DΨ y‖ ≤ M)
    {L : ℝ≥0} (hanti : AntilipschitzWith L Ψ) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : Continuous DΦ) {y₀ : Fin (n + 1) → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) {δ : ℝ} {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|)
    (t : ℝ) {y : Fin (n + 1) → ℝ} (hy : y ∈ ball y₀ (r / 2)) (hy0 : y ⟨0, n.succ_pos⟩ = 0) :
    δ ≤ ‖(euc (n + 1)).symm.toContinuousLinearMap‖ * M *
      |∑ k, β k (t, Ψ y) * invCoeff DΨ y k ⟨0, n.succ_pos⟩| := by
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hdy : dist y y₀ < r / 2 := hy
  have hr : 0 < r / 2 := lt_of_le_of_lt dist_nonneg hdy
  have hsub : ball y (r / 2) ⊆ ball y₀ r := fun w hw => by
    rw [mem_ball] at hw ⊢; linarith [dist_triangle w y y₀]
  set W : Set (EuclideanSpace ℝ (Fin (n + 1))) := WithLp.ofLp ⁻¹' (Ψ '' ball y (r / 2 / 4))
  have hWo : IsOpen W := ((isOpenMap_of_antilipschitz hΨ hDΨ hanti) _ isOpen_ball).preimage
    (PiLp.continuous_ofLp 2 _)
  have hWsub : ∀ w, WithLp.toLp 2 (Ψ w) ∈ W → w ∈ ball y (r / 2 / 4) := fun w hw => by
    obtain ⟨w', hw', he⟩ := hw
    rwa [← hanti.injective he]
  have hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x := fun x hx => by
    obtain ⟨w', hw', he⟩ := hx
    have hw'r : w' ∈ ball y₀ r := hsub (ball_subset_ball (by linarith) hw')
    rw [← he, hΦΨ w' hw'r]
  have hyW : WithLp.toLp 2 (Ψ y) ∈ W := ⟨y, mem_ball_self (by positivity), rfl⟩
  have hyr : y ∈ ball y₀ r := hsub (mem_ball_self hr)
  exact oblique_flat_le n.succ_pos hΩo hΨ hDΨ hM hΦ hDΦ
    (fun w hw => hflat w (hsub hw)) (fun w hw => hΦΨ w (hsub hw)) hWo hWsub hΨΦ hobl t hyW
    (mem_frontier_of_flat n.succ_pos hΩo hΨc hflat hyr hy0)

/-! ### Geometry of the sup ball -/

/-- `posProj` moves a point at most `|c_0|` farther from `c` (sup distance). -/
theorem dist_posProj_le (y c : Fin (n + 1) → ℝ) :
    dist (posProj y) c ≤ max (dist y c) |c ⟨0, n.succ_pos⟩| := by
  refine (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).2 fun l => ?_
  by_cases hl : l = ⟨0, n.succ_pos⟩
  · subst hl
    simp only [posProj, Function.update_self, Real.dist_eq]
    rcases le_total 0 (y ⟨0, n.succ_pos⟩) with h | h
    · rw [max_eq_left h]
      exact le_max_of_le_left (by
        have := dist_le_pi_dist y c ⟨0, n.succ_pos⟩; rwa [Real.dist_eq] at this)
    · rw [max_eq_right h, zero_sub, abs_neg]
      exact le_max_right _ _
  · simp only [posProj, Function.update_of_ne hl]
    exact le_max_of_le_left (dist_le_pi_dist y c l)

/-- Setting the normal coordinate to `0` keeps a point in `B̄_ρ(c)` when `|c_0| ≤ ρ`. -/
theorem update_zero_mem_closedBall {y c : Fin (n + 1) → ℝ} {ρ : ℝ}
    (hy : y ∈ closedBall c ρ) (hc : |c ⟨0, n.succ_pos⟩| ≤ ρ) :
    Function.update y ⟨0, n.succ_pos⟩ 0 ∈ closedBall c ρ := by
  rw [mem_closedBall] at hy ⊢
  refine (dist_pi_le_iff (dist_nonneg.trans hy)).2 fun l => ?_
  by_cases hl : l = ⟨0, n.succ_pos⟩
  · subst hl
    simpa [Real.dist_eq, abs_sub_comm] using hc
  · rw [Function.update_of_ne hl]
    exact (dist_le_pi_dist y c l).trans hy

/-- The flat projection of the centre is within `|y₀_0|` of `y₀`. -/
theorem dist_slice_tail_le (y₀ : Fin (n + 1) → ℝ) :
    dist (slice (WithLp.toLp 2 (Fin.tail y₀))) y₀ ≤ |y₀ ⟨0, n.succ_pos⟩| := by
  rw [← update_zero_eq_slice]
  refine (dist_pi_le_iff (abs_nonneg _)).2 fun l => ?_
  by_cases hl : l = ⟨0, n.succ_pos⟩
  · subst hl
    simp [Real.dist_eq]
  · rw [Function.update_of_ne hl, dist_self]
    exact abs_nonneg _

/-- A chart ball containing a flat point over `B_{r/4}(y₀)` has `|y₀_0| < r/4`. -/
theorem abs_center_lt_of_slice {y₀ : Fin (n + 1) → ℝ} {r : ℝ} {y₁ : EuclideanSpace ℝ (Fin n)}
    (h : slice y₁ ∈ ball y₀ (r / 4)) : |y₀ ⟨0, n.succ_pos⟩| < r / 4 := by
  have := dist_le_pi_dist (slice y₁) y₀ ⟨0, n.succ_pos⟩
  rw [slice_zero, Real.dist_eq, zero_sub, abs_neg] at this
  exact this.trans_lt h

theorem slice_add_smul (a b : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    slice (a • x + b • y) = a • slice x + b • slice y := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [slice]
  · simp [slice]

/-- The flat points of a sup ball form a convex set. -/
theorem convex_slice_preimage (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ) :
    Convex ℝ {y' : EuclideanSpace ℝ (Fin n) | slice y' ∈ ball y₀ ρ} := by
  intro x hx y hy a b ha hb hab
  change slice (a • x + b • y) ∈ ball y₀ ρ
  rw [slice_add_smul]
  exact convex_ball y₀ ρ hx hy ha hb hab

/-! ### The chart cut-off and the normalised coefficients -/

/-- The sup-norm cut-off of the flat boundary of a chart: `ballCut y₀ ρ (0, y′)`. -/
noncomputable def chartCut (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ) (y' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ballCut y₀ ρ (slice y')

theorem lipschitzWith_chartCut (y₀ : Fin (n + 1) → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (ρ⁻¹).toNNReal (chartCut (n := n) y₀ ρ) := by
  have h := (lipschitzWith_ballCut y₀ hρ).comp (lipschitzWith_slice (n := n))
  rw [mul_one] at h
  exact h

theorem chartCut_eq_one {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {y' : EuclideanSpace ℝ (Fin n)} (h : slice y' ∈ closedBall y₀ ρ) : chartCut y₀ ρ y' = 1 :=
  ballCut_eq_one hρ h

/-- `V¹ = blend(s f_0 − 1, 0)` with the chart cut-off. -/
noncomputable def chartV1 (f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ) : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
  blend (chartCut y₀ ρ) (fun q => s * f 0 q - 1) 0

/-- `V′_j = blend(s f_{j+1}, 0)` with the chart cut-off. -/
noncomputable def chartV' (f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ) (j : Fin n) : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
  blend (chartCut y₀ ρ) (fun q => s * f j.succ q) 0

/-- `m = blend(s γ(t, Ψ(0, y′)), 0)` with the chart cut-off. -/
noncomputable def chartM (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ) (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (s : ℝ) (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ) : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
  blend (chartCut y₀ ρ) (fun q => s * sliceVal γ Ψ q) 0

/-- **Chart-normalised coefficients for a fixed sign.** Bounds of `f_i` on the flat points of
`B_{2ρ}(y₀)`, `s f_0 ≥ δ′` there, `|s| = 1`. -/
theorem chartCoeff_of_sign {f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {y₀ : Fin (n + 1) → ℝ} {ρ θ K₀ L₀ H₀ s δ' : ℝ} (hρ : 0 < ρ) (hK₀ : 0 ≤ K₀)
    (hL₀ : 0 ≤ L₀) (hH₀ : 0 ≤ H₀)
    (hfK : ∀ i t y, slice y ∈ ball y₀ (2 * ρ) → |f i (t, y)| ≤ K₀)
    (hfL : ∀ i t y, slice y ∈ ball y₀ (2 * ρ) → ∀ y', slice y' ∈ ball y₀ (2 * ρ) →
      |f i (t, y) - f i (t, y')| ≤ L₀ * ‖y - y'‖)
    (hfH : ∀ i t t' y, slice y ∈ ball y₀ (2 * ρ) → |f i (t, y) - f i (t', y)| ≤ H₀ * |t - t'| ^ θ)
    (hs : |s| = 1) (hlow : ∀ t y, slice y ∈ ball y₀ (2 * ρ) → δ' ≤ s * f 0 (t, y)) :
    IsBoundaryCoeff θ (K₀ + 1) (L₀ + (K₀ + 1) * (ρ⁻¹).toNNReal) H₀ (chartV1 f s y₀ ρ) ∧
      (∀ j, IsBoundaryCoeff θ (K₀ + 1) (L₀ + (K₀ + 1) * (ρ⁻¹).toNNReal) H₀
        (chartV' f s y₀ ρ j)) ∧
      (∀ q, min δ' 1 ≤ 1 + chartV1 f s y₀ ρ q) ∧
      (∀ t y, slice y ∈ closedBall y₀ ρ → 1 + chartV1 f s y₀ ρ (t, y) = s * f 0 (t, y)) ∧
      ∀ j t y, slice y ∈ closedBall y₀ ρ → chartV' f s y₀ ρ j (t, y) = s * f j.succ (t, y) := by
  set S : Set (EuclideanSpace ℝ (Fin n)) := {y | slice y ∈ ball y₀ (2 * ρ)}
  have hχ0 : ∀ y, 0 ≤ chartCut y₀ ρ y := fun y => ballCut_nonneg _ _ _
  have hχ1 : ∀ y, chartCut y₀ ρ y ≤ 1 := fun y => ballCut_le_one _ _ _
  have hχS : ∀ y ∉ S, chartCut y₀ ρ y = 0 := fun y hy => ballCut_eq_zero hρ hy
  have hb : ∀ i (a : ℝ), _ := fun i a => smul_sub_bounds (S := S) (a := a) (θ := θ) hs
    (fun t y hy => hfK i t y hy) (fun t y hy y' hy' => hfL i t y hy y' hy')
    (fun t t' y hy => hfH i t t' y hy)
  obtain ⟨h1K, h1L, h1H⟩ := hb 0 1
  have hB1 := isBoundaryCoeff_blend hχ0 hχ1 (lipschitzWith_chartCut y₀ hρ) hχS (b := 0)
    (f := fun q => s * f 0 q - 1) (add_nonneg hK₀ (abs_nonneg _)) hL₀ hH₀ h1K h1L h1H
  have hKeq : K₀ + |(1 : ℝ)| + |(0 : ℝ)| = K₀ + 1 := by simp
  refine ⟨?_, fun j => ?_, fun q => ?_, fun t y hy => ?_, fun j t y hy => ?_⟩
  · exact isBoundaryCoeff_of_le hB1 hKeq.le (by rw [hKeq]) le_rfl
  · obtain ⟨hjK, hjL, hjH⟩ := hb j.succ 0
    simp only [sub_zero, abs_zero, add_zero] at hjK hjL hjH
    have hBj := isBoundaryCoeff_blend hχ0 hχ1 (lipschitzWith_chartCut y₀ hρ) hχS (b := 0)
      (f := fun q => s * f j.succ q) hK₀ hL₀ hH₀ hjK hjL hjH
    refine isBoundaryCoeff_of_le hBj (by simp) ?_ le_rfl
    simp only [abs_zero, add_zero]
    gcongr
    linarith
  · have h := le_blend hχ0 hχ1 hχS (f := fun q => s * f 0 q - 1) (b := 0) (c := min δ' 1 - 1)
      (by linarith [min_le_right δ' 1])
      (fun t y hy => by linarith [min_le_left δ' 1, hlow t y hy]) q
    change min δ' 1 - 1 ≤ chartV1 f s y₀ ρ q at h
    linarith
  · have h : chartV1 f s y₀ ρ (t, y) = s * f 0 (t, y) - 1 :=
      blend_eq_of_mem (chartCut_eq_one hρ hy)
    linarith
  · exact blend_eq_of_mem (chartCut_eq_one hρ hy)

/-- **Sign normalisation over the chart.** Bounds on the flat points of `B_{4ρ}(y₀)`,
`|f_0| ≥ δ′ > 0` on those of `B_{2ρ}(y₀)`, `θ > 0`: some sign `s = ±1` works. -/
theorem exists_sign_chartCoeff {f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {y₀ : Fin (n + 1) → ℝ} {ρ θ K₀ L₀ H₀ δ' : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hK₀ : 0 ≤ K₀) (hL₀ : 0 ≤ L₀) (hH₀ : 0 ≤ H₀) (hδ' : 0 < δ')
    (hfK : ∀ i t y, slice y ∈ ball y₀ (4 * ρ) → |f i (t, y)| ≤ K₀)
    (hfL : ∀ i t y, slice y ∈ ball y₀ (4 * ρ) → ∀ y', slice y' ∈ ball y₀ (4 * ρ) →
      |f i (t, y) - f i (t, y')| ≤ L₀ * ‖y - y'‖)
    (hfH : ∀ i t t' y, slice y ∈ ball y₀ (4 * ρ) → |f i (t, y) - f i (t', y)| ≤ H₀ * |t - t'| ^ θ)
    (hobl : ∀ t y, slice y ∈ ball y₀ (2 * ρ) → δ' ≤ |f 0 (t, y)|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      IsBoundaryCoeff θ (K₀ + 1) (L₀ + (K₀ + 1) * (ρ⁻¹).toNNReal) H₀ (chartV1 f s y₀ ρ) ∧
      (∀ j, IsBoundaryCoeff θ (K₀ + 1) (L₀ + (K₀ + 1) * (ρ⁻¹).toNNReal) H₀
        (chartV' f s y₀ ρ j)) ∧
      (∀ q, min δ' 1 ≤ 1 + chartV1 f s y₀ ρ q) ∧
      (∀ t y, slice y ∈ closedBall y₀ ρ → 1 + chartV1 f s y₀ ρ (t, y) = s * f 0 (t, y)) ∧
      ∀ j t y, slice y ∈ closedBall y₀ ρ → chartV' f s y₀ ρ j (t, y) = s * f j.succ (t, y) := by
  have h22 : 2 * (2 * ρ) = 4 * ρ := by ring
  have hsub : ∀ y, slice y ∈ ball y₀ (2 * ρ) → slice y ∈ ball y₀ (4 * ρ) := fun y hy =>
    ball_subset_ball (by linarith) hy
  -- continuity of `f_0` through the blend with `chartCut y₀ (2ρ)`
  have hB2 := isBoundaryCoeff_blend (fun y => ballCut_nonneg y₀ (2 * ρ) (slice y))
    (fun y => ballCut_le_one y₀ (2 * ρ) (slice y)) (lipschitzWith_chartCut y₀ (by positivity))
    (S := {y | slice y ∈ ball y₀ (4 * ρ)}) (fun y hy => ballCut_eq_zero (by positivity)
      (by rwa [h22])) (b := 0) (f := f 0) hK₀ hL₀ hH₀ (fun t y hy => hfK 0 t y hy)
    (fun t y hy y' hy' => hfL 0 t y hy y' hy') (fun t t' y hy => hfH 0 t t' y hy)
  have hcont : ContinuousOn (f 0)
      ((univ : Set ℝ) ×ˢ {y : EuclideanSpace ℝ (Fin n) | slice y ∈ ball y₀ (2 * ρ)}) :=
    (hB2.continuous hθ).continuousOn.congr fun q hq =>
      (blend_eq_of_mem (chartCut_eq_one (by positivity) (ball_subset_closedBall hq.2))).symm
  have hpc : IsPreconnected
      ((univ : Set ℝ) ×ˢ {y : EuclideanSpace ℝ (Fin n) | slice y ∈ ball y₀ (2 * ρ)}) :=
    isPreconnected_univ.prod (convex_slice_preimage y₀ (2 * ρ)).isPreconnected
  have hK : ∀ i t y, slice y ∈ ball y₀ (2 * ρ) → |f i (t, y)| ≤ K₀ :=
    fun i t y hy => hfK i t y (hsub y hy)
  have hL : ∀ i t y, slice y ∈ ball y₀ (2 * ρ) → ∀ y', slice y' ∈ ball y₀ (2 * ρ) →
      |f i (t, y) - f i (t, y')| ≤ L₀ * ‖y - y'‖ :=
    fun i t y hy y' hy' => hfL i t y (hsub y hy) y' (hsub y' hy')
  have hH : ∀ i t t' y, slice y ∈ ball y₀ (2 * ρ) → |f i (t, y) - f i (t', y)| ≤
      H₀ * |t - t'| ^ θ := fun i t t' y hy => hfH i t t' y (hsub y hy)
  rcases sign_const_of_abs_ge hpc hcont hδ' (fun q hq => hobl q.1 q.2 hq.2) with h | h
  · exact ⟨1, Or.inl rfl, chartCoeff_of_sign hρ hK₀ hL₀ hH₀ hK hL hH (by simp)
      fun t y hy => by simpa using h (t, y) ⟨mem_univ _, hy⟩⟩
  · exact ⟨-1, Or.inr rfl, chartCoeff_of_sign hρ hK₀ hL₀ hH₀ hK hL hH (by simp)
      fun t y hy => by have := h (t, y) ⟨mem_univ _, hy⟩; linarith⟩

/-! ### Global coefficients with a chart centre off the slice -/

/-- `isBoundaryCoeff_globCoeff` for a centre with `|y₁_0| < 2ρ` (instead of `y₁_0 ≥ 0`). -/
theorem isBoundaryCoeff_globCoeff_of_abs {f : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {y₁ : Fin (n + 1) → ℝ} {ρ θ K L H : ℝ} (hρ : 0 < ρ) (hy₁ : |y₁ ⟨0, n.succ_pos⟩| < 2 * ρ)
    (hK0 : 0 ≤ K) (hL0 : 0 ≤ L) (hH0 : 0 ≤ H)
    (hfK : ∀ t, ∀ y ∈ ball y₁ (2 * ρ), 0 ≤ y ⟨0, n.succ_pos⟩ → |f (t, y)| ≤ K)
    (hfL : ∀ t, ∀ y ∈ ball y₁ (2 * ρ), 0 ≤ y ⟨0, n.succ_pos⟩ → ∀ y' ∈ ball y₁ (2 * ρ),
      0 ≤ y' ⟨0, n.succ_pos⟩ → |f (t, y) - f (t, y')| ≤ L * ‖y - y'‖)
    (hfH : ∀ t t', ∀ y ∈ ball y₁ (2 * ρ), 0 ≤ y ⟨0, n.succ_pos⟩ →
      |f (t, y) - f (t', y)| ≤ H * |t - t'| ^ θ) :
    IsBoundaryCoeff θ K (L + K * ρ⁻¹) H (globCoeff f y₁ ρ) := by
  have hP : ∀ y ∈ ball y₁ (2 * ρ), posProj y ∈ ball y₁ (2 * ρ) := fun y hy =>
    mem_ball.2 ((dist_posProj_le y y₁).trans_lt (max_lt hy hy₁))
  obtain ⟨h, -, -⟩ := isBoundaryCoeff_ballBlend (f := fun q : ℝ × (Fin (n + 1) → ℝ) =>
      f (q.1, posProj q.2)) (b := 0) (θ := θ) hρ hK0 hL0 hH0
    (fun t y hy => hfK t _ (hP y hy) (posProj_zero_nonneg y))
    (fun t y hy y' hy' => (hfL t _ (hP y hy) (posProj_zero_nonneg y) _ (hP y' hy')
      (posProj_zero_nonneg y')).trans (mul_le_mul_of_nonneg_left (norm_posProj_sub_le y y') hL0))
    (fun t t' y hy => hfH t t' _ (hP y hy) (posProj_zero_nonneg y))
  refine isBoundaryCoeff_of_le h (by simp) (le_of_eq ?_) le_rfl
  rw [abs_zero, add_zero, Real.coe_toNNReal _ (inv_pos.2 hρ).le]

/-! ### The normalised boundary condition, once per chart -/

/-- **The flattened boundary condition, normalised once per chart.** Chart-pair data on the
sup ball `B_r(y₀)` (no chart neighbourhood needed), `|y₀_0| < r/4` (true as soon as the chart
neighbourhood contains a flat point: `abs_center_lt_of_slice`), coefficient bounds in the form of
the target theorem, obliqueness with `δ > 0`. Then there are a sign `s = ±1` and constants such that
the chart coefficients `V¹ = chartV1 f s y₀ (r/4)`, `V′ = chartV' f s y₀ (r/4)`,
`m = chartM γ Ψ s y₀ (r/4)` (`f = sliceCoeff β Ψ (invCoeff DΨ)`) are in `M_θ`, `1 + V¹ ≥ c > 0`,
and for every `T ∈ [−∞, ∞)` and every `v ∈ W^{1,2}_p(Q_T)` vanishing with `Dv` on `Q_T` outside
`B̄_{r/4}(y₀)`, the flattened boundary condition implies the normalised one. -/
theorem exists_chart_normalised_flat_bdry {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {KΨ LΨ KΦ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ) {y₀ : Fin (n + 1) → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) (hy₀ : |y₀ ⟨0, n.succ_pos⟩| < r / 4)
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {θ K Lc H δ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (hγK : ∀ t, ∀ x ∈ closure Ω, |γ (t, WithLp.ofLp x)| ≤ K)
    (hγL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hγH : ∀ t s, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) (hδ : 0 < δ)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|) :
    ∃ s c K' L' H' Km Lm : ℝ, (s = 1 ∨ s = -1) ∧ 0 < c ∧ 0 ≤ L' ∧ 0 ≤ H' ∧ 0 ≤ Lm ∧
      IsBoundaryCoeff θ K' L' H' (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) ∧
      (∀ j, IsBoundaryCoeff θ K' L' H' (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4) j)) ∧
      (∀ q, c ≤ 1 + chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4) q) ∧
      IsBoundaryCoeff θ Km Lm H (chartM γ Ψ s y₀ (r / 4)) ∧
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ (T : WithBot ℝ) {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {g : ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) v vt vx vxx →
        (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, r / 4 < dist z.2 y₀ →
            v z = 0 ∧ ∀ i, vx i z = 0) →
        IsW01pZero p (neumannCyl 0 T) (fun z =>
          ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * vx i z + (γ (spaceMap Ψ z) : ℂ) * v z - g z) →
        IsW01pZero p (neumannCyl 0 T) (fun z =>
          ((1 + chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)
              (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℝ) : ℂ) * vx 0 z +
            ∑ j : Fin n, (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4) j
              (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * vx j.succ z +
            (chartM γ Ψ s y₀ (r / 4) (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z -
              (s : ℂ) * g z) := by
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  set ρ : ℝ := r / 4 with hρ_def
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hy₀
  have h4ρ : 4 * ρ = r := by rw [hρ_def]; ring
  set f := sliceCoeff β Ψ (invCoeff DΨ)
  -- bounds of the slice coefficients on the flat points of the chart ball
  have hB := fun i => sliceCoeff_invCoeff_bounds
    (S := {y' : EuclideanSpace ℝ (Fin n) | slice y' ∈ ball y₀ r}) hΩo hΨ hM hanti hΦ hDΦ hflat
    hΦΨ (fun y' hy => hy) hβK hL0 hβL hβH i
  -- obliqueness on the flat points of `B_{r/2}(y₀)`
  set C := ‖(euc (n + 1)).symm.toContinuousLinearMap‖
  have hO : ∀ t y, slice y ∈ ball y₀ (2 * ρ) → δ ≤ C * MΨ * |f 0 (t, y)| := fun t y hy =>
    oblique_flat_le_of_mem_ball hΩo hΨ hDΨ.continuous hM hanti hΦ hDΦ.continuous hflat hΦΨ hobl
      t (by rwa [show 2 * ρ = r / 2 by rw [hρ_def]; ring] at hy) (slice_zero y)
  have hc₀ : slice (WithLp.toLp 2 (Fin.tail y₀)) ∈ ball y₀ (2 * ρ) :=
    mem_ball.2 ((dist_slice_tail_le y₀).trans_lt (by linarith))
  have hCM : 0 < C * MΨ := by
    refine lt_of_le_of_ne (mul_nonneg (norm_nonneg _) hM0) fun h => ?_
    have := hO 0 _ hc₀
    rw [← h, zero_mul] at this
    linarith
  have hlow : ∀ t y, slice y ∈ ball y₀ (2 * ρ) → δ / (C * MΨ) ≤ |f 0 (t, y)| :=
    fun t y hy => by rw [div_le_iff₀ hCM, mul_comm]; exact hO t y hy
  set KF : ℝ := (n + 1) * (K * LΨ)
  set LF : ℝ := (n + 1) * (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ))
  set LG : ℝ := Lc * eucC (n + 1) * MΨ
  have hKF : 0 ≤ KF := by positivity
  have hLF : 0 ≤ LF := by positivity
  have hLG : 0 ≤ LG := by positivity
  have hHF : (0 : ℝ) ≤ (n + 1) * (H * LΨ) := by positivity
  obtain ⟨s, hs, h1, h2, h3, hE0, hEj⟩ := exists_sign_chartCoeff (f := f) (y₀ := y₀) hρ hθ hKF
    hLF hHF (div_pos hδ hCM) (fun i t y hy => (hB i).1 t y (by rwa [h4ρ] at hy))
    (fun i t y hy y' hy' => (hB i).2.1 t y (by rwa [h4ρ] at hy) y' (by rwa [h4ρ] at hy'))
    (fun i t t' y hy => (hB i).2.2 t t' y (by rwa [h4ρ] at hy)) hlow
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  -- the coefficient `m`
  have h2r : ∀ y : EuclideanSpace ℝ (Fin n), slice y ∈ ball y₀ (2 * ρ) → slice y ∈ ball y₀ r :=
    fun y hy => ball_subset_ball (by linarith) hy
  obtain ⟨hmK, hmL, hmH⟩ := sliceVal_bounds
    (S := {y' : EuclideanSpace ℝ (Fin n) | slice y' ∈ ball y₀ (2 * ρ)}) hM0
    (norm_sub_le_of_fderiv_le hΨ hM)
    (fun y hy => mem_closure_of_slice hΩo hΨc hflat (h2r y hy)) hγK hL0 hγL hγH
  have hmB := isBoundaryCoeff_blend (fun y => ballCut_nonneg y₀ ρ (slice y))
    (fun y => ballCut_le_one y₀ ρ (slice y)) (lipschitzWith_chartCut y₀ hρ)
    (S := {y' : EuclideanSpace ℝ (Fin n) | slice y' ∈ ball y₀ (2 * ρ)})
    (fun y hy => ballCut_eq_zero hρ hy) (f := fun q => s * sliceVal γ Ψ q) (b := 0) (θ := θ)
    (K := K) (L := LG) hK hLG hH
    (fun t y hy => by rw [abs_mul, hs1, one_mul]; exact hmK t y hy)
    (fun t y hy y' hy' => by
      rw [← mul_sub, abs_mul, hs1, one_mul]; exact hmL t y hy y' hy')
    (fun t t' y hy => by rw [← mul_sub, abs_mul, hs1, one_mul]; exact hmH t t' y hy)
  -- global coefficients over `ℝ^{n+1}`
  have hFB := fun i => flatCoeff_bounds hΩo hΨ hM hanti hΦ hDΦ hflat hΦΨ hβK hL0 hβL hβH i
  have hGB := flatVal_bounds hΩo hΨ hM hflat hγK hL0 hγL hγH
  have hball : ball y₀ (2 * ρ) ⊆ ball y₀ r := ball_subset_ball (by linarith)
  have hy₀2 : |y₀ ⟨0, n.succ_pos⟩| < 2 * ρ := by linarith
  have hFc : ∀ i, IsBoundaryCoeff θ KF (LF + KF * ρ⁻¹) ((n + 1) * (H * LΨ))
      (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ) := fun i =>
    isBoundaryCoeff_globCoeff_of_abs hρ hy₀2 hKF hLF hHF
      (fun t y hy hy0 => (hFB i).1 t y (hball hy) hy0)
      (fun t y hy hy0 y' hy' hy0' => (hFB i).2.1 t y (hball hy) hy0 y' (hball hy') hy0')
      (fun t t' y hy hy0 => (hFB i).2.2 t t' y (hball hy) hy0)
  have hGc : IsBoundaryCoeff θ K (LG + K * ρ⁻¹) H
      (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ) :=
    isBoundaryCoeff_globCoeff_of_abs hρ hy₀2 hK hLG hH
      (fun t y hy hy0 => hGB.1 t y (hball hy) hy0)
      (fun t y hy hy0 y' hy' hy0' => hGB.2.1 t y (hball hy) hy0 y' (hball hy') hy0')
      (fun t t' y hy hy0 => hGB.2.2 t t' y (hball hy) hy0)
  set KK : ℝ := KF + K
  set LL : ℝ := (LF + KF * ρ⁻¹) + (LG + K * ρ⁻¹)
  have hLL : 0 ≤ LL := by positivity
  refine ⟨s, min (δ / (C * MΨ)) 1, _, _, _, K + |(0 : ℝ)|,
    LG + (K + |(0 : ℝ)|) * (ρ⁻¹).toNNReal, hs, lt_min (div_pos hδ hCM) one_pos, ?_, hHF,
    by positivity, h1, h2, h3, hmB, fun {p} hp1 hp T v vt vx vxx g hv hsupp hBd => ?_⟩
  · exact add_nonneg hLF (mul_nonneg (by linarith) (by positivity))
  -- replace by global coefficients
  have hB' : IsW01pZero p (neumannCyl 0 T) fun z =>
      ∑ i, (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ z : ℂ) * vx i z +
        (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ z : ℂ) * v z - g z := by
    refine hBd.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
    by_cases hzs : ρ < dist z.2 y₀
    · obtain ⟨h0, h1⟩ := hsupp z hz hzs
      simp [h0, h1]
    · have hzb : z.2 ∈ closedBall y₀ ρ := mem_closedBall.2 (not_lt.1 hzs)
      have hz0 : 0 ≤ z.2 ⟨0, n.succ_pos⟩ := hz.2.le
      obtain ⟨t, y⟩ := z
      simp only at hzb hz0
      simp only [globCoeff_eq hρ hzb hz0]
  have hW := isW01pZero_bdryVal_all hp1 hp 0 T hv
    (β := fun i => globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ)
    (γ := globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ)
    (K := KK) (L := LL) (fun i => (hFc i).continuous hθ)
    (fun i z => ((hFc i).abs_le z).trans (le_add_of_nonneg_right hK))
    (fun i t x y => ((hFc i).lip t x y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)))
    (hGc.continuous hθ) (fun z => (hGc.abs_le z).trans (le_add_of_nonneg_left hKF))
    (fun t x y => (hGc.lip t x y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)))
    hLL hB'
  -- multiply by `s` and identify the coefficients on the support
  refine (hW.smul (s : ℂ)).congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
  by_cases hzs : ρ < dist z.2 y₀
  · obtain ⟨h0, h1⟩ := hsupp z hz hzs
    simp [h0, h1]
  have hzb : z.2 ∈ closedBall y₀ ρ := mem_closedBall.2 (not_lt.1 hzs)
  have hzu := update_zero_mem_closedBall hzb hy₀.le
  have hzt : slice (WithLp.toLp 2 (Fin.tail z.2)) ∈ closedBall y₀ ρ := by
    rwa [← update_zero_eq_slice]
  have eF : ∀ i, bdryVal 0 (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ) z =
      f i (z.1, WithLp.toLp 2 (Fin.tail z.2)) := fun i =>
    (bdryVal_globCoeff hρ hzu).trans (bdryVal_flatCoeff β Ψ DΨ i z)
  have eG : bdryVal 0 (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ) z =
      sliceVal γ Ψ (z.1, WithLp.toLp 2 (Fin.tail z.2)) :=
    (bdryVal_globCoeff hρ hzu).trans (bdryVal_flatVal γ Ψ z)
  have e0 := hE0 z.1 _ hzt
  have ej := fun j => hEj j z.1 _ hzt
  have em : chartM γ Ψ s y₀ ρ (z.1, WithLp.toLp 2 (Fin.tail z.2)) =
      s * sliceVal γ Ψ (z.1, WithLp.toLp 2 (Fin.tail z.2)) :=
    blend_eq_of_mem (chartCut_eq_one hρ hzt)
  rw [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  simp only [eF, eG]
  rw [e0, em]
  simp only [ej, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The global flat coefficients of the chart normalisation

`exists_chart_normalised_flat_bdry` (ChartNormal) replaces the flattened coefficients
`flatCoeff β Ψ DΨ i` and `γ ∘ Ψ` by global boundary coefficients on `ℝ × ℝ^{n+1}`,

* `F_i = globCoeff (flatCoeff β Ψ DΨ i) y₀ (r/4)`, `γ̂ = globCoeff (γ ∘ Ψ) y₀ (r/4)`,

inside its proof. This section exports them for the reverse direction (the back-transport of the
boundary regulariser):

* `chartGlob_bounds`: under the chart hypotheses of `exists_chart_normalised_flat_bdry` (no
  obliqueness needed), `F_i`, `γ̂ ∈ M_θ(K_G, L_G, H_G)` with constants of the chart and the
  coefficient bounds only;
* `chartGlob_eq`: `F_i = flatCoeff β Ψ DΨ i` and `γ̂ = γ ∘ Ψ` on `ℝ × (B̄_{r/4}(y₀) ∩ {y_0 ≥ 0})`.

The boundary values `F̂`, `γ̂̂` are those of `flatCoeff`, `γ ∘ Ψ` where the boundary projection
lies in `B̄_{r/4}(y₀)` (`bdryVal_globCoeff`).

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **Bounds of the global flat coefficients of a chart.** The chart hypotheses of
`exists_chart_normalised_flat_bdry` (without obliqueness) give `F_i`, `γ̂ ∈ M_θ(K_G, L_G, H_G)`
for `F_i = globCoeff (flatCoeff β Ψ DΨ i) y₀ (r/4)`, `γ̂ = globCoeff (γ ∘ Ψ) y₀ (r/4)`. -/
theorem chartGlob_bounds {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {LΨ KΦ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ) {y₀ : Fin (n + 1) → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) (hy₀ : |y₀ ⟨0, n.succ_pos⟩| < r / 4)
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {θ K Lc H : ℝ} (hK : 0 ≤ K) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (hγK : ∀ t, ∀ x ∈ closure Ω, |γ (t, WithLp.ofLp x)| ≤ K)
    (hγL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hγH : ∀ t s, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) :
    ∃ KG LG HG : ℝ, 0 ≤ KG ∧ 0 ≤ LG ∧ 0 ≤ HG ∧
      (∀ i, IsBoundaryCoeff θ KG LG HG (globCoeff (flatCoeff β Ψ DΨ i) y₀ (r / 4))) ∧
      IsBoundaryCoeff θ KG LG HG (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ (r / 4)) := by
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  set ρ : ℝ := r / 4 with hρ_def
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hy₀
  set KF : ℝ := (n + 1) * (K * LΨ)
  set LF : ℝ := (n + 1) * (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ))
  set LG : ℝ := Lc * eucC (n + 1) * MΨ
  set HF : ℝ := (n + 1) * (H * LΨ)
  have hKF : 0 ≤ KF := by positivity
  have hLF : 0 ≤ LF := by positivity
  have hLG : 0 ≤ LG := by positivity
  have hHF : 0 ≤ HF := by positivity
  have hFB := fun i => flatCoeff_bounds hΩo hΨ hM hanti hΦ hDΦ hflat hΦΨ hβK hL0 hβL hβH i
  have hGB := flatVal_bounds hΩo hΨ hM hflat hγK hL0 hγL hγH
  have hball : ball y₀ (2 * ρ) ⊆ ball y₀ r := ball_subset_ball (by linarith)
  have hy₀2 : |y₀ ⟨0, n.succ_pos⟩| < 2 * ρ := by linarith
  have hFc : ∀ i, IsBoundaryCoeff θ KF (LF + KF * ρ⁻¹) HF
      (globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ) := fun i =>
    isBoundaryCoeff_globCoeff_of_abs hρ hy₀2 hKF hLF hHF
      (fun t y hy hy0 => (hFB i).1 t y (hball hy) hy0)
      (fun t y hy hy0 y' hy' hy0' => (hFB i).2.1 t y (hball hy) hy0 y' (hball hy') hy0')
      (fun t t' y hy hy0 => (hFB i).2.2 t t' y (hball hy) hy0)
  have hGc : IsBoundaryCoeff θ K (LG + K * ρ⁻¹) H
      (globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ) :=
    isBoundaryCoeff_globCoeff_of_abs hρ hy₀2 hK hLG hH
      (fun t y hy hy0 => hGB.1 t y (hball hy) hy0)
      (fun t y hy hy0 y' hy' hy0' => hGB.2.1 t y (hball hy) hy0 y' (hball hy') hy0')
      (fun t t' y hy hy0 => hGB.2.2 t t' y (hball hy) hy0)
  have hρi : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ).le
  refine ⟨KF + K, (LF + KF * ρ⁻¹) + (LG + K * ρ⁻¹), HF + H, by positivity, by positivity,
    by positivity, fun i => isBoundaryCoeff_of_le (hFc i) (by linarith) (by
      have : 0 ≤ LG + K * ρ⁻¹ := by positivity
      linarith) (by linarith), isBoundaryCoeff_of_le hGc (by linarith) (by
      have : 0 ≤ LF + KF * ρ⁻¹ := by positivity
      linarith) (by linarith)⟩

/-- The global flat coefficients agree with `flatCoeff β Ψ DΨ` and `γ ∘ Ψ` on
`ℝ × (B̄_ρ(y₀) ∩ {y_0 ≥ 0})`. -/
theorem chartGlob_eq (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ) (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℝ × (Fin (n + 1) → ℝ)}
    (hz : z.2 ∈ closedBall y₀ ρ) (hz0 : 0 ≤ z.2 0) :
    (∀ i, globCoeff (flatCoeff β Ψ DΨ i) y₀ ρ z = flatCoeff β Ψ DΨ i z) ∧
      globCoeff (fun z => γ (spaceMap Ψ z)) y₀ ρ z = γ (spaceMap Ψ z) := by
  obtain ⟨t, y⟩ := z
  exact ⟨fun i => globCoeff_eq hρ hz hz0, globCoeff_eq hρ hz hz0⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## A boundary point in the chart neighbourhood gives a flat point

Boundary piece of the bounded-domain assembly, chart geometry. The per-chart normalisation
(`exists_chart_normalised_flat_bdry`, `exists_chart_straight_bdry`) needs the chart centre to
satisfy `|y₀_0| < r/4`. The variant `exists_estimate_of_boundary_piecesMρT'` of the wiring asks
for the boundary piece bound only for chart neighbourhoods `W` containing a point `x ∈ ∂Ω`.
For a flat chart pair (`Ψ` flat → curved, open by `isOpenMap_of_antilipschitz`; `Ψ(y) ∈ Ω` iff
`y_0 > 0` on `B_r(y₀)`; `Ψ(y) ∈ W ⇒ y ∈ B_{r/4}(y₀)`; `Ψ ∘ Φ = id` on `W`) the preimage
`y = Φ(x)` of such a point lies on the flat boundary `{y_0 = 0}` (`flat_point_of_frontier`), so
`|y₀_0| ≤ |y_0 − y₀_0| < r/4` (`abs_center_lt_of_frontier`).

### References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.2 (boundary straightening).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Set Metric
open scoped NNReal

variable {d : ℕ}

/-- **The preimage of a boundary point is a flat point.** -/
theorem flat_point_of_frontier (hd : 0 < d) {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {y₀ : Fin d → ℝ} {r : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hDΨ : LipschitzWith KΨ DΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΩ : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hW : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {x : EuclideanSpace ℝ (Fin d)}
    (hxW : x ∈ W) (hx : x ∈ frontier Ω) :
    ∃ y ∈ ball y₀ (r / 4), y ⟨0, hd⟩ = 0 ∧ WithLp.toLp 2 (Ψ y) = x := by
  set y := Φ (WithLp.ofLp x)
  have hxy : WithLp.toLp 2 (Ψ y) = x := by rw [hΨΦ x hxW]
  have hy4 : y ∈ ball y₀ (r / 4) := hW y (by rw [hxy]; exact hxW)
  have hr : 0 < r := by
    have := (dist_nonneg).trans_lt (mem_ball.1 hy4); linarith
  have hy : y ∈ ball y₀ r := ball_subset_ball (by linarith) hy4
  have hopen : IsOpenMap fun y => WithLp.toLp 2 (Ψ y) := by
    have h1 : IsOpenMap Ψ := isOpenMap_of_antilipschitz hΨ hDΨ.continuous hanti
    have h2 : IsOpenMap (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
      intro U hU
      have e : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) '' U =
          WithLp.ofLp ⁻¹' U := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hz; exact ⟨WithLp.ofLp z, hz, rfl⟩
      rw [e]
      exact hU.preimage (by fun_prop)
    exact h2.comp h1
  have hc : Continuous fun y : Fin d → ℝ => y ⟨0, hd⟩ := continuous_apply _
  refine ⟨y, hy4, ?_, hxy⟩
  rcases lt_trichotomy (y ⟨0, hd⟩) 0 with hneg | h0 | hpos
  · exfalso
    set U := ball y₀ r ∩ {w : Fin d → ℝ | w ⟨0, hd⟩ < 0}
    have hU : IsOpen U := isOpen_ball.inter (isOpen_lt hc continuous_const)
    have hV := hopen U hU
    obtain ⟨z, hzV, hzΩ⟩ := (_root_.mem_closure_iff.1 hx.1) _ hV ⟨y, ⟨hy, hneg⟩, hxy⟩
    obtain ⟨w, ⟨hw, hw0⟩, rfl⟩ := hzV
    have := (hΩ w hw).1 hzΩ
    exact absurd hw0 (not_lt.2 this.le)
  · exact h0
  · exfalso
    set U := ball y₀ r ∩ {w : Fin d → ℝ | 0 < w ⟨0, hd⟩}
    have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const hc)
    have hsub : (fun y => WithLp.toLp 2 (Ψ y)) '' U ⊆ Ω := by
      rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
      exact (hΩ w hw).2 hw0
    exact hx.2 (interior_maximal hsub (hopen U hU) ⟨y, ⟨hy, hpos⟩, hxy⟩)

/-- **The chart centre from a boundary point**: `|y₀_0| < r/4` (the hypothesis `hy₀` of
`exists_chart_normalised_flat_bdry` and `exists_chart_straight_bdry`). -/
theorem abs_center_lt_of_frontier (hd : 0 < d) {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {y₀ : Fin d → ℝ} {r : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hDΨ : LipschitzWith KΨ DΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΩ : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hW : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    (hx : ∃ x ∈ W, x ∈ frontier Ω) : |y₀ ⟨0, hd⟩| < r / 4 := by
  obtain ⟨x, hxW, hxF⟩ := hx
  obtain ⟨y, hy, hy0, -⟩ := flat_point_of_frontier hd hΨ hDΨ hanti hΩ hW hΨΦ hxW hxF
  have := dist_le_pi_dist y y₀ ⟨0, hd⟩
  rw [hy0, Real.dist_eq, zero_sub, abs_neg] at this
  exact this.trans_lt (mem_ball.1 hy)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
