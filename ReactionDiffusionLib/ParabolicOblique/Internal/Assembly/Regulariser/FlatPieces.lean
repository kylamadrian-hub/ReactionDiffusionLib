/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.Gauge
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Lift.Multipliers
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.TheoremAssembly
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.InteriorPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.HasLift
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExt
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.TraceModelFrozen
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCBoundary

/-!
# Boundary pieces of the regulariser in flat coordinates

The half-space Neumann model, boundary pieces in flat coordinates, the inverse gauge, the
regulariser on `(T, ∞) × Ω` from the lattice pieces, and the chart reduction.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The half-space Neumann model with the four-term norm
* Boundary pieces of the regulariser in flat coordinates
* From the flat Neumann condition back to the Robin condition (inverse gauge)
* The regulariser on `(T, ∞) × Ω` from the lattice pieces
* The boundary lattice pieces from flat pieces and a chart transport
* The localised chart transport near the boundary

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## The half-space Neumann model with the four-term norm

For a constant matrix `A` in Krylov's class (`IsCh4Coeff κ`), `λ ≥ 1`, `T ∈ [−∞, ∞)` and
`H ∈ L_p(Q_T)`, `Q_T = {t > T, x_k > 0}`, there is `w ∈ W^{1,2}_p(Q_T)` with
`w_t + A^{ij}D_{ij}w − λw = H` a.e. on `Q_T`, `D_k w ∈ W̊^{0,1}_p(Q_T)` (the Neumann condition
`D_k w = 0` on `{x_k = 0}`), and
`‖w_t‖ + ‖D²w‖ + √λ‖Dw‖ + λ‖w‖ ≤ N‖H‖`, `N = N(d, κ, p)` (`exists_neumann_model`).

This is the trace-form model theorem `HalfSpaceTrace.trace_model_frozenOrder` (i) and (ii) with
boundary datum `g = 0` and the half-space lift `HalfSpaceLift.exists_hasHalfSpaceLift`. It is
the local solver of the boundary pieces of the regulariser in flattened and straightened
coordinates.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Theorem 4.3.8 and §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

/-- The `G`-norm of the zero datum vanishes. -/
theorem gNormH_zero {d : ℕ} (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (lam : ℝ) :
    gNormH p Q lam 0 0 0 = 0 := by
  have h : gradNorm (0 : Fin d → ℝ × (Fin d → ℝ) → ℂ) = 0 := gradNorm_zero_fun
  simp [gNormH, h]

/-- **The half-space Neumann model with the four-term norm.** See the section docstring. -/
theorem exists_neumann_model {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (n : ℕ) (k : Fin (n + 1)) :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 1 ≤ lam → ∀ (T : WithBot ℝ) (H : ℝ × (Fin (n + 1) → ℝ) → ℂ),
        MemLp H p (volume.restrict (neumannCyl k T)) →
        ∃ w wt wx wxx, IsW12pSobolev p (neumannCyl k T) w wt wx wxx ∧
          (∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
            wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z) ∧
          IsW01pZero p (neumannCyl k T) (wx k) ∧
          wNormH p (neumannCyl k T) lam w wt wx wxx ≤
            (N : ℝ≥0∞) * eLpNorm H p (volume.restrict (neumannCyl k T)) := by
  obtain ⟨NL, hlift⟩ := HalfSpaceLift.exists_hasHalfSpaceLift hp.le hp'.ne k
  obtain ⟨N, hN⟩ := HalfSpaceTrace.trace_model_frozenOrder hκ hp hp' k hlift
  refine ⟨N, fun A hA lam hlam T H hH => ?_⟩
  set Q := neumannCyl k T
  have hG := isLiftClassG_zero p Q
  obtain ⟨hex, hest⟩ := hN A hA lam hlam T
  obtain ⟨w, wt, wx, wxx, hw, heq, hB⟩ := hex H hH 0 0 0 hG
  have hB' : IsW01pZero p Q (wx k) := by
    convert hB using 1
    funext z; simp
  refine ⟨w, wt, wx, wxx, hw, heq, hB', ?_⟩
  have hX := hest w wt wx wxx hw 0 0 0 hG hB
  rw [gNormH_zero, add_zero, eLpNorm_congr_ae heq] at hX
  exact hX

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Boundary pieces of the regulariser in flat coordinates

On `Q_T = {t > T, x_k > 0}` (every `T ∈ [−∞, ∞)`) let `w` solve the Neumann model
`w_t + A^{ij}D_{ij}w − λw = H`, `D_k w ∈ W̊^{0,1}_p(Q_T)` (`exists_neumann_model`), and let
`ζ` be a `C²` cut-off with bounded derivatives and with `D_k ζ = 0` on `{x_k = 0}`. Then
`U = ζw` again satisfies the Neumann condition:
`D_k U = ζ D_k w + (D_k ζ) w ∈ W̊^{0,1}_p(Q_T)` (`isW01pZero_neumann_cut`); the first term
by the bounded Lipschitz multiplier `IsW01pZero.lipschitz_mul`, the second by Lemma W
(`D_k ζ` is Lipschitz in `x` and vanishes on `{x_k = 0}`; `isW01pZero_mul_vanishing`).

With `H = φh` (a weight `φ` with `ζφ = φ`) the error `LU − φh` of the variable operator
`L = ∂_t + a^{ij}D_{ij} + b^iD_i + c − λ` is bounded as for the interior pieces
(`eLpNorm_obliqueOpL_cut_sub_le`): `‖LU − φh‖ ≤ N(d²ε + C₁λ^{-1/2} + C₀λ^{-1})‖χh‖`, where
`ε` bounds `|ζ(a − A)|` (`flat_neumann_piece`).

In straightened coordinates the cut-off is taken of the form `ζ̃(t, y) = ζ₁(t, ψ(y_0), y′)`
with `ψ = 0` near `0`, so that `D_0ζ̃ = 0` near `{y_0 = 0}`; the hypothesis used here is only
`D_k ζ = 0` on `{x_k = 0}`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer) and §8.5 (the regularizer near the
  boundary; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A function with `|D_i φ| ≤ Λ` is `dΛ`-Lipschitz in `x` (sup norm), uniformly in `t`. -/
theorem abs_sub_le_of_dX {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Differentiable ℝ φ) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i z, |dX φ i z| ≤ Λ) (t : ℝ) (x y : Fin d → ℝ) :
    |φ (t, x) - φ (t, y)| ≤ (d * Λ) * ‖x - y‖ := by
  set I := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)
  have hg : ∀ x : Fin d → ℝ, HasFDerivAt (fun x => φ (t, x)) ((fderiv ℝ φ (t, x)).comp I) x :=
    fun x => (hφ (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hb : ∀ x : Fin d → ℝ, ‖(fderiv ℝ φ (t, x)).comp I‖ ≤ d * Λ := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : ((fderiv ℝ φ (t, x)).comp I) v = ∑ i, v i * dX φ i (t, x) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : Pi.single i (v i) = v i • (Pi.single i 1 : Fin d → ℝ) := by
        ext j; by_cases h : j = i
        · subst h; simp
        · simp [h]
      rw [e, map_smul, smul_eq_mul]
      rfl
    rw [hv, Real.norm_eq_abs]
    calc |∑ i, v i * dX φ i (t, x)| ≤ ∑ i, |v i * dX φ i (t, x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ‖v‖ * Λ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) (hΛ i _)
            (abs_nonneg _) (norm_nonneg _)
      _ = d * Λ * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hg x).hasFDerivWithinAt) (fun x _ => hb x) (mem_univ y) (mem_univ x)

/-- **Lemma W on `Q_T`, every `T ∈ [−∞, ∞)`, for `W^{1,2}_p` functions.** -/
theorem isW01pZero_mul_vanishing (k : Fin d) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsW12pSobolev p (neumannCyl k T) w wt wx wxx)
    {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) {K L : ℝ} (hK : ∀ z, |m z| ≤ K)
    (hL0 : 0 ≤ L) (hL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ L * ‖x - y‖)
    (hzero : ∀ t (x : Fin d → ℝ), x k = 0 → m (t, x) = 0) :
    IsW01pZero p (neumannCyl k T) fun z => (m z : ℂ) * w z := by
  induction T using WithBot.recBotCoe with
  | bot =>
    rw [HalfSpaceOblique.neumannCyl_bot] at hw ⊢
    have hw' : IsW12pSobolev p (BoundaryStraightening.halfCyl k) w wt wx wxx := hw
    obtain ⟨φ, hφ, h1, h2⟩ := BoundaryStraightening.IsW12pSobolev.exists_smooth_seq hp1 hp hw'
    exact BoundaryStraightening.isW01pZero_lipschitz_mul k hp1 hp hw'.1 hw'.2.2.1 (fun n => (hφ
        n).1)
      (fun n => (hφ n).2) h1 h2 hm hK hL0 hL hzero
  | coe T =>
    obtain ⟨φ, hφ, h1, h2⟩ := IsW12pSobolev.exists_smooth_seq_neumannCyl hp1 hp T hw
    exact isW01pZero_lipschitz_mul_neumannCyl k T hp1 hp hw.1 hw.2.2.1 (fun n => (hφ n).1)
      (fun n => (hφ n).2) h1 h2 hm hK hL0 hL hzero

/-- **The Neumann condition survives a cut-off with `D_k ζ = 0` on `{x_k = 0}`.** -/
theorem isW01pZero_neumann_cut (k : Fin d) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsW12pSobolev p (neumannCyl k T) w wt wx wxx)
    (hB : IsW01pZero p (neumannCyl k T) (wx k)) {ζ : ℝ × (Fin d → ℝ) → ℝ} (hζ : IsC2Bdd ζ)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hζ1 : ∀ z, |ζ z| ≤ 1) (hζx : ∀ i z, |dX ζ i z| ≤ Λ)
    (hζxx : ∀ i j z, |dXX ζ i j z| ≤ Λ) (hζ0 : ∀ t (x : Fin d → ℝ), x k = 0 → dX ζ k (t, x) = 0) :
    IsW01pZero p (neumannCyl k T) fun z => wx k z * ζ z + w z * dX ζ k z := by
  have hdL : 0 ≤ (d : ℝ) * Λ := by positivity
  have h1 := hB.lipschitz_mul hp1 hp hζ.1.continuous hζ1 hdL
    (fun t x y => abs_sub_le_of_dX (hζ.1.differentiable (by simp)) hΛ0 hζx t x y)
  have hdx := hζ.differentiable_dX k
  have h2 := isW01pZero_mul_vanishing k T hp1 hp hw hdx.continuous (hζx k) hdL
    (fun t x y => abs_sub_le_of_dX (hdx.differentiable (by simp)) hΛ0
      (fun j z => hζxx k j z) t x y) hζ0
  convert h1.add' h2 using 1
  funext z
  simp only [Pi.add_apply]
  ring

/-- **The four-term norm of a cut-off piece** (`λ ≥ 1`):
`‖ζw‖_{W,λ} ≤ ((d + 1)² + 1) max(Λ, 1) (d + 1)² ‖w‖_{W,λ}` for `|ζ| ≤ 1` and
`|ζ_t|, |D_iζ|, |D_{ij}ζ| ≤ Λ`. -/
theorem wNormH_cut_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    (hlam : 1 ≤ lam) {w wt : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hw : IsW12pSobolev p Ω w wt wx wxx)
    {ζ : ℝ × (Fin d → ℝ) → ℝ} (hζ : IsC2Bdd ζ) {Λ : ℝ} (hζ1 : ∀ z, |ζ z| ≤ 1)
    (hζt : ∀ z, |dT ζ z| ≤ Λ) (hζx : ∀ i z, |dX ζ i z| ≤ Λ) (hζxx : ∀ i j z, |dXX ζ i j z| ≤ Λ)
    (hU : IsW12pSobolev p Ω (fun z => w z * ζ z) (fun z => wt z * ζ z + w z * dT ζ z)
      (fun i z => wx i z * ζ z + w z * dX ζ i z)
      (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
        w z * dXX ζ i j z))) :
    wNormH p Ω lam (fun z => w z * ζ z) (fun z => wt z * ζ z + w z * dT ζ z)
        (fun i z => wx i z * ζ z + w z * dX ζ i z)
        (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
          w z * dXX ζ i j z)) ≤
      ENNReal.ofReal (((d + 1) ^ 2 + 1) * max Λ 1) *
        (((d : ℝ≥0∞) + 1) ^ 2 * wNormH p Ω lam w wt wx wxx) := by
  set B := max Λ 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  have h1 := wNormH_le_wNormLam hp1 (lam := lam) (fun z => w z * ζ z)
    (fun z => wt z * ζ z + w z * dT ζ z) (fun i => (hU.2.2.1 i).aestronglyMeasurable)
    (fun i j => (hU.2.2.2.1 i j).aestronglyMeasurable)
  have h2 := wNormLam_mul_le_const hp1 (Ω := Ω) hlam hB (u := w) (ut := wt) (ux := wx)
    (uxx := wxx) hζ.1.continuous.measurable hζ.continuous_dT.measurable
    (fun i => (hζ.differentiable_dX i).continuous.measurable)
    (fun i j => (hζ.continuous_dXX i j).measurable)
    (fun z => (hζ1 z).trans (le_max_right _ _)) (fun z => (hζt z).trans (le_max_left _ _))
    (fun i z => (hζx i z).trans (le_max_left _ _))
    (fun i j z => (hζxx i j z).trans (le_max_left _ _))
  have h3 := wNormLam_le_wNormH (p := p) (lam := lam) w wt
    (fun i => (hw.2.2.1 i).aestronglyMeasurable) (fun i j => (hw.2.2.2.1 i j).aestronglyMeasurable)
  have e : (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
      w z * dXX ζ i j z)) = fun i j z => wxx i j z * (ζ z : ℂ) + wx i z * (dX ζ j z : ℂ) +
        wx j z * (dX ζ i z : ℂ) + w z * (dXX ζ i j z : ℂ) := by
    funext i j z; ring
  rw [e] at h1 ⊢
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 zero_le))

/-- **A boundary piece of the regulariser in flat coordinates.** See the section docstring.
The Neumann model is the hypothesis `hmodel` (supplied by `exists_neumann_model`). -/
theorem flat_neumann_piece {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) (k : Fin d)
    {T : WithBot ℝ} (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ)
    {lam : ℝ} (hlam : 1 ≤ lam) (A : Matrix (Fin d) (Fin d) ℝ) {N : ℝ≥0}
    (hmodel : ∀ H : ℝ × (Fin d → ℝ) → ℂ, MemLp H p (volume.restrict (neumannCyl k T)) →
      ∃ w wt wx wxx, IsW12pSobolev p (neumannCyl k T) w wt wx wxx ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
          wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z) ∧
        IsW01pZero p (neumannCyl k T) (wx k) ∧
        wNormH p (neumannCyl k T) lam w wt wx wxx ≤
          (N : ℝ≥0∞) * eLpNorm H p (volume.restrict (neumannCyl k T)))
    {ζ : ℝ × (Fin d → ℝ) → ℝ} (hζ : IsC2Bdd ζ) {R : ℝ} (l0 : Ch04d.IsLoc R ζ)
    (l1 : Ch04d.IsLoc R (dT ζ)) (l2 : ∀ i, Ch04d.IsLoc R (dX ζ i))
    (l3 : ∀ i j, Ch04d.IsLoc R (dXX ζ i j))
    (hζ0 : ∀ t (x : Fin d → ℝ), x k = 0 → dX ζ k (t, x) = 0) {ε Ka K Λ : ℝ} (hε : 0 ≤ ε)
    (hKa : 0 ≤ Ka) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hζ1 : ∀ z, |ζ z| ≤ 1)
    (hζt : ∀ z, |dT ζ z| ≤ Λ) (hζx : ∀ i z, |dX ζ i z| ≤ Λ) (hζxx : ∀ i j z, |dXX ζ i j z| ≤ Λ)
    (hosc : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)), ∀ i j, |ζ z * (a z i j - A i j)| ≤ ε)
    (ham : ∀ i j, AEStronglyMeasurable (fun z => a z i j) (volume.restrict (neumannCyl k T)))
    (hbm : ∀ i, AEStronglyMeasurable (b i) (volume.restrict (neumannCyl k T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (neumannCyl k T)))
    (ha : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)), ∀ i j, |a z i j| ≤ Ka)
    (hb : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)), ∀ i, |b i z| ≤ K)
    (hc : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)), |c z| ≤ K)
    {φ χ : ℝ × (Fin d → ℝ) → ℝ} (hφm : AEStronglyMeasurable φ (volume.restrict (neumannCyl k T)))
    (hζφ : ∀ z, ζ z * φ z = φ z) (hφ1 : ∀ z, |φ z| ≤ 1) (hφχ : ∀ z, |φ z| ≤ |χ z|)
    {S : Set (ℝ × (Fin d → ℝ))}
    (hS : ∀ z ∉ S, ζ z = 0 ∧ dT ζ z = 0 ∧ (∀ i, dX ζ i z = 0) ∧ ∀ i j, dXX ζ i j z = 0)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : MemLp h p (volume.restrict (neumannCyl k T))) :
    ∃ u ut ux uxx,
      IsW12pSobolev p (neumannCyl k T) u ut ux uxx ∧ IsW01pZero p (neumannCyl k T) (ux k) ∧
      MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z) p
        (volume.restrict (neumannCyl k T)) ∧
      (∀ᵐ z ∂(volume.restrict (neumannCyl k T)), z ∉ S →
        obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z = 0) ∧
      eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z) p
          (volume.restrict (neumannCyl k T)) ≤
        (N : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) ^ 2 * ε +
          ((d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ) * (Real.sqrt lam)⁻¹ +
          (K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ) * lam⁻¹) *
          eLpNorm (fun z => χ z • h z) p (volume.restrict (neumannCyl k T)) ∧
      wNormH p (neumannCyl k T) lam u ut ux uxx ≤
        ENNReal.ofReal (((d + 1) ^ 2 + 1) * max Λ 1) * (((d : ℝ≥0∞) + 1) ^ 2 *
          ((N : ℝ≥0∞) * eLpNorm (fun z => χ z • h z) p (volume.restrict (neumannCyl k T)))) := by
  set μQ := volume.restrict (neumannCyl k T)
  set F : ℝ × (Fin d → ℝ) → ℂ := fun z => (φ z : ℂ) * h z with hF
  have hFm : AEStronglyMeasurable F μQ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hφm).mul hh.aestronglyMeasurable
  have hFn : ∀ z, ‖F z‖ ≤ ‖h z‖ := fun z => by
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 z)
  have hFLp : MemLp F p μQ := hh.of_le hFm (Eventually.of_forall hFn)
  obtain ⟨w, wt, wx, wxx, hw, heq, hBw, hwN⟩ := hmodel F hFLp
  have hHF : ∀ z, (ζ z : ℂ) * F z = F z := fun z => by
    simp only [hF, ← mul_assoc, ← Complex.ofReal_mul, hζφ z]
  have hU := Ch04d.isW12pSobolev_mul_loc hp.le le_rfl hp'.ne hw hζ l0 l1 l2 l3
  have hEm : AEStronglyMeasurable (fun z => obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * dT ζ z) (fun i z => wx i z * ζ z + w z * dX ζ i z)
      (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
        w z * dXX ζ i j z)) z - F z) μQ :=
    (aestronglyMeasurable_obliqueOpL ham hbm hcm lam hU.1.aestronglyMeasurable
      hU.2.1.aestronglyMeasurable (fun i => (hU.2.2.1 i).aestronglyMeasurable)
      fun i j => (hU.2.2.2.1 i j).aestronglyMeasurable).sub hFm
  have hE := eLpNorm_obliqueOpL_cut_sub_le (Ω := neumannCyl k T) hp.le a b c
    (zero_lt_one.trans_le hlam) A hw.1.aestronglyMeasurable hε hKa hK hΛ hEm heq
    hHF hosc ha hb hc hζ1 hζt hζx hζxx
  have hFχ : eLpNorm F p μQ ≤ eLpNorm (fun z => χ z • h z) p μQ := by
    refine eLpNorm_mono_ae hFm (Eventually.of_forall fun z => ?_)
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφχ z) (norm_nonneg _)
  set δ₀ := ENNReal.ofReal ((d : ℝ) ^ 2 * ε +
    ((d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ) * (Real.sqrt lam)⁻¹ +
    (K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ) * lam⁻¹)
  have hE' : eLpNorm (fun z => obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * dT ζ z) (fun i z => wx i z * ζ z + w z * dX ζ i z)
      (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
        w z * dXX ζ i j z)) z - F z) p μQ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm F p μQ) :=
    hE.trans (mul_le_mul_of_nonneg_left hwN zero_le)
  have hlt := lt_of_le_of_lt hE' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hFLp.eLpNorm_lt_top))
  refine ⟨_, _, _, _, hU, isW01pZero_neumann_cut k T hp.le hp'.ne hw hBw hζ hΛ hζ1 hζx hζxx hζ0,
    hlt, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun z hz => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hS z hz
    exact obliqueOpL_cut_sub_eq_zero a b c lam w wt F wx wxx ζ (dT ζ) (dX ζ) (dXX ζ) z
      (hHF z) h0 h1 h2 h3
  · calc _ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm F p μQ) := hE'
      _ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm (fun z => χ z • h z) p μQ) := by gcongr
      _ = _ := by ring
  · refine (wNormH_cut_le hp.le hlam hw hζ hζ1 hζt hζx hζxx hU).trans ?_
    gcongr
    exact hwN.trans (mul_le_mul_of_nonneg_left hFχ zero_le)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## From the flat Neumann condition back to the Robin condition (inverse gauge)

The flat pieces `U` of the boundary regulariser satisfy the Neumann condition
`D_kU ∈ W̊^{0,1}_p` on `{t > T, y_k > 0}`. In straightened coordinates the boundary condition
of the original problem is of Robin type, `D_kv + m v ∈ W̊^{0,1}_p`. The back-transport puts
`v = gU` with a multiplier `g` (the inverse of the gauge `e^{φ}`, `D_kφ = m` on the boundary)
such that `D_kg + m g = 0` on `{y_k = 0}`. Then, with the Leibniz derivative
`D_k(gU) = g D_kU + (D_kg) U`,

  `D_k(gU) + m gU = g · D_kU + (D_kg + m g) · U`,

where the first term is in `W̊^{0,1}_p` by the multiplier lemma (`IsW01pZero.lipschitz_mul`)
and the second by Lemma W (`isW01pZero_mul_vanishing`: the factor vanishes on `{y_k = 0}`).
This is `isW01pZero_robin_of_neumann`. The derivative `D_kg` enters as an arbitrary function
`gk` (the caller identifies it with `dX g k`); only continuity, boundedness and the Lipschitz
bound in `y` of `g` and of `gk + m g` are used.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Neumann for `U` gives Robin for `gU`.** If `D_kU ∈ W̊^{0,1}_p` on `{t > T, y_k > 0}`, `g`
and `n = gk + m g` are continuous, bounded and Lipschitz in `y` uniformly in `t`, and
`n = 0` on `{y_k = 0}`, then `g D_kU + gk U + m (gU) ∈ W̊^{0,1}_p`. -/
theorem isW01pZero_robin_of_neumann (k : Fin d) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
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
    (hzero : ∀ t (x : Fin d → ℝ), x k = 0 → gk (t, x) + m (t, x) * g (t, x) = 0) :
    IsW01pZero p (neumannCyl k T) fun z =>
      (g z : ℂ) * Ux k z + (gk z : ℂ) * U z + (m z : ℂ) * ((g z : ℂ) * U z) := by
  have h1 := hB.lipschitz_mul hp1 hp hg hgK hL₁ hgL
  have h2 := isW01pZero_mul_vanishing k T hp1 hp hU hn hnK hL₂ hnL hzero
  have h3 := BoundaryStraightening.IsW01pZero.add h1 h2
  convert h3 using 1
  funext z
  simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul]
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The regulariser on `(T, ∞) × Ω` from the lattice pieces

For the coefficients of `parabolic_obliqueRobin_W12p` on an open `Ω ⊆ ℝ^d` (`d ≥ 1`) we assemble
the approximate solver `ObliqueRegulariser` (the hypothesis `hreg` of
`exists_solution_of_regulariser`) on every `Q_T = (T, ∞) × Ω`, for all `λ ≥ λ_E` with `λ_E`
independent of `T` (`exists_obliqueRegulariser_of_boundary`).

The partition is the indicator partition of the lattice boxes `latBox r q`
(`φ_q = χ_q = latInd r q`, `S_q = latEnl r q`, at most `4^{d+1}` overlaps, `Σ_q |χ_q|^p ≤ 1`),
and `approxSolver_of_pieces'` needs one local piece per index with error at most
`δ₀ ‖φ_q h‖_p`, `δ₀ = (4 · 4^{d+1})⁻¹`. The indices are of three kinds.

* `latEnl r q` does not meet `Q_T`: then `φ_q = 0` on `Q_T` and the piece is `0`.
* *Interior*: the spatial box `latSpBox r q` lies in `Ω`. Freeze `a` at a point of
  `Q_T ∩ latEnl r q`; `interior_lattice_piece` gives the piece, with error
  `N(d²ε + C₁(r) λ^{−1/2} + C₀(r) λ^{−1})`, where `ε` is the oscillation of `a` over a set of
  diameter `3r` (uniform continuity of `a`).
* *Boundary*: the remaining indices. Their pieces are the explicit input
  `HasBoundaryLatticePieces`: for every `ε > 0` and every fine enough lattice, pieces with error
  `N_b(ε + C_b(r) λ^{−1/2})`, `N_b` independent of `ε`, `r`, `λ ≥ 1`, `T` and the index.

The parameters are fixed in the order of Krylov §8.4: first `ε` (so that the `ε`-terms are at
most `δ₀/2`), then `r` (oscillation and boundary threshold), then `λ_E` (so that the
`λ^{−1/2}`-terms are at most `δ₀/2`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer) and §8.5 (existence from the a-priori
  estimate and an approximate solver; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The boundary pieces of the lattice regulariser** (an explicit input). There is `N_b` such
that for every `ε > 0` there is `r₀ > 0` such that for every lattice scale `r ∈ (0, r₀]` there is
`C_b` with: for every `T`, every `λ ≥ 1`, every boundary index `q` (the spatial box
`latSpBox r q` is not contained in `Ω`) and every `h ∈ L_p(Q_T)`, a piece
`U ∈ W^{1,2}_p(Q_T)` with `BU ∈ W̊^{0,1}_p(Q_T)`, error `LU − φ_q h` vanishing outside
`latEnl r q` and `‖LU − φ_q h‖_p ≤ N_b (ε + C_b λ^{−1/2}) ‖φ_q h‖_p`. -/
def HasBoundaryLatticePieces (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ) :
    Prop :=
  ∃ Nb : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ Cb : ℝ,
    ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → ∀ q : ℤ × (Fin d → ℤ),
      (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
      ∀ h : ℝ × (Fin d → ℝ) → ℂ, MemLp h p (volume.restrict (parabolicCyl Ω T)) →
        ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
          IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) ∧
          MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
            (volume.restrict (parabolicCyl Ω T)) ∧
          (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), z ∉ latEnl r q →
            obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z = 0) ∧
          eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
              (volume.restrict (parabolicCyl Ω T)) ≤
            (Nb : ℝ≥0∞) * ENNReal.ofReal (ε + Cb * (Real.sqrt lam)⁻¹) *
              eLpNorm (fun z => latInd r q z • h z) p (volume.restrict (parabolicCyl Ω T))

/-- Two points of an enlarged lattice box are at distance at most `3r`. -/
theorem norm_sub_le_of_mem_latEnl {r : ℝ} (hr : 0 < r) {q : ℤ × (Fin d → ℤ)}
    {z w : ℝ × (Fin d → ℝ)} (hz : z ∈ latEnl r q) (hw : w ∈ latEnl r q) :
    ‖z - w‖ ≤ 3 * r := by
  have hb : ∀ {u : ℝ × (Fin d → ℝ)}, u ∈ latZBox →
      (-1 ≤ u.1 ∧ u.1 ≤ 2) ∧ ∀ i, -1 ≤ u.2 i ∧ u.2 i ≤ 2 :=
    fun h => ⟨⟨h.1.1, h.2.1⟩, fun i => ⟨h.1.2 i, h.2.2 i⟩⟩
  have key : ∀ u v : ℝ × (Fin d → ℝ), u ∈ latZBox → v ∈ latZBox → ‖u - v‖ ≤ 3 := by
    intro u v hu hv
    obtain ⟨⟨hu1, hu1'⟩, hu2⟩ := hb hu
    obtain ⟨⟨hv1, hv1'⟩, hv2⟩ := hb hv
    refine (norm_prod_le_iff).2 ⟨?_, (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_⟩
    · rw [Prod.fst_sub, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hu2 i).1, (hu2 i).2, (hv2 i).1, (hv2 i).2]
  have hn := key _ _ ((mem_latEnl_iff r q z).1 hz) ((mem_latEnl_iff r q w).1 hw)
  have e : (r⁻¹ • z - latPt q) - (r⁻¹ • w - latPt q) = r⁻¹ • (z - w) := by
    rw [smul_sub]; abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)] at hn
  calc ‖z - w‖ = r * (r⁻¹ * ‖z - w‖) := by field_simp
    _ ≤ r * 3 := mul_le_mul_of_nonneg_left hn hr.le
    _ = 3 * r := mul_comm _ _

/-- `X · δ₀/(2D) ≤ δ₀/2` for `X ≤ D`. -/
theorem mul_div_two_le {X D δ₀ : ℝ} (hXD : X ≤ D) (hD : 0 < D) (hδ : 0 ≤ δ₀) :
    X * (δ₀ / (2 * D)) ≤ δ₀ / 2 := by
  have e : X * (δ₀ / (2 * D)) = X / D * (δ₀ / 2) := by field_simp
  rw [e]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hD).2 hXD)

/-- The smallness condition of `approxSolver_of_pieces'` for `δ = (4M)⁻¹`, `M_χ = 1`. -/
theorem hsmall_of_inv {M : ℕ} (hM : 1 ≤ M) {q : ℝ} (hq : 1 ≤ q) :
    (M : ℝ≥0∞) ^ (q - 1) * (ENNReal.ofReal (4 * (M : ℝ))⁻¹ ^ q * 1) ≤ 4⁻¹ ^ q := by
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hM)
  have hMt : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have e : ENNReal.ofReal (4 * (M : ℝ))⁻¹ = 4⁻¹ * (M : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have hq0 : 0 ≤ q := by linarith
  rw [e, mul_one, ENNReal.mul_rpow_of_nonneg _ _ hq0, ENNReal.inv_rpow (M : ℝ≥0∞)]
  have hMq0 : (M : ℝ≥0∞) ^ q ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hM0, hMt]
  have hMqt : (M : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0 hMt
  have h1 : (M : ℝ≥0∞) ^ (q - 1) ≤ (M : ℝ≥0∞) ^ q :=
    ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)
  calc (M : ℝ≥0∞) ^ (q - 1) * (4⁻¹ ^ q * ((M : ℝ≥0∞) ^ q)⁻¹)
      = 4⁻¹ ^ q * ((M : ℝ≥0∞) ^ (q - 1) * ((M : ℝ≥0∞) ^ q)⁻¹) := by ring
    _ ≤ 4⁻¹ ^ q * ((M : ℝ≥0∞) ^ q * ((M : ℝ≥0∞) ^ q)⁻¹) := by gcongr
    _ = 4⁻¹ ^ q := by rw [ENNReal.mul_inv_cancel hMq0 hMqt, mul_one]

/-- `(N : ℝ≥0∞) · ofReal X ≤ ofReal δ` from the real inequality `N X ≤ δ`. -/
theorem coe_mul_ofReal_le {N : ℝ≥0} {X δ : ℝ} (h : (N : ℝ) * X ≤ δ) :
    (N : ℝ≥0∞) * ENNReal.ofReal X ≤ ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul N.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h

/-- **The regulariser on `(T, ∞) × Ω`** (the input `hreg` of
`parabolic_obliqueRobin_W12p_of_inputs`), from the hypotheses of `parabolic_obliqueRobin_W12p`
on the coefficients (with `θ > 0`) and the boundary pieces `HasBoundaryLatticePieces`. The
threshold `λ_E` does not depend on `T`. -/
theorem exists_obliqueRegulariser_of_boundary (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {κ K θ : ℝ}
    (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 0 < θ)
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
    (hbdry : HasBoundaryLatticePieces p Ω a b c β γ) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam := by
  have hp1 : 1 ≤ p := hp.le
  have hpt : p ≠ ∞ := hp'.ne
  have hκi : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.1.le
  obtain ⟨N, hN⟩ := exists_interior_model d hκ hp hp'
  obtain ⟨Nb, hNb⟩ := hbdry
  set M : ℕ := 4 ^ (d + 1) with hMdef
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  set δ₀ : ℝ := (4 * (M : ℝ))⁻¹ with hδ₀def
  have hδ₀ : 0 < δ₀ := by positivity
  have hNd : 0 ≤ (N : ℝ) * (d : ℝ) ^ 2 := by positivity
  set D₁ : ℝ := (N : ℝ) * (d : ℝ) ^ 2 + Nb + 1 with hD₁def
  have hD₁ : 0 < D₁ := by positivity
  set ε : ℝ := δ₀ / (2 * D₁) with hεdef
  have hε : 0 < ε := by positivity
  have hεint : (N : ℝ) * ((d : ℝ) ^ 2 * ε) ≤ δ₀ / 2 := by
    rw [← mul_assoc]
    exact mul_div_two_le (by linarith [Nb.coe_nonneg]) hD₁ hδ₀.le
  have hεbd : (Nb : ℝ) * ε ≤ δ₀ / 2 := mul_div_two_le (by linarith) hD₁ hδ₀.le
  -- the oscillation scale
  set S := parabolicCyl Ω ⊥ with hSdef
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ∀ i j, ∀ x ∈ S, ∀ y ∈ S,
      dist x y < ρ → |a x i j - a y i j| < ε := by
    refine (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and ?_
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 (ha_uc i j) ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ x hx y hy hxy
    have := H x hx y hy (hxy.trans hρ.2)
    rwa [Real.dist_eq] at this
  obtain ⟨ρ, hρ0, hρ⟩ := hev.exists
  -- the lattice scale
  obtain ⟨r₀, hr₀, hr₀b⟩ := hNb ε hε
  set r : ℝ := min (ρ / 4) r₀ with hrdef
  have hr : 0 < r := lt_min (by positivity) hr₀
  obtain ⟨Cb, hCb⟩ := hr₀b r hr (min_le_right _ _)
  have h3r : 3 * r < ρ := by have := min_le_left (ρ / 4) r₀; linarith
  -- the threshold `λ_E`
  set Λ := latLam d r with hΛdef
  have hΛ : 0 ≤ Λ := latLam_nonneg hr
  set C₁ : ℝ := (d : ℝ) * K + 2 * (d : ℝ) ^ 2 * κ⁻¹ * Λ with hC₁def
  set C₀ : ℝ := K + Λ + (d : ℝ) ^ 2 * κ⁻¹ * Λ + (d : ℝ) * K * Λ with hC₀def
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hNC : 0 ≤ (N : ℝ) * (C₁ + C₀) := by positivity
  have hNbC : 0 ≤ (Nb : ℝ) * |Cb| := by positivity
  set D₂ : ℝ := (N : ℝ) * (C₁ + C₀) + Nb * |Cb| + 1 with hD₂def
  have hD₂ : 0 < D₂ := by positivity
  set η : ℝ := δ₀ / (2 * D₂) with hηdef
  have hη : 0 < η := by positivity
  refine ⟨max 1 (η⁻¹ ^ 2), fun T lam hlam => ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam0 : 0 < lam := by linarith
  have hsq0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam0
  have hsq : (Real.sqrt lam)⁻¹ ≤ η := by
    have h1 : η⁻¹ ^ 2 ≤ lam := (le_max_right _ _).trans hlam
    have h2 : η⁻¹ ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le h1
    calc (Real.sqrt lam)⁻¹ ≤ (η⁻¹)⁻¹ := inv_anti₀ (by positivity) h2
      _ = η := inv_inv η
  have hs0 : 0 ≤ (Real.sqrt lam)⁻¹ := by positivity
  have hli : lam⁻¹ ≤ (Real.sqrt lam)⁻¹ := by
    have h1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam1
    have h2 : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam0.le
    exact inv_anti₀ hsq0 (by nlinarith)
  -- the two error bounds
  have hint_le : (N : ℝ) * ((d : ℝ) ^ 2 * ε + C₁ * (Real.sqrt lam)⁻¹ + C₀ * lam⁻¹) ≤ δ₀ := by
    have h1 : C₁ * (Real.sqrt lam)⁻¹ + C₀ * lam⁻¹ ≤ (C₁ + C₀) * η := by
      have := mul_le_mul_of_nonneg_left hsq hC₁
      have := mul_le_mul_of_nonneg_left (hli.trans hsq) hC₀
      linarith
    have h2 : (N : ℝ) * (C₁ + C₀) * η ≤ δ₀ / 2 :=
      mul_div_two_le (by linarith) hD₂ hδ₀.le
    have h3 := mul_le_mul_of_nonneg_left h1 N.coe_nonneg
    have e1 : (N : ℝ) * ((d : ℝ) ^ 2 * ε + C₁ * (Real.sqrt lam)⁻¹ + C₀ * lam⁻¹) =
        (N : ℝ) * ((d : ℝ) ^ 2 * ε) + (N : ℝ) * (C₁ * (Real.sqrt lam)⁻¹ + C₀ * lam⁻¹) := by
      ring
    have e2 : (N : ℝ) * ((C₁ + C₀) * η) = (N : ℝ) * (C₁ + C₀) * η := by ring
    rw [e1]
    linarith
  have hbd_le : (Nb : ℝ) * (ε + Cb * (Real.sqrt lam)⁻¹) ≤ δ₀ := by
    have h1 : Cb * (Real.sqrt lam)⁻¹ ≤ |Cb| * η :=
      (mul_le_mul_of_nonneg_right (le_abs_self Cb) hs0).trans
        (mul_le_mul_of_nonneg_left hsq (abs_nonneg Cb))
    have h2 : (Nb : ℝ) * |Cb| * η ≤ δ₀ / 2 := mul_div_two_le (by linarith) hD₂ hδ₀.le
    have h3 := mul_le_mul_of_nonneg_left h1 Nb.coe_nonneg
    have e1 : (Nb : ℝ) * (ε + Cb * (Real.sqrt lam)⁻¹) =
        (Nb : ℝ) * ε + (Nb : ℝ) * (Cb * (Real.sqrt lam)⁻¹) := by ring
    have e2 : (Nb : ℝ) * (|Cb| * η) = (Nb : ℝ) * |Cb| * η := by ring
    rw [e1]
    linarith
  -- measurability and bounds on `Q_T`
  have hQm : MeasurableSet (parabolicCyl Ω T) := (isOpen_parabolicCyl hΩ T).measurableSet
  have hSm : MeasurableSet S := measurableSet_parabolicCyl_bot_of_isOpen hΩ
  have hac : volume.restrict (parabolicCyl Ω T) ≪ volume.restrict S :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono (parabolicCyl_subset_bot T) le_rfl)
  have hae : ∀ {P : ℝ × (Fin d → ℝ) → Prop}, (∀ z ∈ S, P z) →
      ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), P z :=
    fun h => hac (ae_restrict_of_forall_mem hSm h)
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpt
  have hq1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hpt hp1
  unfold ObliqueRegulariser
  refine approxSolver_of_pieces' hp1 hpt a b c β γ lam (φ := latInd r)
    (fun q => (measurable_latInd r q).aestronglyMeasurable) (fun q z => latInd_nonneg r q z)
    (ae_of_all _ fun z => hasSum_latInd r z) (χ := latInd r)
    (fun q => (measurable_latInd r q).aestronglyMeasurable) (Mχ := 1)
    (ae_of_all _ fun z => tsum_latInd_rpow_le hq r z) (S := latEnl r) (M := M)
    (fun z s hs => card_le_of_mem_latEnl r z s hs) (δ := ENNReal.ofReal δ₀)
    (hsmall_of_inv hM1 hq1) fun q h hh => ?_
  by_cases hE : ∃ z₀ ∈ parabolicCyl Ω T, z₀ ∈ latEnl r q
  · obtain ⟨z₀, hz₀Q, hz₀E⟩ := hE
    have hz₀S : z₀ ∈ S := parabolicCyl_subset_bot T hz₀Q
    by_cases hint : ∀ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω
    · -- an interior index
      have hA : IsCh4Coeff κ (fun _ => a z₀) :=
        ⟨fun i j => aemeasurable_const, fun _ i j => ha_symm z₀ hz₀S i j,
          fun _ ξ => ha_ell z₀ hz₀S ξ⟩
      have hosc : ∀ z ∈ parabolicCyl Ω T, z ∈ latEnl r q → ∀ i j,
          |a z i j - a z₀ i j| ≤ ε := fun z hz hzE i j =>
        (hρ i j z (parabolicCyl_subset_bot T hz) z₀ hz₀S (by
          rw [dist_eq_norm]; linarith [norm_sub_le_of_mem_latEnl hr hzE hz₀E])).le
      obtain ⟨u, ut, ux, uxx, h1, h2, h3, h4, h5⟩ := interior_lattice_piece hd hp hp' hΩ hK hθ
        a b c β γ hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hlam0 (a z₀)
        (hN (a z₀) hA lam hlam0 ⊥) T hr q hint hε.le hκi hK hosc
        (fun i j => ((ha_uc i j).continuousOn.aestronglyMeasurable hSm).mono_ac hac)
        (fun i => (hb_meas i).aestronglyMeasurable.mono_ac hac)
        (hc_meas.aestronglyMeasurable.mono_ac hac)
        (hae fun z hz i j => abs_entry_le_of_ell hκ.1 (ha_symm z hz) (ha_ell z hz) i j)
        (hae fun z hz i => hb_bdd i z hz) (hae hc_bdd) hh
      exact ⟨u, ut, ux, uxx, h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right
        (coe_mul_ofReal_le hint_le) zero_le)⟩
    · -- a boundary index
      push Not at hint
      obtain ⟨u, ut, ux, uxx, h1, h2, h3, h4, h5⟩ := hCb T lam hlam1 q hint h hh
      exact ⟨u, ut, ux, uxx, h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right
        (coe_mul_ofReal_le hbd_le) zero_le)⟩
  · -- the box does not meet `Q_T`: the zero piece
    push Not at hE
    have h0 : ∀ z ∈ parabolicCyl Ω T, latInd r q z = 0 := fun z hz =>
      indicator_of_notMem (fun hb => hE z hz (latBox_subset_latEnl q hb)) _
    have herr : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
        obliqueOpL a b c lam 0 0 0 0 z - (latInd r q z : ℂ) * h z = 0 :=
      ae_restrict_of_forall_mem hQm fun z hz => by simp [obliqueOpL, h0 z hz]
    have hz : eLpNorm (fun z => obliqueOpL a b c lam 0 0 0 0 z - (latInd r q z : ℂ) * h z) p
        (volume.restrict (parabolicCyl Ω T)) = 0 := by
      rw [eLpNorm_congr_ae herr]
      exact eLpNorm_zero
    have hB0 : obliqueOpB β γ (0 : ℝ × (Fin d → ℝ) → ℂ) 0 = 0 := by
      funext z; simp [obliqueOpB]
    refine ⟨0, 0, 0, 0, IsW12pSobolev.zero p _, by rw [hB0]; exact isW01pZero_zero p _, ?_, ?_,
      ?_⟩
    · rw [MemLp, hz]; exact ENNReal.zero_lt_top
    · filter_upwards [herr] with z hz' _ using hz'
    · rw [hz]; exact zero_le

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The boundary lattice pieces from flat pieces and a chart transport

`HasBoundaryLatticePieces` (the boundary input of the lattice regulariser) is reduced to the
flat Neumann pieces (`flat_neumann_piece` with the model `exists_neumann_model`) and one explicit
interface, `BoundaryChartTransport`, which collects the coordinate changes near `∂Ω`
(flattening, time-dependent straightening, gauge of the Robin term, reverse transport).

`BoundaryChartTransport p κ k Ω a b c β γ` asks: there is `C_J` such that for every `ε > 0` and
every fine lattice (`r ≤ r₀(ε)`) there are bounds `K_a, K, Λ, C_t` with: for every `T`,
`λ ≥ 1`, boundary index `q` and `h ∈ L_p(Q_T)` there are flat data on `{t > T′, y_k > 0}`:
coefficients `ã, b̃, c̃` (Lean `aF, bF, cF`; bounded by `K_a`, `K`), a constant matrix `A` in
Krylov's class
`IsCh4Coeff κ`, a cut-off `ζ̃` (`C²`, compact support, derivatives `≤ Λ`, `D_kζ̃ = 0` on
`{y_k = 0}`) with `|ζ̃(ã − A)| ≤ ε`, weights `φ̃, χ̃` with `ζ̃φ̃ = φ̃`, `|φ̃| ≤ 1`,
`|φ̃| ≤ |χ̃|`, a set `S̃` off which `ζ̃` and its derivatives vanish, and a datum `h̃` with
`‖χ̃h̃‖ ≤ C_J ‖φ_q h‖`, such that every flat `U ∈ W^{1,2}_p` with `D_kU ∈ W̊^{0,1}_p` and flat
error `Ẽ = L̃U − φ̃h̃ ∈ L_p` vanishing off `S̃` is transported to a piece
`u ∈ W^{1,2}_p(Q_T)` with `Bu ∈ W̊^{0,1}_p(Q_T)`, error `Lu − φ_q h` vanishing off
`latEnl r q` and `‖Lu − φ_q h‖ ≤ C_J ‖Ẽ‖ + C_t λ^{−1/2} ‖U‖_{W,λ}`
(the last term is the commutator of the gauge multiplier).

Main result: `hasBoundaryLatticePieces_of_chartTransport`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer) and §8.5 (flattening the boundary;
  elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The chart transport near the boundary** (explicit interface). See the section docstring. -/
def BoundaryChartTransport (p : ℝ≥0∞) (κ : ℝ) (k : Fin d)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ) :
    Prop :=
  ∃ CJ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∃ Ka K Λ Ct : ℝ, 0 ≤ Ka ∧ 0 ≤ K ∧ 0 ≤ Λ ∧ 0 ≤ Ct ∧
    ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → ∀ q : ℤ × (Fin d → ℤ),
      (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
      ∀ h : ℝ × (Fin d → ℝ) → ℂ, MemLp h p (volume.restrict (parabolicCyl Ω T)) →
      ∃ (T' : WithBot ℝ) (aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
        (bF : Fin d → ℝ × (Fin d → ℝ) → ℝ) (cF : ℝ × (Fin d → ℝ) → ℝ)
        (A : Matrix (Fin d) (Fin d) ℝ) (ζ : ℝ × (Fin d → ℝ) → ℝ) (R : ℝ)
        (φ χ : ℝ × (Fin d → ℝ) → ℝ) (S : Set (ℝ × (Fin d → ℝ))) (h' : ℝ × (Fin d → ℝ) → ℂ),
        IsCh4Coeff κ (fun _ => A) ∧ IsC2Bdd ζ ∧ Ch04d.IsLoc R ζ ∧ Ch04d.IsLoc R (dT ζ) ∧
        (∀ i, Ch04d.IsLoc R (dX ζ i)) ∧ (∀ i j, Ch04d.IsLoc R (dXX ζ i j)) ∧
        (∀ t (x : Fin d → ℝ), x k = 0 → dX ζ k (t, x) = 0) ∧ (∀ z, |ζ z| ≤ 1) ∧
        (∀ z, |dT ζ z| ≤ Λ) ∧ (∀ i z, |dX ζ i z| ≤ Λ) ∧ (∀ i j z, |dXX ζ i j z| ≤ Λ) ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j, |ζ z * (aF z i j - A i j)| ≤ ε) ∧
        (∀ i j, AEStronglyMeasurable (fun z => aF z i j) (volume.restrict (neumannCyl k T'))) ∧
        (∀ i, AEStronglyMeasurable (bF i) (volume.restrict (neumannCyl k T'))) ∧
        AEStronglyMeasurable cF (volume.restrict (neumannCyl k T')) ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j, |aF z i j| ≤ Ka) ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i, |bF i z| ≤ K) ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), |cF z| ≤ K) ∧
        AEStronglyMeasurable φ (volume.restrict (neumannCyl k T')) ∧
        (∀ z, ζ z * φ z = φ z) ∧ (∀ z, |φ z| ≤ 1) ∧ (∀ z, |φ z| ≤ |χ z|) ∧
        (∀ z ∉ S, ζ z = 0 ∧ dT ζ z = 0 ∧ (∀ i, dX ζ i z = 0) ∧ ∀ i j, dXX ζ i j z = 0) ∧
        MemLp h' p (volume.restrict (neumannCyl k T')) ∧
        eLpNorm (fun z => χ z • h' z) p (volume.restrict (neumannCyl k T')) ≤
          (CJ : ℝ≥0∞) * eLpNorm (fun z => latInd r q z • h z) p
            (volume.restrict (parabolicCyl Ω T)) ∧
        ∀ U Ut Ux Uxx, IsW12pSobolev p (neumannCyl k T') U Ut Ux Uxx →
          IsW01pZero p (neumannCyl k T') (Ux k) →
          MemLp (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z - (φ z : ℂ) * h' z) p
            (volume.restrict (neumannCyl k T')) →
          (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), z ∉ S →
            obliqueOpL aF bF cF lam U Ut Ux Uxx z - (φ z : ℂ) * h' z = 0) →
          ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
            IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) ∧
            MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
              (volume.restrict (parabolicCyl Ω T)) ∧
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), z ∉ latEnl r q →
              obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z = 0) ∧
            eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
                (volume.restrict (parabolicCyl Ω T)) ≤
              (CJ : ℝ≥0∞) * eLpNorm (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z -
                  (φ z : ℂ) * h' z) p (volume.restrict (neumannCyl k T')) +
                ENNReal.ofReal (Ct * (Real.sqrt lam)⁻¹) *
                  wNormH p (neumannCyl k T') lam U Ut Ux Uxx

/-- The real-number bookkeeping of the boundary piece: with `s = λ^{−1/2} ≤ 1` and
`λ^{−1} ≤ s`, the flat error `J N δ J + C_t s M D₁ N J` is at most `N_b (ε + C_b s)`. -/
theorem bdry_const_le {J N D2 D1 ε C₁ C₀ Ct M s li : ℝ} (hJ : 0 ≤ J) (hN : 0 ≤ N)
    (hD2 : 0 ≤ D2) (hD1 : 0 ≤ D1) (hε : 0 ≤ ε) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hCt : 0 ≤ Ct)
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hli : li ≤ s) :
    J * (N * ((D2 * ε + C₁ * s + C₀ * li) * J)) + Ct * (s * (M * (D1 * (N * J)))) ≤
      (J * N * (J * (D2 + 1) + D1)) * (ε + ((C₁ + C₀) + Ct * M) * s) := by
  have e0 : J * (N * ((D2 * ε + C₁ * s + C₀ * li) * J)) + Ct * (s * (M * (D1 * (N * J)))) =
      J * (N * (D2 * ε + C₁ * s + C₀ * li) * J) + Ct * s * (M * (D1 * (N * J))) := by ring
  rw [e0]
  have h1 : C₀ * li ≤ C₀ * s := mul_le_mul_of_nonneg_left hli hC₀
  have hJN : 0 ≤ J * N := mul_nonneg hJ hN
  have hJNJ : 0 ≤ J * N * J := mul_nonneg hJN hJ
  have e1 : J * (N * (D2 * ε + C₁ * s + C₀ * li) * J) ≤
      J * N * J * (D2 * ε + (C₁ + C₀) * s) := by
    have := mul_le_mul_of_nonneg_left (show D2 * ε + C₁ * s + C₀ * li ≤
      D2 * ε + (C₁ + C₀) * s by nlinarith) hJNJ
    nlinarith
  have e2 : J * N * J * (D2 * ε + (C₁ + C₀) * s) ≤
      J * N * J * ((D2 + 1) * (ε + (C₁ + C₀) * s)) := by
    refine mul_le_mul_of_nonneg_left ?_ hJNJ
    have : 0 ≤ (C₁ + C₀) * s := by positivity
    nlinarith
  have e3 : Ct * s * (M * (D1 * (N * J))) ≤ J * N * D1 * (Ct * M * s) := by
    nlinarith [le_refl (Ct * s * M * D1 * N * J)]
  have hfin : J * N * J * ((D2 + 1) * (ε + (C₁ + C₀) * s)) + J * N * D1 * (Ct * M * s) ≤
      (J * N * (J * (D2 + 1) + D1)) * (ε + ((C₁ + C₀) + Ct * M) * s) := by
    have a1 : 0 ≤ J * N * J * (D2 + 1) * (Ct * M * s) := by positivity
    have a2 : 0 ≤ J * N * D1 * (ε + (C₁ + C₀) * s) := by positivity
    nlinarith
  linarith

/-- **The boundary lattice pieces from the flat Neumann pieces and the chart transport.** -/
theorem hasBoundaryLatticePieces_of_chartTransport {n : ℕ} {κ : ℝ} (hκ : 0 < κ ∧ κ < 1)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) (k : Fin (n + 1))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {c : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (H : BoundaryChartTransport p κ k Ω a b c β γ) :
    HasBoundaryLatticePieces p Ω a b c β γ := by
  obtain ⟨N, hN⟩ := exists_neumann_model hκ hp hp' n k
  obtain ⟨CJ, hCJ⟩ := H
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set D1 : ℝ := (D + 1) ^ 2
  set Nb : ℝ := (CJ : ℝ) * N * ((CJ : ℝ) * (D ^ 2 + 1) + D1)
  have hNb : 0 ≤ Nb := by positivity
  refine ⟨Real.toNNReal Nb, fun ε hε => ?_⟩
  obtain ⟨r₀, hr₀, hrF⟩ := hCJ ε hε
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  obtain ⟨Ka, K, Λ, Ct, hKa, hK, hΛ, hCt, hT⟩ := hrF r hr hrr
  set C₁ : ℝ := D * K + 2 * D ^ 2 * Ka * Λ
  set C₀ : ℝ := K + Λ + D ^ 2 * Ka * Λ + D * K * Λ
  set M : ℝ := ((D + 1) ^ 2 + 1) * max Λ 1
  have hM : 0 ≤ M := by positivity
  refine ⟨(C₁ + C₀) + Ct * M, fun T lam hlam q hq h hh => ?_⟩
  obtain ⟨T', aF, bF, cF, A, ζ, R, φ, χ, S, h', hA, hζ, l0, l1, l2, l3, hζ0, hζ1, hζt, hζx, hζxx,
    hosc, ham, hbm, hcm, ha, hb, hc, hφm, hζφ, hφ1, hφχ, hS, hh', hχh, hback⟩ :=
    hT T lam hlam q hq h hh
  obtain ⟨U, Ut, Ux, Uxx, hU, hBU, hEL, hE0, hE, hW⟩ :=
    flat_neumann_piece hp hp' k aF bF cF hlam A (hN A hA lam hlam T') hζ l0 l1 l2 l3 hζ0
      hε.le hKa hK hΛ hζ1 hζt hζx hζxx hosc ham hbm hcm ha hb hc hφm hζφ hφ1 hφχ hS hh'
  obtain ⟨u, ut, ux, uxx, hu, hBu, heL, he0, he⟩ := hback U Ut Ux Uxx hU hBU hEL hE0
  refine ⟨u, ut, ux, uxx, hu, hBu, heL, he0, he.trans ?_⟩
  -- the bookkeeping
  set X := eLpNorm (fun z => latInd r q z • h z) p (volume.restrict (parabolicCyl Ω T))
  set X' := eLpNorm (fun z => χ z • h' z) p (volume.restrict (neumannCyl k T'))
  set s : ℝ := (Real.sqrt lam)⁻¹
  have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hs : 0 ≤ s := inv_nonneg.2 (zero_le_one.trans hs1)
  have hli : lam⁻¹ ≤ s := by
    have e : lam⁻¹ = s * s := by
      rw [← mul_inv, Real.mul_self_sqrt (zero_le_one.trans hlam)]
    rw [e]
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ hs1)
  set δ : ℝ := D ^ 2 * ε + C₁ * s + C₀ * lam⁻¹
  have hD' : ((n + 1 : ℕ) : ℝ) = D := rfl
  have hdd : ((((n + 1 : ℕ) : ℝ≥0∞) + 1) ^ 2 : ℝ≥0∞) = ENNReal.ofReal D1 := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add hD0 zero_le_one,
      ENNReal.ofReal_one, hD, ENNReal.ofReal_natCast]
  have hcj : (CJ : ℝ≥0∞) = ENNReal.ofReal (CJ : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
  have hn : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
  have hE' : eLpNorm (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z - (φ z : ℂ) * h' z) p
      (volume.restrict (neumannCyl k T')) ≤ (N : ℝ≥0∞) * ENNReal.ofReal δ * ((CJ : ℝ≥0∞) * X) :=
    hE.trans (mul_le_mul_of_nonneg_left hχh zero_le)
  have hW' : wNormH p (neumannCyl k T') lam U Ut Ux Uxx ≤
      ENNReal.ofReal M * (ENNReal.ofReal D1 * ((N : ℝ≥0∞) * ((CJ : ℝ≥0∞) * X))) := by
    refine hW.trans ?_
    rw [← hdd]
    gcongr
  have hδ : 0 ≤ δ := by positivity
  calc (CJ : ℝ≥0∞) * eLpNorm (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z -
          (φ z : ℂ) * h' z) p (volume.restrict (neumannCyl k T')) +
        ENNReal.ofReal (Ct * s) * wNormH p (neumannCyl k T') lam U Ut Ux Uxx
      ≤ (CJ : ℝ≥0∞) * ((N : ℝ≥0∞) * ENNReal.ofReal δ * ((CJ : ℝ≥0∞) * X)) +
        ENNReal.ofReal (Ct * s) *
          (ENNReal.ofReal M * (ENNReal.ofReal D1 * ((N : ℝ≥0∞) * ((CJ : ℝ≥0∞) * X)))) := by
        gcongr
    _ = ENNReal.ofReal ((CJ : ℝ) * ((N : ℝ) * (δ * (CJ : ℝ))) +
          Ct * (s * (M * (D1 * ((N : ℝ) * (CJ : ℝ)))))) * X := by
        have hD1 : 0 ≤ D1 := sq_nonneg _
        rw [ENNReal.ofReal_add (p := (CJ : ℝ) * ((N : ℝ) * (δ * (CJ : ℝ))))
          (q := Ct * (s * (M * (D1 * ((N : ℝ) * (CJ : ℝ)))))) (by positivity) (by positivity),
          ENNReal.ofReal_mul (NNReal.coe_nonneg CJ), ENNReal.ofReal_mul (NNReal.coe_nonneg N),
          ENNReal.ofReal_mul hδ, ENNReal.ofReal_mul hCt, ENNReal.ofReal_mul hCt,
          ENNReal.ofReal_mul hs, ENNReal.ofReal_mul hM, ENNReal.ofReal_mul hD1,
          ENNReal.ofReal_mul (NNReal.coe_nonneg N), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
        ring
    _ ≤ ENNReal.ofReal (Nb * (ε + ((C₁ + C₀) + Ct * M) * s)) * X := by
        gcongr
        exact bdry_const_le (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (sq_nonneg D)
          (by positivity) hε.le (by positivity) (by positivity) hCt hM hs hli
    _ = ((Real.toNNReal Nb : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (ε + ((C₁ + C₀) + Ct * M) * s) *
          X := by
        rw [ENNReal.ofReal_mul hNb]
        rfl

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The localised chart transport near the boundary

A weaker variant of the interface `BoundaryChartTransport`: in `BoundaryChartTransportLoc` the
back-transport clause is asked only for flat pieces `U` that vanish, together with their
representative derivatives `U_t, D_iU, D_jD_iU`, off the flat support set `S̃`. The flat
pieces produced by `flat_neumann_piece` have this property (`U = ζ̃w`, and `ζ̃` vanishes with
all its derivatives off `S̃`; `flat_neumann_piece_loc`), so `HasBoundaryLatticePieces` follows
from the weaker interface as well (`hasBoundaryLatticePieces_of_chartTransportLoc`). The
provider of the interface then needs no second localising cut-off: `S̃` (chosen inside the chart
image) already localises `U`. `BoundaryChartTransport` implies the variant
(`BoundaryChartTransport.toLoc`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer) and §8.5 (flattening the boundary;
  elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `flat_neumann_piece` with one more conclusion: the piece `U = ζw` and its representative
derivatives vanish off `S` (wherever `ζ` and all its derivatives vanish). -/
theorem flat_neumann_piece_loc {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) (k : Fin d)
    {T : WithBot ℝ} (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ)
    {lam : ℝ} (hlam : 1 ≤ lam) (A : Matrix (Fin d) (Fin d) ℝ) {N : ℝ≥0}
    (hmodel : ∀ H : ℝ × (Fin d → ℝ) → ℂ, MemLp H p (volume.restrict (neumannCyl k T)) →
      ∃ w wt wx wxx, IsW12pSobolev p (neumannCyl k T) w wt wx wxx ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
          wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z) ∧
        IsW01pZero p (neumannCyl k T) (wx k) ∧
        wNormH p (neumannCyl k T) lam w wt wx wxx ≤
          (N : ℝ≥0∞) * eLpNorm H p (volume.restrict (neumannCyl k T)))
    {ζ : ℝ × (Fin d → ℝ) → ℝ} (hζ : IsC2Bdd ζ) {R : ℝ} (l0 : Ch04d.IsLoc R ζ)
    (l1 : Ch04d.IsLoc R (dT ζ)) (l2 : ∀ i, Ch04d.IsLoc R (dX ζ i))
    (l3 : ∀ i j, Ch04d.IsLoc R (dXX ζ i j))
    (hζ0 : ∀ t (x : Fin d → ℝ), x k = 0 → dX ζ k (t, x) = 0) {ε Ka K Λ : ℝ} (hε : 0 ≤ ε)
    (hKa : 0 ≤ Ka) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hζ1 : ∀ z, |ζ z| ≤ 1)
    (hζt : ∀ z, |dT ζ z| ≤ Λ) (hζx : ∀ i z, |dX ζ i z| ≤ Λ) (hζxx : ∀ i j z, |dXX ζ i j z| ≤ Λ)
    (hosc : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)), ∀ i j, |ζ z * (a z i j - A i j)| ≤ ε)
    (ham : ∀ i j, AEStronglyMeasurable (fun z => a z i j) (volume.restrict (neumannCyl k T)))
    (hbm : ∀ i, AEStronglyMeasurable (b i) (volume.restrict (neumannCyl k T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (neumannCyl k T)))
    (ha : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)), ∀ i j, |a z i j| ≤ Ka)
    (hb : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)), ∀ i, |b i z| ≤ K)
    (hc : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)), |c z| ≤ K)
    {φ χ : ℝ × (Fin d → ℝ) → ℝ} (hφm : AEStronglyMeasurable φ (volume.restrict (neumannCyl k T)))
    (hζφ : ∀ z, ζ z * φ z = φ z) (hφ1 : ∀ z, |φ z| ≤ 1) (hφχ : ∀ z, |φ z| ≤ |χ z|)
    {S : Set (ℝ × (Fin d → ℝ))}
    (hS : ∀ z ∉ S, ζ z = 0 ∧ dT ζ z = 0 ∧ (∀ i, dX ζ i z = 0) ∧ ∀ i j, dXX ζ i j z = 0)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : MemLp h p (volume.restrict (neumannCyl k T))) :
    ∃ u ut ux uxx,
      IsW12pSobolev p (neumannCyl k T) u ut ux uxx ∧ IsW01pZero p (neumannCyl k T) (ux k) ∧
      (∀ z ∉ S, u z = 0 ∧ ut z = 0 ∧ (∀ i, ux i z = 0) ∧ ∀ i j, uxx i j z = 0) ∧
      MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z) p
        (volume.restrict (neumannCyl k T)) ∧
      (∀ᵐ z ∂(volume.restrict (neumannCyl k T)), z ∉ S →
        obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z = 0) ∧
      eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ z : ℂ) * h z) p
          (volume.restrict (neumannCyl k T)) ≤
        (N : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) ^ 2 * ε +
          ((d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ) * (Real.sqrt lam)⁻¹ +
          (K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ) * lam⁻¹) *
          eLpNorm (fun z => χ z • h z) p (volume.restrict (neumannCyl k T)) ∧
      wNormH p (neumannCyl k T) lam u ut ux uxx ≤
        ENNReal.ofReal (((d + 1) ^ 2 + 1) * max Λ 1) * (((d : ℝ≥0∞) + 1) ^ 2 *
          ((N : ℝ≥0∞) * eLpNorm (fun z => χ z • h z) p (volume.restrict (neumannCyl k T)))) := by
  set μQ := volume.restrict (neumannCyl k T)
  set F : ℝ × (Fin d → ℝ) → ℂ := fun z => (φ z : ℂ) * h z with hF
  have hFm : AEStronglyMeasurable F μQ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hφm).mul hh.aestronglyMeasurable
  have hFn : ∀ z, ‖F z‖ ≤ ‖h z‖ := fun z => by
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 z)
  have hFLp : MemLp F p μQ := hh.of_le hFm (Eventually.of_forall hFn)
  obtain ⟨w, wt, wx, wxx, hw, heq, hBw, hwN⟩ := hmodel F hFLp
  have hHF : ∀ z, (ζ z : ℂ) * F z = F z := fun z => by
    simp only [hF, ← mul_assoc, ← Complex.ofReal_mul, hζφ z]
  have hU := Ch04d.isW12pSobolev_mul_loc hp.le le_rfl hp'.ne hw hζ l0 l1 l2 l3
  have hEm : AEStronglyMeasurable (fun z => obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * dT ζ z) (fun i z => wx i z * ζ z + w z * dX ζ i z)
      (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
        w z * dXX ζ i j z)) z - F z) μQ :=
    (aestronglyMeasurable_obliqueOpL ham hbm hcm lam hU.1.aestronglyMeasurable
      hU.2.1.aestronglyMeasurable (fun i => (hU.2.2.1 i).aestronglyMeasurable)
      fun i j => (hU.2.2.2.1 i j).aestronglyMeasurable).sub hFm
  have hE := eLpNorm_obliqueOpL_cut_sub_le (Ω := neumannCyl k T) hp.le a b c
    (zero_lt_one.trans_le hlam) A hw.1.aestronglyMeasurable hε hKa hK hΛ hEm heq
    hHF hosc ha hb hc hζ1 hζt hζx hζxx
  have hFχ : eLpNorm F p μQ ≤ eLpNorm (fun z => χ z • h z) p μQ := by
    refine eLpNorm_mono_ae hFm (Eventually.of_forall fun z => ?_)
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφχ z) (norm_nonneg _)
  set δ₀ := ENNReal.ofReal ((d : ℝ) ^ 2 * ε +
    ((d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ) * (Real.sqrt lam)⁻¹ +
    (K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ) * lam⁻¹)
  have hE' : eLpNorm (fun z => obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * dT ζ z) (fun i z => wx i z * ζ z + w z * dX ζ i z)
      (fun i j z => wxx i j z * ζ z + wx i z * dX ζ j z + (wx j z * dX ζ i z +
        w z * dXX ζ i j z)) z - F z) p μQ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm F p μQ) :=
    hE.trans (mul_le_mul_of_nonneg_left hwN zero_le)
  have hlt := lt_of_le_of_lt hE' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hFLp.eLpNorm_lt_top))
  refine ⟨_, _, _, _, hU, isW01pZero_neumann_cut k T hp.le hp'.ne hw hBw hζ hΛ hζ1 hζx hζxx hζ0,
    fun z hz => ?_, hlt, ?_, ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hS z hz
    simp [h0, h1, h2, h3]
  · refine Eventually.of_forall fun z hz => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hS z hz
    exact obliqueOpL_cut_sub_eq_zero a b c lam w wt F wx wxx ζ (dT ζ) (dX ζ) (dXX ζ) z
      (hHF z) h0 h1 h2 h3
  · calc _ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm F p μQ) := hE'
      _ ≤ δ₀ * ((N : ℝ≥0∞) * eLpNorm (fun z => χ z • h z) p μQ) := by gcongr
      _ = _ := by ring
  · refine (wNormH_cut_le hp.le hlam hw hζ hζ1 hζt hζx hζxx hU).trans ?_
    gcongr
    exact hwN.trans (mul_le_mul_of_nonneg_left hFχ zero_le)

/-- **The localised chart transport near the boundary** (explicit interface): as
`BoundaryChartTransport`, but the back-transport clause is only asked for flat pieces `U` that
vanish, with their representative derivatives, off the flat support set `S̃`. -/
def BoundaryChartTransportLoc (p : ℝ≥0∞) (κ : ℝ) (k : Fin d)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ) :
    Prop :=
  ∃ CJ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∃ Ka K Λ Ct : ℝ, 0 ≤ Ka ∧ 0 ≤ K ∧ 0 ≤ Λ ∧ 0 ≤ Ct ∧
    ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → ∀ q : ℤ × (Fin d → ℤ),
      (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
      ∀ h : ℝ × (Fin d → ℝ) → ℂ, MemLp h p (volume.restrict (parabolicCyl Ω T)) →
      ∃ (T' : WithBot ℝ) (aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
        (bF : Fin d → ℝ × (Fin d → ℝ) → ℝ) (cF : ℝ × (Fin d → ℝ) → ℝ)
        (A : Matrix (Fin d) (Fin d) ℝ) (ζ : ℝ × (Fin d → ℝ) → ℝ) (R : ℝ)
        (φ χ : ℝ × (Fin d → ℝ) → ℝ) (S : Set (ℝ × (Fin d → ℝ))) (h' : ℝ × (Fin d → ℝ) → ℂ),
        IsCh4Coeff κ (fun _ => A) ∧ IsC2Bdd ζ ∧ Ch04d.IsLoc R ζ ∧ Ch04d.IsLoc R (dT ζ) ∧
        (∀ i, Ch04d.IsLoc R (dX ζ i)) ∧ (∀ i j, Ch04d.IsLoc R (dXX ζ i j)) ∧
        (∀ t (x : Fin d → ℝ), x k = 0 → dX ζ k (t, x) = 0) ∧ (∀ z, |ζ z| ≤ 1) ∧
        (∀ z, |dT ζ z| ≤ Λ) ∧ (∀ i z, |dX ζ i z| ≤ Λ) ∧ (∀ i j z, |dXX ζ i j z| ≤ Λ) ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j, |ζ z * (aF z i j - A i j)| ≤ ε) ∧
        (∀ i j, AEStronglyMeasurable (fun z => aF z i j) (volume.restrict (neumannCyl k T'))) ∧
        (∀ i, AEStronglyMeasurable (bF i) (volume.restrict (neumannCyl k T'))) ∧
        AEStronglyMeasurable cF (volume.restrict (neumannCyl k T')) ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j, |aF z i j| ≤ Ka) ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i, |bF i z| ≤ K) ∧
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), |cF z| ≤ K) ∧
        AEStronglyMeasurable φ (volume.restrict (neumannCyl k T')) ∧
        (∀ z, ζ z * φ z = φ z) ∧ (∀ z, |φ z| ≤ 1) ∧ (∀ z, |φ z| ≤ |χ z|) ∧
        (∀ z ∉ S, ζ z = 0 ∧ dT ζ z = 0 ∧ (∀ i, dX ζ i z = 0) ∧ ∀ i j, dXX ζ i j z = 0) ∧
        MemLp h' p (volume.restrict (neumannCyl k T')) ∧
        eLpNorm (fun z => χ z • h' z) p (volume.restrict (neumannCyl k T')) ≤
          (CJ : ℝ≥0∞) * eLpNorm (fun z => latInd r q z • h z) p
            (volume.restrict (parabolicCyl Ω T)) ∧
        ∀ U Ut Ux Uxx, IsW12pSobolev p (neumannCyl k T') U Ut Ux Uxx →
          IsW01pZero p (neumannCyl k T') (Ux k) →
          (∀ z ∉ S, U z = 0 ∧ Ut z = 0 ∧ (∀ i, Ux i z = 0) ∧ ∀ i j, Uxx i j z = 0) →
          MemLp (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z - (φ z : ℂ) * h' z) p
            (volume.restrict (neumannCyl k T')) →
          (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), z ∉ S →
            obliqueOpL aF bF cF lam U Ut Ux Uxx z - (φ z : ℂ) * h' z = 0) →
          ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
            IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) ∧
            MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
              (volume.restrict (parabolicCyl Ω T)) ∧
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), z ∉ latEnl r q →
              obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z = 0) ∧
            eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
                (volume.restrict (parabolicCyl Ω T)) ≤
              (CJ : ℝ≥0∞) * eLpNorm (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z -
                  (φ z : ℂ) * h' z) p (volume.restrict (neumannCyl k T')) +
                ENNReal.ofReal (Ct * (Real.sqrt lam)⁻¹) *
                  wNormH p (neumannCyl k T') lam U Ut Ux Uxx

/-- The original interface implies the localised one. -/
theorem BoundaryChartTransport.toLoc {p : ℝ≥0∞} {κ : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (H : BoundaryChartTransport p κ k Ω a b c β γ) :
    BoundaryChartTransportLoc p κ k Ω a b c β γ := by
  obtain ⟨CJ, hCJ⟩ := H
  refine ⟨CJ, fun ε hε => ?_⟩
  obtain ⟨r₀, hr₀, hr⟩ := hCJ ε hε
  refine ⟨r₀, hr₀, fun r hr0 hrr => ?_⟩
  obtain ⟨Ka, K, Λ, Ct, h1, h2, h3, h4, hT⟩ := hr r hr0 hrr
  refine ⟨Ka, K, Λ, Ct, h1, h2, h3, h4, fun T lam hlam q hq h hh => ?_⟩
  obtain ⟨T', aF, bF, cF, A, ζ, R, φ, χ, S, h', H⟩ := hT T lam hlam q hq h hh
  refine ⟨T', aF, bF, cF, A, ζ, R, φ, χ, S, h', ?_⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
    x19, x20, x21, x22, x23, x24, x25, hb⟩ := H
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18,
    x19, x20, x21, x22, x23, x24, x25, fun U Ut Ux Uxx hU hBU _ => hb U Ut Ux Uxx hU hBU⟩

/-- **The boundary lattice pieces from the flat Neumann pieces and the localised chart
transport.** -/
theorem hasBoundaryLatticePieces_of_chartTransportLoc {n : ℕ} {κ : ℝ} (hκ : 0 < κ ∧ κ < 1)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) (k : Fin (n + 1))
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {c : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (H : BoundaryChartTransportLoc p κ k Ω a b c β γ) :
    HasBoundaryLatticePieces p Ω a b c β γ := by
  obtain ⟨N, hN⟩ := exists_neumann_model hκ hp hp' n k
  obtain ⟨CJ, hCJ⟩ := H
  set D : ℝ := ((n + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set D1 : ℝ := (D + 1) ^ 2
  set Nb : ℝ := (CJ : ℝ) * N * ((CJ : ℝ) * (D ^ 2 + 1) + D1)
  have hNb : 0 ≤ Nb := by positivity
  refine ⟨Real.toNNReal Nb, fun ε hε => ?_⟩
  obtain ⟨r₀, hr₀, hrF⟩ := hCJ ε hε
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  obtain ⟨Ka, K, Λ, Ct, hKa, hK, hΛ, hCt, hT⟩ := hrF r hr hrr
  set C₁ : ℝ := D * K + 2 * D ^ 2 * Ka * Λ
  set C₀ : ℝ := K + Λ + D ^ 2 * Ka * Λ + D * K * Λ
  set M : ℝ := ((D + 1) ^ 2 + 1) * max Λ 1
  have hM : 0 ≤ M := by positivity
  refine ⟨(C₁ + C₀) + Ct * M, fun T lam hlam q hq h hh => ?_⟩
  obtain ⟨T', aF, bF, cF, A, ζ, R, φ, χ, S, h', hA, hζ, l0, l1, l2, l3, hζ0, hζ1, hζt, hζx, hζxx,
    hosc, ham, hbm, hcm, ha, hb, hc, hφm, hζφ, hφ1, hφχ, hS, hh', hχh, hback⟩ :=
    hT T lam hlam q hq h hh
  obtain ⟨U, Ut, Ux, Uxx, hU, hBU, hUS, hEL, hE0, hE, hW⟩ :=
    flat_neumann_piece_loc hp hp' k aF bF cF hlam A (hN A hA lam hlam T') hζ l0 l1 l2 l3 hζ0
      hε.le hKa hK hΛ hζ1 hζt hζx hζxx hosc ham hbm hcm ha hb hc hφm hζφ hφ1 hφχ hS hh'
  obtain ⟨u, ut, ux, uxx, hu, hBu, heL, he0, he⟩ := hback U Ut Ux Uxx hU hBU hUS hEL hE0
  refine ⟨u, ut, ux, uxx, hu, hBu, heL, he0, he.trans ?_⟩
  -- the bookkeeping
  set X := eLpNorm (fun z => latInd r q z • h z) p (volume.restrict (parabolicCyl Ω T))
  set X' := eLpNorm (fun z => χ z • h' z) p (volume.restrict (neumannCyl k T'))
  set s : ℝ := (Real.sqrt lam)⁻¹
  have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hs : 0 ≤ s := inv_nonneg.2 (zero_le_one.trans hs1)
  have hli : lam⁻¹ ≤ s := by
    have e : lam⁻¹ = s * s := by
      rw [← mul_inv, Real.mul_self_sqrt (zero_le_one.trans hlam)]
    rw [e]
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ hs1)
  set δ : ℝ := D ^ 2 * ε + C₁ * s + C₀ * lam⁻¹
  have hD' : ((n + 1 : ℕ) : ℝ) = D := rfl
  have hdd : ((((n + 1 : ℕ) : ℝ≥0∞) + 1) ^ 2 : ℝ≥0∞) = ENNReal.ofReal D1 := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add hD0 zero_le_one,
      ENNReal.ofReal_one, hD, ENNReal.ofReal_natCast]
  have hcj : (CJ : ℝ≥0∞) = ENNReal.ofReal (CJ : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
  have hn : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
  have hE' : eLpNorm (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z - (φ z : ℂ) * h' z) p
      (volume.restrict (neumannCyl k T')) ≤ (N : ℝ≥0∞) * ENNReal.ofReal δ * ((CJ : ℝ≥0∞) * X) :=
    hE.trans (mul_le_mul_of_nonneg_left hχh zero_le)
  have hW' : wNormH p (neumannCyl k T') lam U Ut Ux Uxx ≤
      ENNReal.ofReal M * (ENNReal.ofReal D1 * ((N : ℝ≥0∞) * ((CJ : ℝ≥0∞) * X))) := by
    refine hW.trans ?_
    rw [← hdd]
    gcongr
  have hδ : 0 ≤ δ := by positivity
  calc (CJ : ℝ≥0∞) * eLpNorm (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z -
          (φ z : ℂ) * h' z) p (volume.restrict (neumannCyl k T')) +
        ENNReal.ofReal (Ct * s) * wNormH p (neumannCyl k T') lam U Ut Ux Uxx
      ≤ (CJ : ℝ≥0∞) * ((N : ℝ≥0∞) * ENNReal.ofReal δ * ((CJ : ℝ≥0∞) * X)) +
        ENNReal.ofReal (Ct * s) *
          (ENNReal.ofReal M * (ENNReal.ofReal D1 * ((N : ℝ≥0∞) * ((CJ : ℝ≥0∞) * X)))) := by
        gcongr
    _ = ENNReal.ofReal ((CJ : ℝ) * ((N : ℝ) * (δ * (CJ : ℝ))) +
          Ct * (s * (M * (D1 * ((N : ℝ) * (CJ : ℝ)))))) * X := by
        have hD1 : 0 ≤ D1 := sq_nonneg _
        rw [ENNReal.ofReal_add (p := (CJ : ℝ) * ((N : ℝ) * (δ * (CJ : ℝ))))
          (q := Ct * (s * (M * (D1 * ((N : ℝ) * (CJ : ℝ)))))) (by positivity) (by positivity),
          ENNReal.ofReal_mul (NNReal.coe_nonneg CJ), ENNReal.ofReal_mul (NNReal.coe_nonneg N),
          ENNReal.ofReal_mul hδ, ENNReal.ofReal_mul hCt, ENNReal.ofReal_mul hCt,
          ENNReal.ofReal_mul hs, ENNReal.ofReal_mul hM, ENNReal.ofReal_mul hD1,
          ENNReal.ofReal_mul (NNReal.coe_nonneg N), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]
        ring
    _ ≤ ENNReal.ofReal (Nb * (ε + ((C₁ + C₀) + Ct * M) * s)) * X := by
        gcongr
        exact bdry_const_le (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (sq_nonneg D)
          (by positivity) hε.le (by positivity) (by positivity) hCt hM hs hli
    _ = ((Real.toNNReal Nb : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (ε + ((C₁ + C₀) + Ct * M) * s) *
          X := by
        rw [ENNReal.ofReal_mul hNb]
        rfl

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
