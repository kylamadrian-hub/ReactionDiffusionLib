/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.IsCh4Coeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.FlatBoundaryCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.TransportFreezing
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.OperatorTransform
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.InverseOperator
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.InverseFamily
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenUnif

/-!
# The operator and the boundary condition after a change of variables

The boundary condition and its coefficients after a time-dependent straightening, and the
principal coefficients pulled back through a `C^{1,1}` change of variables: size,
oscillation, ellipticity.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The boundary condition after a time-dependent straightening
* The boundary coefficients after a time-dependent change of variables
* Principal coefficients under a change of variables: size, oscillation, ellipticity
* Pulling the operator back through a `C^{1,1}` change of variables
* Oscillation of the pulled-back coefficients
* Oscillation of the twice transported leading coefficients

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## The boundary condition after a time-dependent straightening

Boundary piece of the bounded-domain assembly, straightening step. Let `Ψ̃(t, y) = (t, Φ(t, y))`
with `Φ` a `C^{1,1}` family preserving the sign of `y_0`, so that `Ψ̃` maps
`Q_T = {t > T, y_0 > 0}` onto itself. If `W̊(h − g)` holds on `Q_T` for a first-order
boundary expression `h` of `u ∈ W^{1,2}_p(Q_T)`, then `W̊(h ∘ Ψ̃ − g ∘ Ψ̃)`
(`IsW01pZero.comp_timeMap_neumannCyl`). Writing `h ∘ Ψ̃ = Σ_i a_i D_i w + m̂ w` with
`w = u ∘ Ψ̃` and global coefficients `a_i`, `m̂` (continuous, bounded, Lipschitz in `y`),
the coefficients may be replaced by their boundary values (`isW01pZero_bdryVal`). Where the
straightening turns the oblique vector into the normal one, `a_0 = 1` and `a_{j+1} = 0` on
`{y_0 = 0}`, and the result is the Robin condition `W̊(D_0 w + m̂(t, 0, y′) w − g ∘ Ψ̃)`
(`isW01pZero_straight_bdry`).

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems).
- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **The Robin condition after straightening.** `Φ` a `C^{1,1}` family preserving the sign
of `y_0`, `u ∈ W^{1,2}_p(Q_T)` (`T` finite) with `W̊(h − g)` on `Q_T`; global coefficients
`a_i`, `m̂` (continuous, `|·| ≤ K`, `L`-Lipschitz in `y`) with
`Σ_i a_i D_i(u ∘ Ψ̃) + m̂ (u ∘ Ψ̃) = h ∘ Ψ̃` on `Q_T`; and at every point of `Q_T` either the
boundary values are `a_0 = 1`, `a_{j+1} = 0`, or `u ∘ Ψ̃` and its gradient vanish there. Then
`W̊(D_0(u ∘ Ψ̃) + m̂(t, 0, y′)(u ∘ Ψ̃) − g ∘ Ψ̃)` on `Q_T`. -/
theorem isW01pZero_straight_bdry {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : ℝ)
    {Φ Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {KΦ LΦ : ℝ≥0}
    {MΦ HΦ : ℝ} (hfam : IsC11Family Φ DΦ Φt KΦ LΦ MΦ HΦ) (hΦk : ∀ t x, 0 < Φ t x 0 ↔ 0 < x 0)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) u ut ux uxx)
    {h g : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl 0 (T : WithBot ℝ)) fun z => h z - g z)
    {a : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {mh : ℝ × (Fin (n + 1) → ℝ) → ℝ} {K L : ℝ}
    (hac : ∀ i, Continuous (a i)) (haK : ∀ i z, |a i z| ≤ K)
    (haL : ∀ i t (x y : Fin (n + 1) → ℝ), |a i (t, x) - a i (t, y)| ≤ L * ‖x - y‖)
    (hmc : Continuous mh) (hmK : ∀ z, |mh z| ≤ K)
    (hmL : ∀ t (x y : Fin (n + 1) → ℝ), |mh (t, x) - mh (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    (hid : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ),
      ∑ i, (a i z : ℂ) * chainDXT ux Φ DΦ i z + (mh z : ℂ) * u (timeMap Φ z) = h (timeMap Φ z))
    (hbd : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ),
      (bdryVal 0 (a 0) z = 1 ∧ ∀ j : Fin n, bdryVal 0 (a j.succ) z = 0) ∨
        (u (timeMap Φ z) = 0 ∧ ∀ i, chainDXT ux Φ DΦ i z = 0)) :
    IsW01pZero p (neumannCyl 0 (T : WithBot ℝ)) fun z =>
      chainDXT ux Φ DΦ 0 z + (bdryVal 0 mh z : ℂ) * u (timeMap Φ z) - g (timeMap Φ z) := by
  have h1 := IsW01pZero.comp_timeMap_neumannCyl hp1 hp hB hfam hΦk
  have hw := IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hu hfam hΦk
  have h2 : IsW01pZero p (neumannCyl 0 (T : WithBot ℝ)) fun z =>
      ∑ i, (a i z : ℂ) * chainDXT ux Φ DΦ i z + (mh z : ℂ) * u (timeMap Φ z) -
        g (timeMap Φ z) := by
    refine h1.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
    rw [hid z hz]
  have h3 := isW01pZero_bdryVal hp1 hp 0 T hw hac haK haL hmc hmK hmL hL0 h2
  refine h3.congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
  rcases hbd z hz with ⟨h0, hj⟩ | ⟨hu0, hux0⟩
  · rw [Fin.sum_univ_succ, h0]
    simp [hj]
  · simp [hu0, hux0]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The boundary coefficients after a time-dependent change of variables

Boundary piece of the bounded-domain assembly, straightening step, coefficients. Let `Φ` be a
time-dependent `C^{1,1}` family (`IsC11Family Φ DΦ Φt K L M H`) and `Ψ̃(t, y) = (t, Φ(t, y))`.
A first-order expression `Σ_k c_k D_k w` with a vector coefficient `c` becomes, for
`v = w ∘ Ψ̃`, `Σ_i a_i D_i v` with

`a(t, y) = D_xΦ(t, y)⁻¹ c(t, Φ(t, y))`   (`pullCoeff`, `sum_pullCoeff_mul_chainDXT`).

If `c` is bounded by `K_c` and `L_c`-Lipschitz in `y`, then `|a_i| ≤ L K_c` and `a_i` is
`(L L_c M + L² K K_c)`-Lipschitz in `y`; `a_i` is continuous if `c` is
(`abs_pullCoeff_le`, `abs_pullCoeff_sub_le`, `continuous_pullCoeff`). Where
`D_xΦ(t, y) e_0 = c(t, Φ(t, y))`, `a = e_0` (`pullCoeff_eq_single`).

For the straightening map `Φ̃ = straightenGlob` of the boundary coefficients `V¹`, `V′` and the
normal vector `c = (1 + V¹(t, y′), V′(t, y′))` (`normalVec`), `Φ̃` fixes the boundary points of
the cylinder `|t − t₀| ≤ τ`, `|y − (0, y₀)| < r` and `D_xΦ̃ e_0 = c` there
(`straightenGlob_bdry_fix`, `straightenGlobD_bdry_single`), so the normalised boundary condition
`W̊((1 + V¹) D_0 w + Σ_j V′_j D_{j+1} w + m w − g)` becomes the Robin condition
`W̊(D_0 v + m(t, y′) v − g ∘ Ψ̃)` for `v = w ∘ Ψ̃` supported in the cylinder
(`isW01pZero_straightenGlob_bdry`).

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

section Generic

variable {d : ℕ}

/-- The pulled-back coefficient `a(t, y) = D_xΦ(t, y)⁻¹ c(t, Φ(t, y))`, component `i`. -/
noncomputable def pullCoeff (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (c : ℝ × (Fin d → ℝ) → Fin d → ℝ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  (DΦ z.1 z.2).inverse (c (timeMap Φ z)) i

variable {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
  {c : ℝ × (Fin d → ℝ) → Fin d → ℝ}

theorem inverse_deriv_eq (h : IsC11Family Φ DΦ Φt K L M H) (t : ℝ)
    (x : Fin d → ℝ) :
    (DΦ t x).inverse = ((h.derivEquiv t x).symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := by
  rw [← h.coe_derivEquiv, ContinuousLinearMap.inverse_equiv]

theorem deriv_inverse_apply (h : IsC11Family Φ DΦ Φt K L M H) (t : ℝ)
    (x w : Fin d → ℝ) : DΦ t x ((DΦ t x).inverse w) = w := by
  rw [inverse_deriv_eq h]
  conv_lhs => rw [← h.coe_derivEquiv]
  exact (h.derivEquiv t x).apply_symm_apply w

theorem inverse_deriv_apply (h : IsC11Family Φ DΦ Φt K L M H) (t : ℝ)
    (x w : Fin d → ℝ) : (DΦ t x).inverse (DΦ t x w) = w := by
  rw [inverse_deriv_eq h]
  conv_lhs => rw [← h.coe_derivEquiv]
  exact (h.derivEquiv t x).symm_apply_apply w

theorem norm_inverse_deriv_le (h : IsC11Family Φ DΦ Φt K L M H) (t : ℝ)
    (x : Fin d → ℝ) : ‖(DΦ t x).inverse‖ ≤ L := by
  rw [inverse_deriv_eq h]; exact h.norm_derivEquiv_symm_le t x

theorem norm_inverse_deriv_sub_le (h : IsC11Family Φ DΦ Φt K L M H) (t t' : ℝ)
    (x x' : Fin d → ℝ) :
    ‖(DΦ t x).inverse - (DΦ t' x').inverse‖ ≤ L * ‖DΦ t' x' - DΦ t x‖ * L := by
  rw [inverse_deriv_eq h, inverse_deriv_eq h]
  refine (norm_symm_sub_symm_le _ _).trans ?_
  rw [h.coe_derivEquiv, h.coe_derivEquiv]
  have h1 := h.norm_derivEquiv_symm_le t x
  have h2 := h.norm_derivEquiv_symm_le t' x'
  gcongr

theorem continuous_inverse_deriv (h : IsC11Family Φ DΦ Φt K L M H) :
    Continuous fun z : ℝ × (Fin d → ℝ) => (DΦ z.1 z.2).inverse := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun z : ℝ × (Fin d → ℝ) => (L : ℝ) * ‖DΦ z₀.1 z₀.2 - DΦ z.1 z.2‖ * L)
      (𝓝 z₀) (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (h.continuous_deriv.tendsto z₀)
    have h2 : Tendsto (fun z : ℝ × (Fin d → ℝ) => ‖DΦ z₀.1 z₀.2 - DΦ z.1 z.2‖) (𝓝 z₀)
        (𝓝 0) := by
      simpa only [norm_sub_rev] using h1
    simpa using (h2.const_mul (L : ℝ)).mul_const (L : ℝ)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun z => norm_inverse_deriv_sub_le h z.1 z₀.1 z.2 z₀.2) hb

theorem abs_apply_le_norm (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i

/-- `|a_i| ≤ L K_c`. -/
theorem abs_pullCoeff_le (h : IsC11Family Φ DΦ Φt K L M H) {Kc : ℝ}
    (hc : ∀ z, ‖c z‖ ≤ Kc) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    |pullCoeff Φ DΦ c i z| ≤ L * Kc := by
  refine (abs_apply_le_norm _ i).trans ?_
  refine ((DΦ z.1 z.2).inverse.le_opNorm _).trans ?_
  exact mul_le_mul (norm_inverse_deriv_le h _ _) (hc _) (norm_nonneg _) L.coe_nonneg

/-- `a_i(t, ·)` is `(L L_c M + L² K K_c)`-Lipschitz. -/
theorem abs_pullCoeff_sub_le (h : IsC11Family Φ DΦ Φt K L M H) {Kc Lc : ℝ}
    (hc : ∀ z, ‖c z‖ ≤ Kc) (hLc : 0 ≤ Lc)
    (hcL : ∀ t (x y : Fin d → ℝ), ‖c (t, x) - c (t, y)‖ ≤ Lc * ‖x - y‖) (i : Fin d) (t : ℝ)
    (x y : Fin d → ℝ) :
    |pullCoeff Φ DΦ c i (t, x) - pullCoeff Φ DΦ c i (t, y)| ≤
      (L * Lc * M + L * K * L * Kc) * ‖x - y‖ := by
  have hKc : 0 ≤ Kc := (norm_nonneg _).trans (hc (t, x))
  have hM := h.M_nonneg
  set A := (DΦ t x).inverse
  set B := (DΦ t y).inverse
  set c₁ := c (timeMap Φ (t, x))
  set c₂ := c (timeMap Φ (t, y))
  have e : A c₁ - B c₂ = A (c₁ - c₂) + (A - B) c₂ := by
    simp [map_sub]
  have h1 : ‖A (c₁ - c₂)‖ ≤ L * (Lc * (M * ‖x - y‖)) := by
    refine (A.le_opNorm _).trans (mul_le_mul (norm_inverse_deriv_le h _ _) ?_ (norm_nonneg _)
      L.coe_nonneg)
    refine (hcL t _ _).trans (mul_le_mul_of_nonneg_left (h.norm_sub_le t x y) hLc)
  have h2 : ‖(A - B) c₂‖ ≤ L * (K * ‖x - y‖) * L * Kc := by
    refine ((A - B).le_opNorm _).trans (mul_le_mul ?_ (hc _) (norm_nonneg _) (by positivity))
    refine (norm_inverse_deriv_sub_le h t t x y).trans ?_
    have h3 := (h.lipschitz_deriv t).dist_le_mul y x
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev y x] at h3
    gcongr
  refine (abs_apply_le_norm (A c₁ - B c₂) i).trans ?_
  rw [e]
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_nonneg (x - y)]

/-- `a_i` is continuous if `c` is. -/
theorem continuous_pullCoeff (h : IsC11Family Φ DΦ Φt K L M H) (hcc : Continuous c)
    (i : Fin d) : Continuous (pullCoeff Φ DΦ c i) :=
  (continuous_apply i).comp
    ((continuous_inverse_deriv h).clm_apply (hcc.comp h.continuous_timeMap))

/-- `Σ_i a_i D_i(w ∘ Ψ̃) = Σ_k c_k (D_k w) ∘ Ψ̃`. -/
theorem sum_pullCoeff_mul_chainDXT (h : IsC11Family Φ DΦ Φt K L M H)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    ∑ i, (pullCoeff Φ DΦ c i z : ℂ) * chainDXT ux Φ DΦ i z =
      ∑ k, (c (timeMap Φ z) k : ℂ) * ux k (timeMap Φ z) := by
  set a : Fin d → ℝ := (DΦ z.1 z.2).inverse (c (timeMap Φ z))
  have key : ∀ k, ∑ i, a i * DΦ z.1 z.2 (Pi.single i 1) k = c (timeMap Φ z) k := by
    intro k
    have ha : a = ∑ i, a i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hD := deriv_inverse_apply h z.1 z.2 (c (timeMap Φ z))
    rw [← hD]
    change _ = DΦ z.1 z.2 a k
    conv_rhs => rw [ha]
    simp [map_sum, map_smul, Finset.sum_apply]
  simp only [pullCoeff, chainDXT, dPhiT, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← key k]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Where `D_xΦ e_0 = c ∘ Ψ̃`, the pulled-back coefficient is `e_0`. -/
theorem pullCoeff_eq_single (h : IsC11Family Φ DΦ Φt K L M H) {k : Fin d}
    {z : ℝ × (Fin d → ℝ)} (hz : DΦ z.1 z.2 (Pi.single k 1) = c (timeMap Φ z)) (i : Fin d) :
    pullCoeff Φ DΦ c i z = (Pi.single k (1 : ℝ) : Fin d → ℝ) i := by
  rw [pullCoeff, ← hz, inverse_deriv_apply h]

end Generic

section Straighten

variable {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- The normal vector `(1 + V¹(t, y′), V′(t, y′))` in `Fin (n + 1)` coordinates,
`y′ = (y_1, …, y_n)`. -/
noncomputable def normalVec (V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (z : ℝ × (Fin (n + 1) → ℝ)) :
    Fin (n + 1) → ℝ :=
  (finToProd n).symm ((1, 0) + (V1 (z.1, (finToProd n z.2).2),
    toEuc fun j => V' j (z.1, (finToProd n z.2).2)))

theorem normalVec_zero (z : ℝ × (Fin (n + 1) → ℝ)) :
    normalVec V1 V' z 0 = 1 + V1 (z.1, WithLp.toLp 2 (Fin.tail z.2)) := by
  simp [normalVec, finToProd]

theorem normalVec_succ (z : ℝ × (Fin (n + 1) → ℝ)) (j : Fin n) :
    normalVec V1 V' z j.succ = V' j (z.1, WithLp.toLp 2 (Fin.tail z.2)) := by
  simp [normalVec, finToProd, toEuc]

theorem norm_normalVec_le {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (z : ℝ × (Fin (n + 1) → ℝ)) :
    ‖normalVec V1 V' z‖ ≤ 1 + K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hV.abs_le 0)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [normalVec_zero]
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hV.abs_le (z.1,
      WithLp.toLp 2 (Fin.tail z.2))])
  · rw [normalVec_succ]
    linarith [(hV' j).abs_le (z.1, WithLp.toLp 2 (Fin.tail z.2))]

theorem norm_tail_toLp_sub_le (x y : Fin (n + 1) → ℝ) :
    ‖WithLp.toLp 2 (Fin.tail x) - WithLp.toLp 2 (Fin.tail y)‖ ≤ eucC n * ‖x - y‖ := by
  have h := dist_toLp_le (Fin.tail x) (Fin.tail y)
  rw [dist_eq_norm, dist_eq_norm] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (eucC n).coe_nonneg)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  simpa [Fin.tail] using norm_le_pi_norm (x - y) j.succ

/-- `c = normalVec` is `L √n`-Lipschitz in `y` (sup norm on `Fin (n + 1) → ℝ`). -/
theorem norm_normalVec_sub_le {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hL : 0 ≤ L) (t : ℝ)
    (x y : Fin (n + 1) → ℝ) :
    ‖normalVec V1 V' (t, x) - normalVec V1 V' (t, y)‖ ≤ L * eucC n * ‖x - y‖ := by
  have hT := norm_tail_toLp_sub_le x y
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [normalVec_zero, normalVec_zero, add_sub_add_left_eq_sub, mul_assoc]
    exact (hV.lip _ _ _).trans (mul_le_mul_of_nonneg_left hT hL)
  · rw [normalVec_succ, normalVec_succ, mul_assoc]
    exact ((hV' j).lip _ _ _).trans (mul_le_mul_of_nonneg_left hT hL)

theorem continuous_normalVec {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) :
    Continuous (normalVec V1 V') := by
  have h1 : Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => (z.1, (finToProd n z.2).2) :=
    continuous_fst.prodMk ((finToProd n).continuous.comp continuous_snd).snd
  unfold normalVec
  refine (finToProd n).symm.continuous.comp (continuous_const.add ?_)
  refine ((hV.continuous hθ).comp h1).prodMk (continuous_toEuc.comp ?_)
  exact continuous_pi fun j => ((hV' j).continuous hθ).comp h1

theorem finToProd_single_zero : finToProd n (Pi.single 0 1) = (1, 0) := by
  ext <;> simp [finToProd, Fin.tail]

/-- The straightening map fixes the boundary points of its cylinder. -/
theorem straightenGlob_bdry_fix {r τ t₀ : ℝ} (hr : 0 < r) (y₀ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : |t - t₀| ≤ τ) {x : Fin (n + 1) → ℝ} (hx : dist x (finBdry y₀) ≤ r)
    (hx0 : x 0 = 0) : straightenGlob ψ V1 V' r τ t₀ y₀ t x = x := by
  rw [straightenGlob_eq hr y₀ ht hx, straightenFin]
  have e : finToProd n x = (0, (finToProd n x).2) := Prod.ext hx0 rfl
  rw [e, straighten_zero_fst, ← e, ContinuousLinearEquiv.symm_apply_apply]

/-- At the boundary points of the cylinder, `D_xΦ̃ e_0 = (1 + V¹, V′)`. -/
theorem straightenGlobD_bdry_single {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {r τ t₀ : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : |t - t₀| ≤ τ) {x : Fin (n + 1) → ℝ}
    (hx : dist x (finBdry y₀) < r) (hx0 : x 0 = 0) :
    straightenGlobD ψ V1 V' r τ t₀ y₀ t x (Pi.single 0 1) = normalVec V1 V' (t, x) := by
  rw [straightenGlobD_eq hr y₀ ht hx, straightenFinD]
  have e : finToProd n x = (0, (finToProd n x).2) := Prod.ext hx0 rfl
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [e, straightenD_boundary hV hV' hθ hψ hψc hψ1, finToProd_single_zero, boundaryJac_apply,
    normalVec]
  simp

/-- **The normalised boundary condition after straightening.** Let `Φ̃ = straightenGlob` (a
`C^{1,1}` family preserving the sign of `y_0`) for boundary coefficients `V¹`, `V′`, and let
`m` be a boundary coefficient. If `u ∈ W^{1,2}_p(Q_T)` satisfies
`W̊((1 + V¹(t, y′)) D_0 u + Σ_j V′_j(t, y′) D_{j+1} u + m(t, y′) u − g)` and `u ∘ Ψ̃`, with the
gradient of `u` at `Ψ̃ z`, vanishes at the points `z` whose boundary projection lies outside
the cylinder `|t − t₀| ≤ τ`, `|y − (0, y₀)| < r`, then
`W̊(D_0(u ∘ Ψ̃) + m(t, y′)(u ∘ Ψ̃) − g ∘ Ψ̃)`. -/
theorem isW01pZero_straightenGlob_bdry {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {r τ t₀ : ℝ}
    (hr : 0 < r) (y₀ : EuclideanSpace ℝ (Fin n)) {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {KΦ LΦ : ℝ≥0} {MΦ HΦ : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
      Φt KΦ LΦ MΦ HΦ)
    (hΦk : ∀ t x, 0 < straightenGlob ψ V1 V' r τ t₀ y₀ t x 0 ↔ 0 < x 0)
    {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {Km Lm Hm : ℝ} (hm : IsBoundaryCoeff θ Km Lm Hm m)
    (hLm : 0 ≤ Lm) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (T : ℝ)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) u ut ux uxx)
    {g : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl 0 (T : WithBot ℝ)) fun z =>
      ((1 + V1 (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℝ) : ℂ) * ux 0 z +
        ∑ j : Fin n, (V' j (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * ux j.succ z +
        (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * u z - g z)
    (hsupp : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ),
      ¬(|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₀) < r) →
        u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) = 0 ∧
          ∀ k, ux k (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) = 0) :
    IsW01pZero p (neumannCyl 0 (T : WithBot ℝ)) fun z =>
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
  have hfix : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ),
      (|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₀) < r) →
        Φ z.1 (Function.update z.2 0 0) = Function.update z.2 0 0 := fun z _ hin =>
    straightenGlob_bdry_fix hr y₀ hin.1 hin.2.le (by simp)
  have H := isW01pZero_straight_bdry hp1 hp T hfam hΦk hu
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

end Straighten

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Principal coefficients under a change of variables: size, oscillation, ellipticity

Boundary piece of the bounded-domain assembly, freezing step. Under a change of the space
variables with Jacobian entries `P i k = D_iΦ^k` the principal coefficients transform by the
congruence `ã^{kl} = Σ_{ij} a^{ij} P_{ik} P_{jl}` (`congrR`; `transA` and `invA` are its complex
forms, `transA_ofReal`, `invA_ofReal`). For matrices with `|a^{ij}| ≤ K_A` and `|P_{ik}| ≤ M`:

* `|ã^{kl}| ≤ d² K_A M²` (`abs_congrR_le`);
* the oscillation: if `|a − A| ≤ ε_a` and `|P − P₀| ≤ ε_P` entrywise, `|A| ≤ K_A`,
  `|P|, |P₀| ≤ M`, then `|ã − Ã| ≤ d² (ε_a M² + 2 K_A M ε_P)` (`abs_congrR_sub_le`);
* the congruence of a symmetric `κ`-elliptic matrix by `P` with `ℓ |ξ|² ≤ |Pξ|²` is `κ′`-elliptic
  for every `0 < κ′ ≤ κℓ` with `κ′ d² M² ≤ κ` (`isCh4Coeff_congrR`);
* congruence by an inverse undoes the congruence (`congrR_congrR_of_inv`).

The oscillation of the straightened principal coefficients on a box of radius `r` thus follows
from the modulus of continuity of `a` and of the Jacobians on the box.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.2 (the transformed operator under a change of variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Finset ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- The congruence `ã^{kl} = Σ_{ij} a^{ij} P_{ik} P_{jl}` of a real matrix. -/
def congrR (A : Fin d → Fin d → ℝ) (P : Fin d → Fin d → ℝ) (k l : Fin d) : ℝ :=
  ∑ i, ∑ j, A i j * (P i k * P j l)

theorem transA_ofReal (A : Fin d → Fin d → ℝ) (P : Fin d → Fin d → ℝ) (k l : Fin d) :
    ChangeOfVariables.transA (fun i j => (A i j : ℂ)) P k l = (congrR A P k l : ℂ) := by
  simp [ChangeOfVariables.transA, congrR]

theorem invA_ofReal (A : Fin d → Fin d → ℝ) (R : Fin d → Fin d → ℝ) (k l : Fin d) :
    Flatten.invA (fun i j => (A i j : ℂ)) R k l = (congrR A R k l : ℂ) := by
  simp [Flatten.invA, congrR]

theorem sum_sum_le_card_sq {f : Fin d → Fin d → ℝ} {c : ℝ} (h : ∀ i j, f i j ≤ c) :
    ∑ i, ∑ j, f i j ≤ (d : ℝ) * d * c := by
  calc ∑ i, ∑ j, f i j ≤ ∑ _i : Fin d, ∑ _j : Fin d, c :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = (d : ℝ) * d * c := by simp [sum_const, card_univ, Fintype.card_fin]; ring

theorem abs_sum_sum_le {f : Fin d → Fin d → ℝ} {c : ℝ} (h : ∀ i j, |f i j| ≤ c) :
    |∑ i, ∑ j, f i j| ≤ (d : ℝ) * d * c :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans
    (sum_sum_le_card_sq h))

/-- **Size of the congruence.** -/
theorem abs_congrR_le {A P : Fin d → Fin d → ℝ} {KA M : ℝ} (hA : ∀ i j, |A i j| ≤ KA)
    (hM : 0 ≤ M) (hP : ∀ i k, |P i k| ≤ M) (k l : Fin d) :
    |congrR A P k l| ≤ (d : ℝ) * d * (KA * M ^ 2) := by
  refine abs_sum_sum_le fun i j => ?_
  rw [abs_mul, abs_mul, sq]
  have hKA : 0 ≤ KA := (abs_nonneg _).trans (hA i j)
  gcongr
  · exact hA i j
  · exact hP i k
  · exact hP j l

/-- **Oscillation of the congruence.** -/
theorem abs_congrR_sub_le {a A P P₀ : Fin d → Fin d → ℝ} {εa εP KA M : ℝ}
    (ha : ∀ i j, |a i j - A i j| ≤ εa) (hA : ∀ i j, |A i j| ≤ KA) (hM : 0 ≤ M)
    (hP : ∀ i k, |P i k| ≤ M) (hP₀ : ∀ i k, |P₀ i k| ≤ M) (hPP : ∀ i k, |P i k - P₀ i k| ≤ εP)
    (k l : Fin d) :
    |congrR a P k l - congrR A P₀ k l| ≤ (d : ℝ) * d * (εa * M ^ 2 + 2 * KA * M * εP) := by
  rw [congrR, congrR, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine abs_sum_sum_le fun i j => ?_
  have e : a i j * (P i k * P j l) - A i j * (P₀ i k * P₀ j l) =
      (a i j - A i j) * (P i k * P j l) + A i j * ((P i k - P₀ i k) * P j l) +
        A i j * (P₀ i k * (P j l - P₀ j l)) := by ring
  rw [e]
  have hKA : 0 ≤ KA := (abs_nonneg _).trans (hA i j)
  have hεP : 0 ≤ εP := (abs_nonneg _).trans (hPP i k)
  have h1 : |(a i j - A i j) * (P i k * P j l)| ≤ εa * M ^ 2 := by
    rw [abs_mul, abs_mul, sq]
    gcongr
    · exact (abs_nonneg _).trans (ha i j)
    · exact ha i j
    · exact hP i k
    · exact hP j l
  have h2 : |A i j * ((P i k - P₀ i k) * P j l)| ≤ KA * M * εP := by
    rw [abs_mul, abs_mul]
    calc |A i j| * (|P i k - P₀ i k| * |P j l|) ≤ KA * (εP * M) := by
          gcongr
          · exact hA i j
          · exact hPP i k
          · exact hP j l
      _ = KA * M * εP := by ring
  have h3 : |A i j * (P₀ i k * (P j l - P₀ j l))| ≤ KA * M * εP := by
    rw [abs_mul, abs_mul]
    calc |A i j| * (|P₀ i k| * |P j l - P₀ j l|) ≤ KA * (M * εP) := by
          gcongr
          · exact hA i j
          · exact hP₀ i k
          · exact hPP j l
      _ = KA * M * εP := by ring
  calc _ ≤ |(a i j - A i j) * (P i k * P j l)| + |A i j * ((P i k - P₀ i k) * P j l)| +
        |A i j * (P₀ i k * (P j l - P₀ j l))| := abs_add_three _ _ _
    _ ≤ εa * M ^ 2 + KA * M * εP + KA * M * εP := by gcongr
    _ = εa * M ^ 2 + 2 * KA * M * εP := by ring

theorem sum4_swap {M : Type*} [AddCommMonoid M] (f : Fin d → Fin d → Fin d → Fin d → M) :
    ∑ k, ∑ l, ∑ i, ∑ j, f k l i j = ∑ i, ∑ j, ∑ k, ∑ l, f k l i j :=
  calc ∑ k, ∑ l, ∑ i, ∑ j, f k l i j = ∑ k, ∑ i, ∑ l, ∑ j, f k l i j :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f k l i j :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f k l i j := sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, f k l i j := sum_congr rfl fun _ _ => sum_comm

/-- The quadratic form of the congruence is the quadratic form of `A` at `η = P ξ`,
`η_i = Σ_k P_{ik} ξ_k`. -/
theorem congrR_quad (A P : Fin d → Fin d → ℝ) (ξ : Fin d → ℝ) :
    ∑ k, ∑ l, congrR A P k l * ξ k * ξ l =
      ∑ i, ∑ j, A i j * (∑ k, P i k * ξ k) * (∑ l, P j l * ξ l) := by
  simp only [congrR, sum_mul]
  rw [sum4_swap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem congrR_symm {A : Fin d → Fin d → ℝ} (hA : ∀ i j, A i j = A j i)
    (P : Fin d → Fin d → ℝ) (k l : Fin d) : congrR A P k l = congrR A P l k := by
  simp only [congrR]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hA]
  ring

/-- `(Σ_k P_{ik} ξ_k)² ≤ d M² |ξ|²`, summed over `i`: `|Pξ|² ≤ d² M² |ξ|²`. -/
theorem sum_sq_mulVec_le {P : Fin d → Fin d → ℝ} {M : ℝ} (hP : ∀ i k, |P i k| ≤ M)
    (ξ : Fin d → ℝ) :
    ∑ i, (∑ k, P i k * ξ k) ^ 2 ≤ (d : ℝ) * d * M ^ 2 * ∑ k, ξ k ^ 2 := by
  have h1 : ∀ i, (∑ k, P i k * ξ k) ^ 2 ≤ (d : ℝ) * M ^ 2 * ∑ k, ξ k ^ 2 := fun i => by
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun k _ => sq_nonneg _))
    calc ∑ k, P i k ^ 2 ≤ ∑ _k : Fin d, M ^ 2 := sum_le_sum fun k _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hP i k) 2
      _ = (d : ℝ) * M ^ 2 := by simp
  calc ∑ i, (∑ k, P i k * ξ k) ^ 2 ≤ ∑ _i : Fin d, (d : ℝ) * M ^ 2 * ∑ k, ξ k ^ 2 :=
        sum_le_sum fun i _ => h1 i
    _ = (d : ℝ) * d * M ^ 2 * ∑ k, ξ k ^ 2 := by simp; ring

/-- **Ellipticity of the congruence** (constant matrix). -/
theorem isCh4Coeff_congrR {κ : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsCh4Coeff κ fun _ => A) {P : Fin d → Fin d → ℝ} {M ℓ : ℝ}
    (hP : ∀ i k, |P i k| ≤ M)
    (hℓ : ∀ ξ : Fin d → ℝ, ℓ * ∑ k, ξ k ^ 2 ≤ ∑ i, (∑ k, P i k * ξ k) ^ 2)
    (hκ : 0 < κ) {κ' : ℝ} (hκ' : 0 < κ') (h1 : κ' ≤ κ * ℓ) (h2 : κ' * ((d : ℝ) * d * M ^ 2) ≤ κ) :
    IsCh4Coeff κ' fun _ => Matrix.of (congrR (fun i j => A i j) P) := by
  obtain ⟨-, hsymm, hell⟩ := hA
  refine ⟨fun i j => aemeasurable_const, fun _ i j => congrR_symm (hsymm 0) P i j,
    fun _ ξ => ?_⟩
  simp only [Matrix.of_apply]
  rw [congrR_quad]
  set η : Fin d → ℝ := fun i => ∑ k, P i k * ξ k
  have hq := hell 0 η
  have hη : ∑ i, ∑ j, A i j * η i * η j =
      ∑ i, ∑ j, A i j * (∑ k, P i k * ξ k) * (∑ l, P j l * ξ l) := rfl
  rw [← hη]
  have hs : 0 ≤ ∑ k, ξ k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have hup := sum_sq_mulVec_le hP ξ
  refine ⟨?_, ?_⟩
  · calc κ' * ∑ k, ξ k ^ 2 ≤ κ * ℓ * ∑ k, ξ k ^ 2 := by gcongr
      _ = κ * (ℓ * ∑ k, ξ k ^ 2) := by ring
      _ ≤ κ * ∑ i, η i ^ 2 := by gcongr; exact hℓ ξ
      _ ≤ _ := hq.1
  · refine hq.2.trans ?_
    have hk : κ⁻¹ * ((d : ℝ) * d * M ^ 2) ≤ κ'⁻¹ := by
      rw [inv_mul_le_iff₀ hκ]
      calc (d : ℝ) * d * M ^ 2 = κ'⁻¹ * (κ' * ((d : ℝ) * d * M ^ 2)) := by
            field_simp
        _ ≤ κ'⁻¹ * κ := by gcongr
        _ = κ * κ'⁻¹ := by ring
    calc κ⁻¹ * ∑ i, η i ^ 2 ≤ κ⁻¹ * ((d : ℝ) * d * M ^ 2 * ∑ k, ξ k ^ 2) := by gcongr
      _ = κ⁻¹ * ((d : ℝ) * d * M ^ 2) * ∑ k, ξ k ^ 2 := by ring
      _ ≤ κ'⁻¹ * ∑ k, ξ k ^ 2 := by gcongr

/-- **Congruence by an inverse.** If `Σ_i R_{mi} P_{ik} = δ_{mk}`, then the congruence by `P`
of the congruence by `R` is the identity: `congrR (congrR A R) P = A`. -/
theorem congrR_congrR_of_inv {R P : Fin d → Fin d → ℝ}
    (hRP : ∀ m k, ∑ i, R m i * P i k = if m = k then 1 else 0) (A : Fin d → Fin d → ℝ)
    (k l : Fin d) : congrR (congrR A R) P k l = A k l := by
  have e : congrR (congrR A R) P k l =
      ∑ m, ∑ q, A m q * ((∑ i, R m i * P i k) * (∑ j, R q j * P j l)) := by
    simp only [congrR, sum_mul]
    rw [sum4_swap]
    refine sum_congr rfl fun m _ => sum_congr rfl fun q _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  simp [hRP]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Pulling the operator back through a `C^{1,1}` change of variables

Boundary piece of the bounded-domain assembly. For `v = u ∘ Ψ`, `Ψ(t, x) = (t, Φ(t, x))`, the
operator `L u = u_t + a^{ij} D_{ij} u + b^i D_i u + c u − λ u` becomes
`L̃ v = v_t + ã^{kl} D_{kl} v + b̃^k D_k v + c̃ v − λ v` with the coefficients solved from the
transformation rules of `eLpNorm_chain_operator_le`:
`ã = Rᵀ (a ∘ Ψ) R` with `R_{mi} = ((D_xΦ)⁻¹ e_m)_i` (`pullA`; `R P = I` for
`P_{ik} = (D_xΦ e_i)_k = dPhiT`, `sum_invJacT_mul_dPhiT`), `b̃` solved from `transBT` (`pullB`) and
`c̃ = c ∘ Ψ`. Then `‖L̃ v‖_{L_p(Q_T)} ≤ L^{d/p} ‖L u‖_{L_p(Q_T)}` for sign-preserving `Φ`
(`eLpNorm_pull_operator_le`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ} {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

/-- `R_{mi}(t, x) = ((D_xΦ(t, x))⁻¹ e_m)_i`: the inverse of the transposed Jacobian `dPhiT`. -/
noncomputable def invJacT (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (m i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  (DΦ z.1 z.2).inverse (Pi.single m 1) i

theorem sum_invJacT_mul_dPhiT (h : IsC11Family Φ DΦ Φt K L M H) (z : ℝ × (Fin d → ℝ))
    (m k : Fin d) :
    ∑ i, invJacT DΦ m i z * dPhiT DΦ i k z = if m = k then 1 else 0 := by
  set w := (DΦ z.1 z.2).inverse (Pi.single m 1)
  have hw : DΦ z.1 z.2 w = Pi.single m 1 := deriv_inverse_apply h z.1 z.2 _
  have e1 : w = ∑ i, w i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hk := congrArg (fun v => v k) hw
  rw [e1, map_sum] at hk
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
  simp only [invJacT, dPhiT]
  rw [hk]
  simp [Pi.single_apply, eq_comm]

/-- The pulled-back leading coefficients `ã = Rᵀ (a ∘ Ψ) R`. -/
noncomputable def pullA (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (z : ℝ × (Fin d → ℝ))
    (k l : Fin d) : ℝ :=
  congrR (fun i j => A i j (timeMap Φ z)) (fun m i => invJacT DΦ m i z) k l

theorem pullA_transA (h : IsC11Family Φ DΦ Φt K L M H)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) (k l : Fin d) :
    ((A k l (timeMap Φ z) : ℝ) : ℂ) =
      transA (fun i j => (pullA A Φ DΦ z i j : ℂ)) (fun i k => dPhiT DΦ i k z) k l := by
  have := congrR_congrR_of_inv (R := fun m i => invJacT DΦ m i z)
    (P := fun i k => dPhiT DΦ i k z) (sum_invJacT_mul_dPhiT h z)
    (fun i j => A i j (timeMap Φ z)) k l
  rw [transA_ofReal]
  exact_mod_cast this.symm

/-- The pulled-back first-order coefficients, solved from `transBT`. -/
noncomputable def pullB (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (B : Fin d → ℝ × (Fin d → ℝ) → ℝ) (Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (z : ℝ × (Fin d → ℝ))
    (i : Fin d) : ℝ :=
  ∑ k, (B k (timeMap Φ z) - Φt z.1 z.2 k -
    ∑ p, ∑ q, pullA A Φ DΦ z p q * d2PhiT DΦ p q k z) * invJacT DΦ k i z

theorem pullB_transBT (h : IsC11Family Φ DΦ Φt K L M H)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (B : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (z : ℝ × (Fin d → ℝ)) (k : Fin d) :
    ((B k (timeMap Φ z) : ℝ) : ℂ) =
      transBT (fun i j => (pullA A Φ DΦ z i j : ℂ)) (fun i => (pullB A B Φ Φt DΦ z i : ℂ))
        (fun i k => dPhiT DΦ i k z) (fun i j k => d2PhiT DΦ i j k z) (Φt z.1 z.2) k := by
  set w : Fin d → ℝ := fun k => B k (timeMap Φ z) - Φt z.1 z.2 k -
    ∑ p, ∑ q, pullA A Φ DΦ z p q * d2PhiT DΦ p q k z with hw
  have key : ∑ i, pullB A B Φ Φt DΦ z i * dPhiT DΦ i k z = w k := by
    simp only [pullB, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_invJacT_mul_dPhiT h]
    simp [hw]
  have hreal : B k (timeMap Φ z) = Φt z.1 z.2 k +
      (∑ i, pullB A B Φ Φt DΦ z i * dPhiT DΦ i k z +
        ∑ i, ∑ j, pullA A Φ DΦ z i j * d2PhiT DΦ i j k z) := by
    rw [key, hw]
    ring
  simp only [transBT, transB]
  exact_mod_cast hreal

/-- **The pulled-back operator.** For a sign-preserving `C^{1,1}` family `Φ` and real
coefficients `a, b, c`, the operator of `v = u ∘ Ψ` with the coefficients `pullA`, `pullB`,
`c ∘ Ψ` satisfies `‖L̃ v‖_{L_p(Q_T)} ≤ L^{d/p} ‖L u‖_{L_p(Q_T)}`, `Q_T = {t > T, x_k > 0}`. -/
theorem eLpNorm_pull_operator_le (h : IsC11Family Φ DΦ Φt K L M H) {k : Fin d}
    (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) (T : WithBot ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (B : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (C : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hm : AEStronglyMeasurable (fun y => ut y + ∑ i, ∑ j, (A i j y : ℂ) * uxx i j y +
      ∑ i, (B i y : ℂ) * ux i y + (C y : ℂ) * u y - (lam : ℂ) * u y)
      (volume.restrict (neumannCyl k T))) :
    eLpNorm (fun z => chainDTT ut ux Φ Φt z +
        ∑ i, ∑ j, (pullA A Φ DΦ z i j : ℂ) * chainDXXT ux uxx Φ DΦ i j z +
        ∑ i, (pullB A B Φ Φt DΦ z i : ℂ) * chainDXT ux Φ DΦ i z +
        (C (timeMap Φ z) : ℂ) * u (timeMap Φ z) - (lam : ℂ) * u (timeMap Φ z)) p
        (volume.restrict (neumannCyl k T)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        eLpNorm (fun y => ut y + ∑ i, ∑ j, (A i j y : ℂ) * uxx i j y +
          ∑ i, (B i y : ℂ) * ux i y + (C y : ℂ) * u y - (lam : ℂ) * u y) p
          (volume.restrict (neumannCyl k T)) := by
  have e2 : (fun y => ut y + ∑ i, ∑ j, (A i j y : ℂ) * uxx i j y +
      ∑ i, (B i y : ℂ) * ux i y + (C y : ℂ) * u y - (lam : ℂ) * u y) =
      genOp (fun i j y => (A i j y : ℂ)) (fun i y => (B i y : ℂ))
        (fun y => (C y : ℂ) - lam) u ut ux uxx := funext fun y => by
    simp only [genOp]; ring
  have e1 : (fun z => chainDTT ut ux Φ Φt z +
      ∑ i, ∑ j, (pullA A Φ DΦ z i j : ℂ) * chainDXXT ux uxx Φ DΦ i j z +
      ∑ i, (pullB A B Φ Φt DΦ z i : ℂ) * chainDXT ux Φ DΦ i z +
      (C (timeMap Φ z) : ℂ) * u (timeMap Φ z) - (lam : ℂ) * u (timeMap Φ z)) =
      genOp (fun i j z => (pullA A Φ DΦ z i j : ℂ)) (fun i z => (pullB A B Φ Φt DΦ z i : ℂ))
        (fun z => (C (timeMap Φ z) : ℂ) - lam) (fun z => u (timeMap Φ z))
        (chainDTT ut ux Φ Φt) (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) :=
    funext fun z => by simp only [genOp]; ring
  rw [e2] at hm ⊢
  rw [e1]
  have hgen := eLpNorm_chain_operator_le h (measurableSet_neumannCyl k T) hp
    (A := fun i j y => (A i j y : ℂ)) (B := fun i y => (B i y : ℂ))
    (C := fun y => (C y : ℂ) - lam) (a := fun i j z => (pullA A Φ DΦ z i j : ℂ))
    (b := fun i z => (pullB A B Φ Φt DΦ z i : ℂ)) (c := fun z => (C (timeMap Φ z) : ℂ) - lam)
    (fun z k l => pullA_transA h A z k l) (fun z k => pullB_transBT h A B z k)
    (fun z => rfl) hm
  rwa [preimage_timeMap_neumannCyl hΦk] at hgen

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Oscillation of the pulled-back coefficients

Boundary piece of the bounded-domain assembly, freezing step. Let `Φ̃ = straightenGlob` be the
global straightening map anchored at `(t₀, y₀)` and `A₀ = D_xΦ̃(t₀, (0, y₀))` its frozen
Jacobian. Then, uniformly in the anchor,
`‖D_xΦ̃(t, x) − A₀‖ ≤ C (‖x − (0, y₀)‖ + |t − t₀|^θ)` on the cylinder
`|t − t₀| ≤ τ`, `|x − (0, y₀)| < r` (`norm_straightenGlobD_sub_le`): the spatial Lipschitz bound
of `D_xΦ` near the boundary together with the time Hölder bound of the boundary Jacobian
`I + V(t, y) e₁ᵀ`.

For any sign-preserving `C^{1,1}` family `Φ` with antilipschitz constant `L`, the inverse
transposed Jacobian `R = invJacT` is bounded by `L` and moves by at most
`L² ‖D_xΦ(z) − D_xΦ(z′)‖` (`abs_invJacT_le`, `abs_invJacT_sub_le`). Hence the pulled-back
leading coefficients `ã = Rᵀ (a ∘ Ψ) R` (`pullA`) satisfy
`|ã(z) − Rᵀ(z₀) A₀ R(z₀)| ≤ d² (ε_a L² + 2 K_A L³ ε_J)` when `|a ∘ Ψ(z) − A₀| ≤ ε_a`,
`|A₀| ≤ K_A` and `‖D_xΦ(z) − D_xΦ(z₀)‖ ≤ ε_J` (`abs_pullA_sub_le`), and the solved first-order
coefficients `b̃` (`pullB`) are bounded (`abs_pullB_le`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (freezing the coefficients after flattening).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

section Straight

variable {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}

/-- **Oscillation of `D_xΦ̃` around the anchor, uniformly in the anchor.** On the cylinder
`|t − t₀| ≤ τ`, `|x − (0, y₀)| < r ≤ 1/3`:
`‖D_xΦ̃(t, x) − A₀‖ ≤ C (‖x − (0, y₀)‖ + |t − t₀|^θ)`, with `C` independent of `r, τ, t₀, y₀`. -/
theorem norm_straightenGlobD_sub_le (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r τ t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
      (x : Fin (n + 1) → ℝ), 0 < r → r ≤ 1 / 3 → |t - t₀| ≤ τ → dist x (finBdry y₀) < r →
      ‖straightenGlobD ψ V1 V' r τ t₀ y₀ t x - straightenA ψ V1 V' t₀ y₀‖ ≤
        C * (‖x - finBdry y₀‖ + |t - t₀| ^ θ) := by
  have hθ0 : 0 < θ := by linarith
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨C₁, hC₁, hlip⟩ := exists_lip_straightenClD hV hV' hθ hH hL hψ hψc
  have hI := finToProdInvNorm_nonneg (n := n)
  have hE := finToProdNorm_nonneg (n := n)
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  set Cb := finToProdInvNorm n * ((1 + toEucNorm n) * H) * finToProdNorm n with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨C₁ + Cb, add_nonneg hC₁ hCb0, fun r τ t₀ y₀ t x hr hr3 ht hx => ?_⟩
  set x₀ := finBdry y₀
  have hx0 : |x 0| ≤ 1 := (abs_zero_le_of_mem_ball hx).le.trans (by linarith)
  have hx₀0 : |x₀ 0| ≤ 1 := by simp [x₀, finBdry_zero]
  rw [straightenGlobD_eq hr y₀ ht hx]
  -- spatial part at the fixed time `t`
  have e1 : ∀ w, straightenFinD ψ V1 V' t w = straightenClD ψ V1 V' t 0 t w := fun w => by
    rw [straightenClD, tclamp_of_mem ⟨by linarith, by linarith⟩]
  have h1 : ‖straightenFinD ψ V1 V' t x - straightenFinD ψ V1 V' t x₀‖ ≤ C₁ * ‖x - x₀‖ := by
    rw [e1, e1]; exact hlip t 0 t x x₀ hx0 hx₀0
  -- time part at the boundary point
  set s := |t - t₀|
  have hs : 0 ≤ s := abs_nonneg _
  have e2 : straightenFinD ψ V1 V' t x₀ = straightenClD ψ V1 V' t₀ s t x₀ := by
    rw [straightenClD, tclamp_of_mem ⟨by linarith [neg_abs_le (t - t₀)],
      by linarith [le_abs_self (t - t₀)]⟩]
  have e3 : straightenA ψ V1 V' t₀ y₀ = straightenClD ψ V1 V' t₀ s t₀ x₀ := by
    rw [straightenClD, tclamp_of_mem ⟨by linarith, by linarith⟩, straightenA]
  have h2 : ‖straightenFinD ψ V1 V' t x₀ - straightenA ψ V1 V' t₀ y₀‖ ≤ Cb * s ^ θ := by
    rw [e2, e3]
    refine (norm_straightenClD_sub_boundary_le hV hV' hθ0 hH hψ' hψc hψ1 hs y₀ t).trans
      (le_of_eq ?_)
    rw [hCb]; ring
  have hn : 0 ≤ ‖x - x₀‖ := norm_nonneg _
  have hsθ : 0 ≤ s ^ θ := Real.rpow_nonneg hs _
  calc ‖straightenFinD ψ V1 V' t x - straightenA ψ V1 V' t₀ y₀‖
      ≤ ‖straightenFinD ψ V1 V' t x - straightenFinD ψ V1 V' t x₀‖ +
        ‖straightenFinD ψ V1 V' t x₀ - straightenA ψ V1 V' t₀ y₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁ * ‖x - x₀‖ + Cb * s ^ θ := add_le_add h1 h2
    _ ≤ (C₁ + Cb) * (‖x - x₀‖ + s ^ θ) := by nlinarith

/-- The anchor value: `D_xΦ̃(t₀, (0, y₀)) = A₀`. -/
theorem straightenGlobD_anchor {r τ t₀ : ℝ} (hr : 0 < r) (hτ : 0 ≤ τ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    straightenGlobD ψ V1 V' r τ t₀ y₀ t₀ (finBdry y₀) = straightenA ψ V1 V' t₀ y₀ := by
  rw [straightenGlobD_eq hr y₀ (by simpa using hτ) (by simpa using hr), straightenA]

end Straight

section Pull

variable {d : ℕ} {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

theorem norm_single_one_le (m : Fin d) : ‖(Pi.single m (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rcases eq_or_ne i m with rfl | h
    · simp
    · simp [h]

/-- `|R_{mi}| ≤ L`. -/
theorem abs_invJacT_le (h : IsC11Family Φ DΦ Φt K L M H) (m i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : |invJacT DΦ m i z| ≤ L := by
  have h1 := norm_le_pi_norm ((DΦ z.1 z.2).inverse (Pi.single m 1)) i
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (((DΦ z.1 z.2).inverse.le_opNorm _).trans ?_)
  calc ‖(DΦ z.1 z.2).inverse‖ * ‖(Pi.single m (1 : ℝ) : Fin d → ℝ)‖ ≤ (L : ℝ) * 1 :=
        mul_le_mul (norm_inverse_deriv_le h _ _) (norm_single_one_le m) (norm_nonneg _)
          L.coe_nonneg
    _ = L := mul_one _

/-- `|R_{mi}(z) − R_{mi}(z′)| ≤ L² ‖D_xΦ(z′) − D_xΦ(z)‖`. -/
theorem abs_invJacT_sub_le (h : IsC11Family Φ DΦ Φt K L M H) (m i : Fin d)
    (z z' : ℝ × (Fin d → ℝ)) :
    |invJacT DΦ m i z - invJacT DΦ m i z'| ≤
      (L : ℝ) * ‖DΦ z'.1 z'.2 - DΦ z.1 z.2‖ * L := by
  have e : invJacT DΦ m i z - invJacT DΦ m i z' =
      ((DΦ z.1 z.2).inverse - (DΦ z'.1 z'.2).inverse) (Pi.single m 1) i := by
    simp [invJacT]
  rw [e]
  have h1 := norm_le_pi_norm
    (((DΦ z.1 z.2).inverse - (DΦ z'.1 z'.2).inverse) (Pi.single m 1)) i
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  have h2 := norm_inverse_deriv_sub_le h z.1 z'.1 z.2 z'.2
  calc _ ≤ (L : ℝ) * ‖DΦ z'.1 z'.2 - DΦ z.1 z.2‖ * L * 1 :=
        mul_le_mul h2 (norm_single_one_le m) (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

/-- **Oscillation of the pulled-back leading coefficients.** If `|a ∘ Ψ(z) − A₀| ≤ ε_a`,
`|A₀| ≤ K_A` and `‖D_xΦ(z) − D_xΦ(z₀)‖ ≤ ε_J`, then
`|ã(z) − Rᵀ(z₀) A₀ R(z₀)| ≤ d² (ε_a L² + 2 K_A L (L² ε_J))`. -/
theorem abs_pullA_sub_le (h : IsC11Family Φ DΦ Φt K L M H)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (A₀ : Fin d → Fin d → ℝ) {εa εJ KA : ℝ}
    (z z₀ : ℝ × (Fin d → ℝ)) (ha : ∀ i j, |A i j (timeMap Φ z) - A₀ i j| ≤ εa)
    (hA₀ : ∀ i j, |A₀ i j| ≤ KA) (hJ : ‖DΦ z.1 z.2 - DΦ z₀.1 z₀.2‖ ≤ εJ) (k l : Fin d) :
    |pullA A Φ DΦ z k l - congrR A₀ (fun m i => invJacT DΦ m i z₀) k l| ≤
      (d : ℝ) * d * (εa * (L : ℝ) ^ 2 + 2 * KA * L * ((L : ℝ) * εJ * L)) := by
  refine abs_congrR_sub_le ha hA₀ L.coe_nonneg (fun m i => abs_invJacT_le h m i z)
    (fun m i => abs_invJacT_le h m i z₀) (fun m i => ?_) k l
  refine (abs_invJacT_sub_le h m i z z₀).trans ?_
  rw [norm_sub_rev] at hJ
  gcongr

/-- `|ã| ≤ d² K_A L²` when `|a ∘ Ψ| ≤ K_A`. -/
theorem abs_pullA_le (h : IsC11Family Φ DΦ Φt K L M H)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) {KA : ℝ} (z : ℝ × (Fin d → ℝ))
    (hA : ∀ i j, |A i j (timeMap Φ z)| ≤ KA) (k l : Fin d) :
    |pullA A Φ DΦ z k l| ≤ (d : ℝ) * d * (KA * (L : ℝ) ^ 2) :=
  abs_congrR_le hA L.coe_nonneg (fun m i => abs_invJacT_le h m i z) k l

/-- **Bound of the pulled-back first-order coefficients.** With `|b ∘ Ψ| ≤ K_B`,
`|a ∘ Ψ| ≤ K_A` and `|D²Φ| ≤ K₂` (entrywise, at `z`):
`|b̃_i(z)| ≤ d (K_B + H + d² (d² K_A L²) K₂) L`. -/
theorem abs_pullB_le (h : IsC11Family Φ DΦ Φt K L M H)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (B : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    {KA KB K₂ : ℝ} (z : ℝ × (Fin d → ℝ)) (hA : ∀ i j, |A i j (timeMap Φ z)| ≤ KA)
    (hB : ∀ k, |B k (timeMap Φ z)| ≤ KB) (hK₂ : ∀ p q k, |d2PhiT DΦ p q k z| ≤ K₂)
    (i : Fin d) :
    |pullB A B Φ Φt DΦ z i| ≤
      (d : ℝ) * ((KB + H + (d : ℝ) * d * ((d : ℝ) * d * (KA * (L : ℝ) ^ 2) * K₂)) * L) := by
  have hPA := abs_pullA_le h A z hA
  have hterm : ∀ k, |(B k (timeMap Φ z) - Φt z.1 z.2 k -
      ∑ p, ∑ q, pullA A Φ DΦ z p q * d2PhiT DΦ p q k z) * invJacT DΦ k i z| ≤
      (KB + H + (d : ℝ) * d * ((d : ℝ) * d * (KA * (L : ℝ) ^ 2) * K₂)) * L := by
    intro k
    have hK2 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ k k k)
    have hKA : 0 ≤ KA := (abs_nonneg _).trans (hA k k)
    rw [abs_mul]
    refine mul_le_mul ?_ (abs_invJacT_le h k i z) (abs_nonneg _) ?_
    · have hΦt : |Φt z.1 z.2 k| ≤ H := by
        have := norm_le_pi_norm (Φt z.1 z.2) k
        rw [Real.norm_eq_abs] at this
        exact this.trans (h.norm_time_le _ _)
      have hS : |∑ p, ∑ q, pullA A Φ DΦ z p q * d2PhiT DΦ p q k z| ≤
          (d : ℝ) * d * ((d : ℝ) * d * (KA * (L : ℝ) ^ 2) * K₂) := by
        refine abs_sum_sum_le fun p q => ?_
        rw [abs_mul]
        exact mul_le_mul (hPA p q) (hK₂ p q k) (abs_nonneg _) (by positivity)
      calc _ ≤ |B k (timeMap Φ z)| + |Φt z.1 z.2 k| +
            |∑ p, ∑ q, pullA A Φ DΦ z p q * d2PhiT DΦ p q k z| := by
            refine (abs_sub _ _).trans ?_
            gcongr
            exact abs_sub _ _
        _ ≤ _ := by gcongr; exact hB k
    · have := h.H_nonneg
      have := (abs_nonneg _).trans (hB k)
      positivity
  calc |pullB A B Φ Φt DΦ z i| ≤ ∑ k, |(B k (timeMap Φ z) - Φt z.1 z.2 k -
        ∑ p, ∑ q, pullA A Φ DΦ z p q * d2PhiT DΦ p q k z) * invJacT DΦ k i z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, (KB + H + (d : ℝ) * d * ((d : ℝ) * d * (KA * (L : ℝ) ^ 2) * K₂)) * L :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = _ := by simp

end Pull

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Oscillation of the twice transported leading coefficients

Boundary piece of the bounded-domain assembly, freezing step. The leading coefficients are
transported twice (flattening, then straightening), `ã = pullA (pullA a Φ₁) Φ₂`. This section
collects the pieces of the oscillation bound `|ã − Ã₀| ≤ ε(r)` on a small box:

* `abs_d2PhiT_le`: for a `C^{1,1}` family with `K`-Lipschitz `D_xΦ`, the second derivatives
  satisfy `|D_p D_q Φ^k| ≤ K` everywhere (at points of non-differentiability the Fréchet
  derivative is `0`); `abs_pullB_le_of_family` is `abs_pullB_le` with this bound;
* `abs_pullA_pullA_sub_le`: `abs_pullA_sub_le` applied twice, with the frozen matrix
  `congrR (congrR A₀ R₁) R₂`;
* `exists_modulus_of_uniformContinuousOn`, `abs_comp_sub_le_of_modulus`: a common modulus of
  continuity of the entries of a uniformly continuous matrix on a set `S`, and its composition
  with a Lipschitz map.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

section Family

variable {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

/-- **Second derivatives of a `C^{1,1}` family**: `|D_p D_q Φ^k| ≤ K` at every point. -/
theorem abs_d2PhiT_le (h : IsC11Family Φ DΦ Φt K L M H) (p q k : Fin d)
    (z : ℝ × (Fin d → ℝ)) : |d2PhiT DΦ p q k z| ≤ K := by
  have h1 : ‖fderiv ℝ (DΦ z.1) z.2‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ (h.lipschitz_deriv z.1)
  have h2 := norm_le_pi_norm (fderiv ℝ (DΦ z.1) z.2 (Pi.single q 1) (Pi.single p 1)) k
  rw [Real.norm_eq_abs] at h2
  refine h2.trans (((fderiv ℝ (DΦ z.1) z.2 (Pi.single q 1)).le_opNorm _).trans ?_)
  calc ‖fderiv ℝ (DΦ z.1) z.2 (Pi.single q 1)‖ * ‖(Pi.single p (1 : ℝ) : Fin d → ℝ)‖
      ≤ (‖fderiv ℝ (DΦ z.1) z.2‖ * ‖(Pi.single q (1 : ℝ) : Fin d → ℝ)‖) * 1 :=
        mul_le_mul ((fderiv ℝ (DΦ z.1) z.2).le_opNorm _) (norm_single_one_le p)
          (norm_nonneg _) (by positivity)
    _ ≤ (K * 1) * 1 := by
        gcongr
        exact norm_single_one_le q
    _ = K := by ring

/-- `|b̃| ≤ d (K_B + H + d² (d² K_A L²) K) L` for a `C^{1,1}` family (`abs_pullB_le` with the
second-derivative bound `abs_d2PhiT_le`). -/
theorem abs_pullB_le_of_family (h : IsC11Family Φ DΦ Φt K L M H)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (B : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    {KA KB : ℝ} (z : ℝ × (Fin d → ℝ)) (hA : ∀ i j, |A i j (timeMap Φ z)| ≤ KA)
    (hB : ∀ k, |B k (timeMap Φ z)| ≤ KB) (i : Fin d) :
    |pullB A B Φ Φt DΦ z i| ≤
      (d : ℝ) * ((KB + H + (d : ℝ) * d * ((d : ℝ) * d * (KA * (L : ℝ) ^ 2) * K)) * L) :=
  abs_pullB_le h A B z hA hB (fun p q k => abs_d2PhiT_le h p q k z) i

end Family

section Compose

variable {Φ₁ Φ₁t Φ₂ Φ₂t : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ₁ DΦ₂ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₁ L₁ K₂ L₂ : ℝ≥0}
  {M₁ H₁ M₂ H₂ : ℝ}

/-- **Oscillation of the twice transported matrix.** With `ã = pullA (pullA A Φ₁) Φ₂`, the
frozen matrix `Ã₀ = congrR (congrR A₀ R₁(z₁)) R₂(z₀)`, `|A ∘ Ψ₁ ∘ Ψ₂ − A₀| ≤ ε_a` at `z`,
`‖DΦ₁(Ψ₂ z) − DΦ₁(z₁)‖ ≤ ε₁` and `‖DΦ₂(z) − DΦ₂(z₀)‖ ≤ ε₂`:
`|ã(z) − Ã₀| ≤ d² (d² (ε_a L₁² + 2 K_A L₁ (L₁ ε₁ L₁)) L₂² + 2 (d² K_A L₁²) L₂ (L₂ ε₂ L₂))`. -/
theorem abs_pullA_pullA_sub_le (h₁ : IsC11Family Φ₁ DΦ₁ Φ₁t K₁ L₁ M₁ H₁)
    (h₂ : IsC11Family Φ₂ DΦ₂ Φ₂t K₂ L₂ M₂ H₂)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (A₀ : Fin d → Fin d → ℝ) {εa ε₁ ε₂ KA : ℝ}
    (z z₀ z₁ : ℝ × (Fin d → ℝ))
    (ha : ∀ i j, |A i j (timeMap Φ₁ (timeMap Φ₂ z)) - A₀ i j| ≤ εa)
    (hA₀ : ∀ i j, |A₀ i j| ≤ KA)
    (hJ₁ : ‖DΦ₁ (timeMap Φ₂ z).1 (timeMap Φ₂ z).2 - DΦ₁ z₁.1 z₁.2‖ ≤ ε₁)
    (hJ₂ : ‖DΦ₂ z.1 z.2 - DΦ₂ z₀.1 z₀.2‖ ≤ ε₂) (k l : Fin d) :
    |pullA (fun i j w => pullA A Φ₁ DΦ₁ w i j) Φ₂ DΦ₂ z k l -
        congrR (congrR A₀ (fun m i => invJacT DΦ₁ m i z₁)) (fun m i => invJacT DΦ₂ m i z₀) k l| ≤
      (d : ℝ) * d * (((d : ℝ) * d * (εa * (L₁ : ℝ) ^ 2 + 2 * KA * L₁ * ((L₁ : ℝ) * ε₁ * L₁))) *
        (L₂ : ℝ) ^ 2 + 2 * ((d : ℝ) * d * (KA * (L₁ : ℝ) ^ 2)) * L₂ * ((L₂ : ℝ) * ε₂ * L₂)) := by
  have hinner : ∀ i j, |pullA A Φ₁ DΦ₁ (timeMap Φ₂ z) i j -
      congrR A₀ (fun m i => invJacT DΦ₁ m i z₁) i j| ≤
      (d : ℝ) * d * (εa * (L₁ : ℝ) ^ 2 + 2 * KA * L₁ * ((L₁ : ℝ) * ε₁ * L₁)) :=
    fun i j => abs_pullA_sub_le h₁ A A₀ (timeMap Φ₂ z) z₁ ha hA₀ hJ₁ i j
  have hA₀' : ∀ i j, |congrR A₀ (fun m i => invJacT DΦ₁ m i z₁) i j| ≤
      (d : ℝ) * d * (KA * (L₁ : ℝ) ^ 2) :=
    fun i j => abs_congrR_le hA₀ L₁.coe_nonneg (fun m i => abs_invJacT_le h₁ m i z₁) i j
  exact abs_pullA_sub_le h₂ (fun i j w => pullA A Φ₁ DΦ₁ w i j) _ z z₀ hinner hA₀' hJ₂ k l

end Compose

section Modulus

variable {X : Type*} [PseudoMetricSpace X]

/-- **A common modulus for the entries of a uniformly continuous matrix on `S`.** -/
theorem exists_modulus_of_uniformContinuousOn {a : X → Matrix (Fin d) (Fin d) ℝ} {S : Set X}
    (ha : ∀ i j, UniformContinuousOn (fun z => a z i j) S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ S, ∀ z' ∈ S, dist z z' < δ → ∀ i j, |a z i j - a z' i j| ≤ ε := by
  have h : ∀ i j, ∃ δ > 0, ∀ z ∈ S, ∀ z' ∈ S, dist z z' < δ → |a z i j - a z' i j| < ε :=
    fun i j => by
      obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 (ha i j) ε hε
      exact ⟨δ, hδ, fun z hz z' hz' hzz => by
        have := H z hz z' hz' hzz
        rwa [Real.dist_eq] at this⟩
  choose δ hδ H using h
  classical
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, one_pos, fun z _ z' _ _ i => i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
      ⟨(⟨0, Nat.pos_of_ne_zero hd⟩, ⟨0, Nat.pos_of_ne_zero hd⟩), Finset.mem_univ _⟩
    set δ₀ := Finset.univ.inf' hne fun q : Fin d × Fin d => δ q.1 q.2
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hne).2 fun q _ => hδ q.1 q.2
    refine ⟨δ₀, hδ₀, fun z hz z' hz' hzz i j => (H i j z hz z' hz' (hzz.trans_le ?_)).le⟩
    exact Finset.inf'_le (fun q : Fin d × Fin d => δ q.1 q.2) (Finset.mem_univ (i, j))

/-- **Composition of the modulus with a Lipschitz map.** If `dist (G w) (G w′) ≤ Λ dist w w′`
(`Λ ≥ 0`) and `G w, G w′ ∈ S`, then `dist w w′ < δ / (Λ + 1)` gives `|a(G w) − a(G w′)| ≤ ε`. -/
theorem abs_comp_sub_le_of_modulus {Y : Type*} [PseudoMetricSpace Y]
    {a : X → Matrix (Fin d) (Fin d) ℝ} {S : Set X} {ε δ : ℝ}
    (H : ∀ z ∈ S, ∀ z' ∈ S, dist z z' < δ → ∀ i j, |a z i j - a z' i j| ≤ ε)
    {G : Y → X} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hG : ∀ w w', dist (G w) (G w') ≤ Λ * dist w w')
    {w w' : Y} (hw : G w ∈ S) (hw' : G w' ∈ S) (hdist : dist w w' < δ / (Λ + 1)) (i j : Fin d) :
    |a (G w) i j - a (G w') i j| ≤ ε := by
  refine H _ hw _ hw' ?_ i j
  have hΛ1 : 0 < Λ + 1 := by linarith
  have hd0 := dist_nonneg (x := w) (y := w')
  have h1 : (Λ + 1) * dist w w' < δ := by rwa [lt_div_iff₀ hΛ1, mul_comm] at hdist
  calc dist (G w) (G w') ≤ Λ * dist w w' := hG w w'
    _ ≤ (Λ + 1) * dist w w' := by nlinarith
    _ < δ := h1

end Modulus

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
