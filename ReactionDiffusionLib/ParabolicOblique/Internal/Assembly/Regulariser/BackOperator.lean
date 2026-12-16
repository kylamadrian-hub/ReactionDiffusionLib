/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.TransportFreezing
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.OperatorPullback
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.Gauge
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.BoundaryCoeffRegularity
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.PushForwardCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.InteriorEstimate
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.ChartCover
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LpComp
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.TimeMap
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.TransformedEquation
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Oblique
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.TransportAux
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.InverseFamily
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The operator identity of the back-transport

The gauge commutator with variable coefficients, the operator identity of the back-transport
(straightened and spatial parts), and the coefficients of the back-transport of a chart.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The gauge commutator of the full operator with variable coefficients
* The operator identity of the back-transport, straightened part
* The operator identity of the back-transport, spatial part
* Measurability and bounds of the flattened coefficients
* Composition with the forward chart map in `L_p`
* The one-box body from a back-transport with an error identity
* The coefficients of the back-transport of one boundary chart

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## The gauge commutator of the full operator with variable coefficients

For the operator `Lw = w_t + Σ_ij a_ij D_ij w + Σ_i b_i D_i w + c w − λ w` with measurable
coefficients (`|a_ij| ≤ K_a`, `|b_i| ≤ K_b` almost everywhere) and `V = v f` with its Leibniz
derivatives,
`L V − f L v = v (f_t + Σ_ij a_ij D_ij f + Σ_i b_i D_i f) + Σ_ij a_ij (D_i v D_j f + D_j v D_i f)`
(`obliqueOpL_mul_sub_eq`). Hence, for `|f_t|, |D_i f|, |D_ij f| ≤ B₁` and `λ ≥ 1`,
`‖L V − f L v‖_p ≤ (B₁ (1 + d² K_a + d K_b) + 2 d K_a B₁) λ^{−1/2} ‖v‖_{W,λ}`
(`eLpNorm_obliqueOpL_mul_sub_le`). This extends `eLpNorm_frozenOp_mul_le` (constant matrix, no
first-order term) to the variable coefficients of the flat operator; it is the gauge commutator
of the back-transport of a boundary lattice piece.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter ReactionDiffusionLib.Krylov
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Multiplication by a real function bounded almost everywhere. -/
theorem eLpNorm_mul_ofReal_le_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {g : α → ℂ} {c : α → ℝ} {A : ℝ} (hA : 0 ≤ A) (hg : AEStronglyMeasurable g μ)
    (hcm : AEStronglyMeasurable c μ) (hc : ∀ᵐ z ∂μ, |c z| ≤ A) :
    eLpNorm (fun z => g z * (c z : ℂ)) p μ ≤ ENNReal.ofReal A * eLpNorm g p μ := by
  have hm : AEStronglyMeasurable (fun z => g z * (c z : ℂ)) μ :=
    hg.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hcm)
  calc eLpNorm (fun z => g z * (c z : ℂ)) p μ ≤ eLpNorm ((A : ℂ) • g) p μ := by
        refine eLpNorm_mono_ae hm (hc.mono fun z hz => ?_)
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA, mul_comm]
        exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = ENNReal.ofReal A * eLpNorm g p μ := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hA]

/-- **The commutator identity.** `L(v f) − f L v` for the Leibniz derivatives of `v f`. -/
theorem obliqueOpL_mul_sub_eq (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (v vt : ℝ × (Fin d → ℝ) → ℂ) (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (f ft : ℝ × (Fin d → ℝ) → ℝ)
    (fx : Fin d → ℝ × (Fin d → ℝ) → ℝ) (fxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (z : ℝ × (Fin d → ℝ)) :
    obliqueOpL a b c lam (fun z => v z * (f z : ℂ)) (fun z => vt z * (f z : ℂ) + v z * (ft z : ℂ))
        (fun i z => vx i z * (f z : ℂ) + v z * (fx i z : ℂ))
        (fun i j z => vxx i j z * (f z : ℂ) + vx i z * (fx j z : ℂ) + vx j z * (fx i z : ℂ) +
          v z * (fxx i j z : ℂ)) z - (f z : ℂ) * obliqueOpL a b c lam v vt vx vxx z =
      v z * ((ft z + ∑ i, ∑ j, a z i j * fxx i j z + ∑ i, b i z * fx i z : ℝ) : ℂ) +
        ∑ i, ∑ j, (vx i z * ((a z i j * fx j z : ℝ) : ℂ) +
          vx j z * ((a z i j * fx i z : ℝ) : ℂ)) := by
  have e1 : ∑ i, ∑ j, (a z i j : ℂ) * (vxx i j z * (f z : ℂ) + vx i z * (fx j z : ℂ) +
        vx j z * (fx i z : ℂ) + v z * (fxx i j z : ℂ)) =
      (∑ i, ∑ j, (a z i j : ℂ) * vxx i j z) * (f z : ℂ) +
        v z * ∑ i, ∑ j, ((a z i j * fxx i j z : ℝ) : ℂ) +
        ∑ i, ∑ j, (vx i z * ((a z i j * fx j z : ℝ) : ℂ) +
          vx j z * ((a z i j * fx i z : ℝ) : ℂ)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have e2 : ∑ i, (b i z : ℂ) * (vx i z * (f z : ℂ) + v z * (fx i z : ℂ)) =
      (∑ i, (b i z : ℂ) * vx i z) * (f z : ℂ) + v z * ∑ i, ((b i z * fx i z : ℝ) : ℂ) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  simp only [obliqueOpL]
  rw [e1, e2]
  push_cast
  ring

/-- **The gauge commutator with variable coefficients.** With `|a_ij| ≤ K_a`, `|b_i| ≤ K_b`
a.e. on `Ω` (measurable), `|f_t|, |D_i f|, |D_ij f| ≤ B₁` (measurable) and `λ ≥ 1`:
`‖L(v f) − f L v‖_p ≤ (B₁ (1 + d² K_a + d K_b) + 2 d K_a B₁) λ^{−1/2} ‖v‖_{W,λ}`. -/
theorem eLpNorm_obliqueOpL_mul_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    {lam Ka Kb B₁ : ℝ} (hlam : 1 ≤ lam) (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) (hB₁ : 0 ≤ B₁)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (c : ℝ × (Fin d → ℝ) → ℝ)
    (ham : ∀ i j, AEStronglyMeasurable (fun z => a z i j) (volume.restrict Ω))
    (hbm : ∀ i, AEStronglyMeasurable (b i) (volume.restrict Ω))
    (ha : ∀ᵐ z ∂(volume.restrict Ω), ∀ i j, |a z i j| ≤ Ka)
    (hb : ∀ᵐ z ∂(volume.restrict Ω), ∀ i, |b i z| ≤ Kb)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : AEStronglyMeasurable v (volume.restrict Ω))
    (hvx : ∀ i, AEStronglyMeasurable (vx i) (volume.restrict Ω))
    {f ft : ℝ × (Fin d → ℝ) → ℝ} {fx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {fxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hft : Measurable ft) (hfx : ∀ i, Measurable (fx i)) (hfxx : ∀ i j, Measurable (fxx i j))
    (bft : ∀ z, |ft z| ≤ B₁) (bfx : ∀ i z, |fx i z| ≤ B₁) (bfxx : ∀ i j z, |fxx i j z| ≤ B₁) :
    eLpNorm (fun z => obliqueOpL a b c lam (fun z => v z * (f z : ℂ))
        (fun z => vt z * (f z : ℂ) + v z * (ft z : ℂ))
        (fun i z => vx i z * (f z : ℂ) + v z * (fx i z : ℂ))
        (fun i j z => vxx i j z * (f z : ℂ) + vx i z * (fx j z : ℂ) + vx j z * (fx i z : ℂ) +
          v z * (fxx i j z : ℂ)) z - (f z : ℂ) * obliqueOpL a b c lam v vt vx vxx z) p
        (volume.restrict Ω) ≤
      ENNReal.ofReal ((B₁ + d * d * Ka * B₁ + d * Kb * B₁ + 2 * d * Ka * B₁) *
        (Real.sqrt lam)⁻¹) * wNormLam p Ω lam v vt vx vxx := by
  set μ := volume.restrict Ω
  set g1 : ℝ × (Fin d → ℝ) → ℝ := fun z =>
    ft z + ∑ i, ∑ j, a z i j * fxx i j z + ∑ i, b i z * fx i z
  set X : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i j z =>
    vx i z * ((a z i j * fx j z : ℝ) : ℂ) + vx j z * ((a z i j * fx i z : ℝ) : ℂ)
  have hpt : (fun z => obliqueOpL a b c lam (fun z => v z * (f z : ℂ))
        (fun z => vt z * (f z : ℂ) + v z * (ft z : ℂ))
        (fun i z => vx i z * (f z : ℂ) + v z * (fx i z : ℂ))
        (fun i j z => vxx i j z * (f z : ℂ) + vx i z * (fx j z : ℂ) + vx j z * (fx i z : ℂ) +
          v z * (fxx i j z : ℂ)) z - (f z : ℂ) * obliqueOpL a b c lam v vt vx vxx z) =
      (fun z => v z * (g1 z : ℂ)) + ∑ i, ∑ j, X i j := by
    funext z
    rw [obliqueOpL_mul_sub_eq]
    simp only [Pi.add_apply, Finset.sum_apply, X, g1]
  -- the scalar coefficient
  have hg1m : AEStronglyMeasurable g1 μ := by
    refine (hft.aestronglyMeasurable.add ?_).add ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          (ham i j).mul (hfxx i j).aestronglyMeasurable
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hbm i).mul (hfx i).aestronglyMeasurable
  have hg1 : ∀ᵐ z ∂μ, |g1 z| ≤ B₁ + d * d * Ka * B₁ + d * Kb * B₁ := by
    filter_upwards [ha, hb] with z haz hbz
    have h1 := abs_add_sum_sum_le (A := a z) haz (bft z) (fun i j => bfxx i j z)
    have h2 : |∑ i, b i z * fx i z| ≤ d * Kb * B₁ := by
      calc |∑ i, b i z * fx i z| ≤ ∑ _i : Fin d, Kb * B₁ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (hbz i) (bfx i z) (abs_nonneg _) hKb
        _ = d * Kb * B₁ := by simp; ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have h2 := eLpNorm_mul_ofReal_le_ae (p := p) (by positivity) hv hg1m hg1
  -- the cross terms
  have hX : ∀ i j, eLpNorm (X i j) p μ ≤ ENNReal.ofReal (Ka * B₁) * eLpNorm (vx i) p μ +
      ENNReal.ofReal (Ka * B₁) * eLpNorm (vx j) p μ := by
    intro i j
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
    · refine eLpNorm_mul_ofReal_le_ae (by positivity) (hvx i)
        ((ham i j).mul (hfx j).aestronglyMeasurable) (ha.mono fun z hz => ?_)
      rw [abs_mul]
      exact mul_le_mul (hz i j) (bfx j z) (abs_nonneg _) hKa
    · refine eLpNorm_mul_ofReal_le_ae (by positivity) (hvx j)
        ((ham i j).mul (hfx i).aestronglyMeasurable) (ha.mono fun z hz => ?_)
      rw [abs_mul]
      exact mul_le_mul (hz i j) (bfx i z) (abs_nonneg _) hKa
  set S := ∑ i, eLpNorm (vx i) p μ
  have hXs : eLpNorm (∑ i, ∑ j, X i j) p μ ≤ ENNReal.ofReal (2 * d * Ka * B₁) * S := by
    refine (eLpNorm_sum_le hp).trans ?_
    refine (Finset.sum_le_sum fun i _ => (eLpNorm_sum_le hp).trans
      (Finset.sum_le_sum fun j _ => hX i j)).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, S]
    have e : ENNReal.ofReal (2 * d * Ka * B₁) = 2 * d * ENNReal.ofReal (Ka * B₁) := by
      rw [show (2 * d * Ka * B₁ : ℝ) = ((2 * d : ℕ) : ℝ) * (Ka * B₁) by push_cast; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      push_cast
      ring
    rw [e]
    ring
  -- absorption into `‖v‖_{W,λ}`
  have hsq1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hsq0 : 0 < Real.sqrt lam := zero_lt_one.trans_le hsq1
  have hW1 : ENNReal.ofReal lam * eLpNorm v p μ ≤ wNormLam p Ω lam v vt vx vxx := by
    unfold wNormLam; exact le_add_self
  have hW2 : ENNReal.ofReal (Real.sqrt lam) * S ≤ wNormLam p Ω lam v vt vx vxx := by
    unfold wNormLam; exact le_add_right le_add_self
  set c₁ := B₁ + d * d * Ka * B₁ + d * Kb * B₁
  set c₂ := 2 * d * Ka * B₁
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hv1 : ENNReal.ofReal c₁ * eLpNorm v p μ ≤
      ENNReal.ofReal (c₁ * (Real.sqrt lam)⁻¹) * wNormLam p Ω lam v vt vx vxx := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW1 zero_le)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    have hl : (Real.sqrt lam)⁻¹ * lam = Real.sqrt lam := by
      rw [← Real.sq_sqrt (zero_le_one.trans hlam)]; field_simp
      rw [Real.sq_sqrt (zero_le_one.trans hlam), Real.sq_sqrt (zero_le_one.trans hlam)]
    rw [mul_assoc, hl]
    exact le_mul_of_one_le_right hc₁ hsq1
  have hv2 : ENNReal.ofReal c₂ * S ≤
      ENNReal.ofReal (c₂ * (Real.sqrt lam)⁻¹) * wNormLam p Ω lam v vt vx vxx := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hW2 zero_le)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      inv_mul_cancel₀ hsq0.ne', mul_one]
  rw [hpt]
  refine (eLpNorm_add_le hp).trans ((add_le_add (h2.trans hv1) (hXs.trans hv2)).trans
    (le_of_eq ?_))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The operator identity of the back-transport, straightened part

Operator part of the back-transport of a boundary lattice piece (`hback` of
`locChartBody_of_backTransport`), in straightened coordinates. Let `Φ` be a `C^{1,1}` family
(in the application the inverse straightening family `Φ̃′`), `G` a left inverse of `timeMap Φ`,
and `L₁ = ∂_t + a₁ D² + b₁ D + c₁ − λ` the flattened operator. With the pushed coefficients
`a_F = pushA a₁`, `b_F = pushB a₁ b₁`, `c_F = c₁ ∘ G`:

* `push_operator_comp` (pointwise): `L₁ (V ∘ Φ)(z) = L_F V (Φ z)` for the chain-rule
  derivatives of `V ∘ Φ`, `Φ z = timeMap Φ z`;
* `back_operator_eq` (pointwise): for `V = U g` (Leibniz derivatives),
  `L₁ (V ∘ Φ)(z) = g(Φ z) · L_F U (Φ z) + R(Φ z)`, `R = L_F(U g) − g L_F U` the gauge
  commutator;
* `eLpNorm_back_comm_le`: `‖R ∘ Φ‖_{L_p(Q_T)} ≤ L^{d/p} C_g λ^{−1/2} ‖U‖_{W,λ}`, `Q_T = {t > T,
  y_k > 0}`, with `C_g` built from the bounds of `a₁`, `b₁`, of the family and of `g` and its
  derivatives (`eLpNorm_obliqueOpL_mul_sub_le`, `eLpNorm_comp_le`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (flattening the boundary; equations after a change of variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ} {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

/-- **The pushed operator, pointwise.** `L₁ (V ∘ Φ)(z) = L_F V (timeMap Φ z)` with
`a_F = pushA a₁`, `b_F = pushB a₁ b₁`, `c_F = c₁ ∘ G`. -/
theorem push_operator_comp (h : IsC11Family Φ DΦ Φt K L M H)
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : ∀ z, G (timeMap Φ z) = z)
    (a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c₁ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) (V Vt : ℝ × (Fin d → ℝ) → ℂ)
    (Vx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (Vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) :
    obliqueOpL a₁ b₁ c₁ lam (fun z => V (timeMap Φ z)) (chainDTT Vt Vx Φ Φt)
        (chainDXT Vx Φ DΦ) (chainDXXT Vx Vxx Φ DΦ) z =
      obliqueOpL (pushA a₁ DΦ G) (pushB a₁ b₁ Φt DΦ G) (fun y => c₁ (G y)) lam V Vt Vx Vxx
        (timeMap Φ z) := by
  have key := chain_operator_comp (Φ := Φ) (Φt := Φt) (DΦ := DΦ)
    (A := fun i j y => ((pushA a₁ DΦ G y i j : ℝ) : ℂ))
    (B := fun i y => ((pushB a₁ b₁ Φt DΦ G i y : ℝ) : ℂ))
    (C := fun y => ((c₁ (G y) : ℝ) : ℂ) - lam)
    (a := fun i j z => ((pullA (fun i j y => pushA a₁ DΦ G y i j) Φ DΦ z i j : ℝ) : ℂ))
    (b := fun i z => ((pullB (fun i j y => pushA a₁ DΦ G y i j) (pushB a₁ b₁ Φt DΦ G) Φ Φt DΦ
      z i : ℝ) : ℂ))
    (c := fun z => ((c₁ (G (timeMap Φ z)) : ℝ) : ℂ) - lam)
    (fun z k l => pullA_transA h (fun i j y => pushA a₁ DΦ G y i j) z k l)
    (fun z k => pullB_transBT h (fun i j y => pushA a₁ DΦ G y i j) (pushB a₁ b₁ Φt DΦ G) z k)
    (fun z => rfl) (u := V) (ut := Vt) (ux := Vx) (uxx := Vxx) z
  simp only [genOp, pullA_pushA h hG, pullB_pushB h hG, hG] at key
  simp only [obliqueOpL, hG]
  linear_combination key

/-- **The back-transported operator with the gauge, pointwise.** For `V = U g` with the
Leibniz derivatives, `L₁ (V ∘ Φ)(z) = g(Φ z) L_F U (Φ z) + R(Φ z)` where
`R = L_F (U g) − g L_F U` is the gauge commutator. -/
theorem back_operator_eq (h : IsC11Family Φ DΦ Φt K L M H)
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : ∀ z, G (timeMap Φ z) = z)
    (a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c₁ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) (U Ut : ℝ × (Fin d → ℝ) → ℂ)
    (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (g gt : ℝ × (Fin d → ℝ) → ℝ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) :
    obliqueOpL a₁ b₁ c₁ lam (fun z => U (timeMap Φ z) * g (timeMap Φ z))
        (chainDTT (fun z => Ut z * g z + U z * gt z) (fun i z => Ux i z * g z + U z * gx i z)
          Φ Φt)
        (chainDXT (fun i z => Ux i z * g z + U z * gx i z) Φ DΦ)
        (chainDXXT (fun i z => Ux i z * g z + U z * gx i z)
          (fun i j z => Uxx i j z * g z + Ux i z * gx j z + (Ux j z * gx i z + U z * gxx i j z))
          Φ DΦ) z =
      (g (timeMap Φ z) : ℂ) * obliqueOpL (pushA a₁ DΦ G) (pushB a₁ b₁ Φt DΦ G)
          (fun y => c₁ (G y)) lam U Ut Ux Uxx (timeMap Φ z) +
        (obliqueOpL (pushA a₁ DΦ G) (pushB a₁ b₁ Φt DΦ G) (fun y => c₁ (G y)) lam
            (fun z => U z * g z) (fun z => Ut z * g z + U z * gt z)
            (fun i z => Ux i z * g z + U z * gx i z)
            (fun i j z => Uxx i j z * g z + Ux i z * gx j z + (Ux j z * gx i z + U z * gxx i j z))
            (timeMap Φ z) -
          (g (timeMap Φ z) : ℂ) * obliqueOpL (pushA a₁ DΦ G) (pushB a₁ b₁ Φt DΦ G)
            (fun y => c₁ (G y)) lam U Ut Ux Uxx (timeMap Φ z)) := by
  rw [push_operator_comp h hG a₁ b₁ c₁ lam (fun z => U z * g z) _ _ _ z]
  ring

/-- **The gauge commutator after the change of variables.** With `|a₁| ≤ K_a`, `|b₁| ≤ K_b`
(measurable), `G` measurable, the family sign preserving, `g` with measurable derivatives
bounded by `B₁`, `λ ≥ 1`, and `U`, `D U` measurable on `Q_T = neumannCyl k T`:
`‖R ∘ Φ‖_{L_p(Q_T)} ≤ L^{d/p} C_g λ^{−1/2} ‖U‖_{W,λ}` with
`C_g = B₁ + d² K_F B₁ + d K_B B₁ + 2 d K_F B₁`, `K_F = d² K_a M²`,
`K_B = H + d² K_a K + d K_b M`. -/
theorem eLpNorm_back_comm_le (h : IsC11Family Φ DΦ Φt K L M H) {k : Fin d}
    (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)}
    (hGm : Measurable G) (T : WithBot ℝ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (c₁ : ℝ × (Fin d → ℝ) → ℝ) {lam Ka Kb B₁ : ℝ} (hlam : 1 ≤ lam) (hKa : 0 ≤ Ka)
    (hKb : 0 ≤ Kb) (hB₁ : 0 ≤ B₁) (ham : ∀ i j, Measurable fun z => a₁ z i j)
    (hbm : ∀ i, Measurable (b₁ i)) (haK : ∀ z i j, |a₁ z i j| ≤ Ka) (hbK : ∀ z i, |b₁ i z| ≤ Kb)
    {U Ut : ℝ × (Fin d → ℝ) → ℂ} {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : AEStronglyMeasurable U (volume.restrict (neumannCyl k T)))
    (hUx : ∀ i, AEStronglyMeasurable (Ux i) (volume.restrict (neumannCyl k T)))
    {g gt : ℝ × (Fin d → ℝ) → ℝ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hgt : Measurable gt) (hgx : ∀ i, Measurable (gx i)) (hgxx : ∀ i j, Measurable (gxx i j))
    (bgt : ∀ z, |gt z| ≤ B₁) (bgx : ∀ i z, |gx i z| ≤ B₁) (bgxx : ∀ i j z, |gxx i j z| ≤ B₁) :
    eLpNorm (fun z =>
        obliqueOpL (pushA a₁ DΦ G) (pushB a₁ b₁ Φt DΦ G) (fun y => c₁ (G y)) lam
            (fun z => U z * g z) (fun z => Ut z * g z + U z * gt z)
            (fun i z => Ux i z * g z + U z * gx i z)
            (fun i j z => Uxx i j z * g z + Ux i z * gx j z + (Ux j z * gx i z + U z * gxx i j z))
            (timeMap Φ z) -
          (g (timeMap Φ z) : ℂ) * obliqueOpL (pushA a₁ DΦ G) (pushB a₁ b₁ Φt DΦ G)
            (fun y => c₁ (G y)) lam U Ut Ux Uxx (timeMap Φ z)) p
        (volume.restrict (neumannCyl k T)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (ENNReal.ofReal ((B₁ + d * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁ +
          d * (H + (d : ℝ) * d * (Ka * K) + d * (Kb * M)) * B₁ +
          2 * d * ((d : ℝ) * d * (Ka * M ^ 2)) * B₁) * (Real.sqrt lam)⁻¹) *
          BoundaryStraightening.wNormLam p (neumannCyl k T) lam U Ut Ux Uxx) := by
  set N := neumannCyl k T
  set aF := pushA a₁ DΦ G
  set bF := pushB a₁ b₁ Φt DΦ G
  set R : ℝ × (Fin d → ℝ) → ℂ := fun y =>
    obliqueOpL aF bF (fun y => c₁ (G y)) lam (fun z => U z * g z)
        (fun z => Ut z * g z + U z * gt z) (fun i z => Ux i z * g z + U z * gx i z)
        (fun i j z => Uxx i j z * g z + Ux i z * gx j z + (Ux j z * gx i z + U z * gxx i j z)) y -
      (g y : ℂ) * obliqueOpL aF bF (fun y => c₁ (G y)) lam U Ut Ux Uxx y with hR
  -- the commutator in the form of `obliqueOpL_mul_sub_eq`
  have hR' : R = fun y => U y * ((gt y + ∑ i, ∑ j, aF y i j * gxx i j y +
      ∑ i, bF i y * gx i y : ℝ) : ℂ) + ∑ i, ∑ j, (Ux i y * ((aF y i j * gx j y : ℝ) : ℂ) +
        Ux j y * ((aF y i j * gx i y : ℝ) : ℂ)) := by
    funext y
    rw [← obliqueOpL_mul_sub_eq aF bF (fun y => c₁ (G y)) lam U Ut Ux Uxx g gt gx gxx y]
    simp only [hR, obliqueOpL]
    ring_nf
  have haF : ∀ i j, Measurable fun y => aF y i j := fun i j => measurable_pushA h ham hGm i j
  have hbF : ∀ i, Measurable (bF i) := fun i => measurable_pushB h ham hbm hGm i
  have hRm : AEStronglyMeasurable R (volume.restrict N) := by
    rw [hR']
    have hc : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, Measurable f →
        AEStronglyMeasurable (fun y => ((f y : ℝ) : ℂ)) (volume.restrict N) :=
      fun hf => (Complex.measurable_ofReal.comp hf).aestronglyMeasurable
    refine (hU.mul (hc ?_)).add (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        ((hUx i).mul (hc ((haF i j).mul (hgx j)))).add ((hUx j).mul (hc ((haF i j).mul (hgx i)))))
    exact (hgt.add (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (haF i j).mul (hgxx i j))).add (Finset.measurable_sum _ fun i _ => (hbF i).mul (hgx i))
  have h1 := h.eLpNorm_comp_le (measurableSet_neumannCyl k T) hp hRm
  rw [preimage_timeMap_neumannCyl hΦk] at h1
  have h2 := eLpNorm_obliqueOpL_mul_sub_le hp1 (Ω := N) hlam
    (Ka := (d : ℝ) * d * (Ka * M ^ 2)) (Kb := H + (d : ℝ) * d * (Ka * K) + d * (Kb * M))
    (by have := h.M_nonneg; positivity) (by have := h.M_nonneg; have := h.H_nonneg; positivity)
    hB₁ (a := aF) (b := bF) (fun y => c₁ (G y)) (vt := Ut) (vxx := Uxx) (f := g)
    (fun i j => (haF i j).aestronglyMeasurable) (fun i => (hbF i).aestronglyMeasurable)
    (Eventually.of_forall fun y i j => abs_pushA_le h (fun i j => haK (G y) i j) i j)
    (Eventually.of_forall fun y i => abs_pushB_le h (fun i j => haK (G y) i j)
      (fun i => hbK (G y) i) i) hU hUx hgt hgx hgxx bgt bgx bgxx
  have e : R = fun z => obliqueOpL aF bF (fun y => c₁ (G y)) lam (fun z => U z * (g z : ℂ))
      (fun z => Ut z * (g z : ℂ) + U z * (gt z : ℂ))
      (fun i z => Ux i z * (g z : ℂ) + U z * (gx i z : ℂ))
      (fun i j z => Uxx i j z * (g z : ℂ) + Ux i z * (gx j z : ℂ) + Ux j z * (gx i z : ℂ) +
        U z * (gxx i j z : ℂ)) z - (g z : ℂ) * obliqueOpL aF bF (fun y => c₁ (G y)) lam U Ut Ux
          Uxx z := by
    funext y
    simp only [hR, obliqueOpL]
    ring_nf
  rw [← e] at h2
  exact h1.trans (mul_le_mul_right h2 _)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The operator identity of the back-transport, spatial part

The back-transport of a flat boundary piece `U` to the original domain is
`u = zext W ((w ∘ Φ) φ)`, `w = (U g) ∘ Φ′` (`Φ′` the inverse straightening family, `g` the
gauge, `Φ` the spatial chart curved → flat with inverse `Ψ`, `φ` the chart cut-off). This section
proves the pointwise operator identity

`L u (z) = g(F z) L_F U (F z) + R(F z)`, `F z = Φ′(Φ z)`,

at every point `z` with `z.2 ∈ W`, `Ψ(Φ z.2) = z.2`, at which either `φ ≡ 1` on a
neighbourhood of `z` or `U` and its derivatives vanish at `F z`
(`back_operator_full`). Here `L_F` has the pushed coefficients `pushA a₁`, `pushB a₁ b₁` of the
flattened coefficients

`a₁^{kl}(t, y) = Σ_{ij} a^{ij}(t, Ψ y) D_iΦ^k(Ψ y) D_jΦ^l(Ψ y)` (`spA`),
`b₁^k(t, y) = Σ_i b^i D_iΦ^k + Σ_{ij} a^{ij} D_jD_iΦ^k` at `(t, Ψ y)` (`spB`), `c₁ = c ∘ Ψ`,

and `R = L_F(U g) − g L_F U` is the gauge commutator. Where `DΦ(Ψ y) DΨ(y) = I`,
`a₁(t, y) = congrR (a(t, Ψ y)) (DΨ(y)⁻¹)` (`spA_eq_congrR_invCoeff`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (equations after a change of variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Derivatives of a locally constant cut-off -/

theorem dT_eq_zero_of_eventuallyEq {φ : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)} {c : ℝ}
    (h : φ =ᶠ[𝓝 z] fun _ => c) : dT φ z = 0 := by
  simp [dT, h.fderiv_eq]

theorem dX_eq_zero_of_eventuallyEq {φ : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)} {c : ℝ}
    (h : φ =ᶠ[𝓝 z] fun _ => c) (i : Fin d) : dX φ i z = 0 := by
  simp [dX, h.fderiv_eq]

theorem dXX_eq_zero_of_eventuallyEq {φ : ℝ × (Fin d → ℝ) → ℝ} {z : ℝ × (Fin d → ℝ)} {c : ℝ}
    (h : φ =ᶠ[𝓝 z] fun _ => c) (i j : Fin d) : dXX φ i j z = 0 := by
  have h2 : dX φ i =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
    h.eventually_nhds.mono fun y hy => dX_eq_zero_of_eventuallyEq hy i
  simp [dXX, h2.fderiv_eq]

/-! ### Pointwise identities of the operator -/

/-- The operator at a point where all four values vanish. -/
theorem obliqueOpL_eq_zero_of (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {z : ℝ × (Fin d → ℝ)} (h0 : u z = 0)
    (h1 : ut z = 0) (h2 : ∀ i, ux i z = 0) (h3 : ∀ i j, uxx i j z = 0) :
    obliqueOpL a b c lam u ut ux uxx z = 0 := by
  simp [obliqueOpL, h0, h1, h2, h3]

/-- The operator of a zero extension, inside the cylinder. -/
theorem obliqueOpL_zext_of_mem (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    {W : Set (Fin d → ℝ)} (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) {z : ℝ × (Fin d → ℝ)} (hz : z.2 ∈ W) :
    obliqueOpL a b c lam (zext W u) (zext W ut) (fun i => zext W (ux i))
        (fun i j => zext W (uxx i j)) z = obliqueOpL a b c lam u ut ux uxx z := by
  simp [obliqueOpL, zext_of_mem hz]

/-- The operator of a zero extension, outside the cylinder. -/
theorem obliqueOpL_zext_of_notMem (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    {W : Set (Fin d → ℝ)} (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) {z : ℝ × (Fin d → ℝ)} (hz : z.2 ∉ W) :
    obliqueOpL a b c lam (zext W u) (zext W ut) (fun i => zext W (ux i))
        (fun i j => zext W (uxx i j)) z = 0 := by
  simp [obliqueOpL, zext_of_notMem hz]

/-- **Cut-off equal to `1` near `z`.** The operator of `v φ` (Leibniz derivatives) equals the
operator of `v` at `z`. -/
theorem obliqueOpL_mul_cut_eq (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (v vt : ℝ × (Fin d → ℝ) → ℂ) (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) {φ : ℝ × (Fin d → ℝ) → ℝ}
    {z : ℝ × (Fin d → ℝ)} (h1 : φ =ᶠ[𝓝 z] fun _ => 1) :
    obliqueOpL a b c lam (fun z => v z * φ z) (fun z => vt z * φ z + v z * dT φ z)
        (fun i z => vx i z * φ z + v z * dX φ i z)
        (fun i j z => vxx i j z * φ z + vx i z * dX φ j z +
          (vx j z * dX φ i z + v z * dXX φ i j z)) z =
      obliqueOpL a b c lam v vt vx vxx z := by
  have hz : φ z = 1 := h1.self_of_nhds
  simp [obliqueOpL, hz, dT_eq_zero_of_eventuallyEq h1, dX_eq_zero_of_eventuallyEq h1,
    dXX_eq_zero_of_eventuallyEq h1]

/-! ### The flattened coefficients -/

/-- `a₁^{kl}(t, y) = Σ_{ij} a^{ij}(t, Ψ y) D_iΦ^k(Ψ y) D_jΦ^l(Ψ y)`. -/
noncomputable def spA (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (y : ℝ × (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l => congrR (fun i j => a (spaceMap Ψ y) i j)
    (fun i m => dPhi DΦ i m (Ψ y.2)) k l

/-- `b₁^k(t, y) = Σ_i b^i D_iΦ^k + Σ_{ij} a^{ij} D_jD_iΦ^k`, all at `(t, Ψ y)`. -/
noncomputable def spB (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (Ψ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (k : Fin d)
    (y : ℝ × (Fin d → ℝ)) : ℝ :=
  ∑ i, b i (spaceMap Ψ y) * dPhi DΦ i k (Ψ y.2) +
    ∑ i, ∑ j, a (spaceMap Ψ y) i j * d2Phi DΦ i j k (Ψ y.2)

/-- Where `DΦ(Ψ y) ∘ DΨ(y) = id`: `a₁(t, y) = congrR (a(t, Ψ y)) (DΨ(y)⁻¹)`. -/
theorem spA_eq_congrR_invCoeff (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {y : ℝ × (Fin d → ℝ)}
    (h : (DΦ (Ψ y.2)).comp (DΨ y.2) = ContinuousLinearMap.id ℝ (Fin d → ℝ)) (k l : Fin d) :
    spA a Ψ DΦ y k l =
      congrR (fun i j => a (spaceMap Ψ y) i j) (Flatten.invCoeff DΨ y.2) k l := by
  rw [Flatten.invCoeff_eq_of_comp h]
  rfl

theorem spaceMap_spaceMap {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {z : ℝ × (Fin d → ℝ)}
    (hz : Ψ (Φ z.2) = z.2) : spaceMap Ψ (spaceMap Φ z) = z := by
  simp [spaceMap, hz]

/-- **The spatial chain identity.** Where `Ψ(Φ z.2) = z.2`, the original operator of `w ∘ Φ`
(chain-rule derivatives) at `z` equals the flattened operator of `w` at `(t, Φ z.2)`. -/
theorem spatial_operator_comp (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (Ψ Φ : (Fin d → ℝ) → Fin d → ℝ) (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (w wt : ℝ × (Fin d → ℝ) → ℂ) (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) {z : ℝ × (Fin d → ℝ)}
    (hz : Ψ (Φ z.2) = z.2) :
    obliqueOpL a b c lam (fun z => w (spaceMap Φ z)) (chainDT wt Φ) (chainDX wx Φ DΦ)
        (chainDXX wx wxx Φ DΦ) z =
      obliqueOpL (spA a Ψ DΦ) (spB a b Ψ DΦ) (fun y => c (spaceMap Ψ y)) lam w wt wx wxx
        (spaceMap Φ z) := by
  have hzz := spaceMap_spaceMap hz
  have key := chain_equation_eq (fun i j z => ((a z i j : ℝ) : ℂ)) (fun i z => ((b i z : ℝ) : ℂ))
    (fun z => ((c z : ℝ) : ℂ)) w wt wx wxx Φ DΦ z
  have hA : ∀ k l, ((spA a Ψ DΦ (spaceMap Φ z) k l : ℝ) : ℂ) =
      transA (fun i j => ((a z i j : ℝ) : ℂ)) (fun i k => dPhi DΦ i k z.2) k l := by
    intro k l
    simp only [spA, Matrix.of_apply, congrR, transA, hzz]
    simp only [spaceMap, hz]
    push_cast
    rfl
  have hB : ∀ k, ((spB a b Ψ DΦ k (spaceMap Φ z) : ℝ) : ℂ) =
      transB (fun i j => ((a z i j : ℝ) : ℂ)) (fun i => ((b i z : ℝ) : ℂ))
        (fun i k => dPhi DΦ i k z.2) (fun i j k => d2Phi DΦ i j k z.2) k := by
    intro k
    simp only [spB, hzz, transB]
    simp only [spaceMap, hz]
    push_cast
    rfl
  simp only [obliqueOpL, hA, hB, hzz]
  linear_combination key

/-! ### The full pointwise identity -/

/-- **The back-transported operator, pointwise.** With `V = U g` (Leibniz derivatives),
`w = V ∘ Φ′` (chain-rule derivatives), `u = zext W ((w ∘ Φ) φ)` (the derivatives of
`isW12pSobolev_reverse_flat`), at a point `z` with `z.2 ∈ W` and `Ψ(Φ z.2) = z.2` at which
either `φ ≡ 1` near `z` or `U` and its derivatives vanish at `F z = Φ′(Φ z)`:
`L u (z) = g(F z) L_F U (F z) + (L_F (U g) − g L_F U)(F z)`. -/
theorem back_operator_full {Φ' Φt' : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ' : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ' DΦ' Φt' K L M H) {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)}
    (hG : ∀ z, G (timeMap Φ' z) = z)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) (Ψ Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (W : Set (Fin d → ℝ))
    (φ : ℝ × (Fin d → ℝ) → ℝ) (U Ut : ℝ × (Fin d → ℝ) → ℂ)
    (Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (g gt : ℝ × (Fin d → ℝ) → ℝ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (gxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) {z : ℝ × (Fin d → ℝ)} (hzW : z.2 ∈ W)
    (hz : Ψ (Φ z.2) = z.2)
    (hcase : (φ =ᶠ[𝓝 z] fun _ => 1) ∨
      (U (timeMap Φ' (spaceMap Φ z)) = 0 ∧ Ut (timeMap Φ' (spaceMap Φ z)) = 0 ∧
        (∀ i, Ux i (timeMap Φ' (spaceMap Φ z)) = 0) ∧
        ∀ i j, Uxx i j (timeMap Φ' (spaceMap Φ z)) = 0)) :
    let Vt : ℝ × (Fin d → ℝ) → ℂ := fun z => Ut z * g z + U z * gt z
    let Vx : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z => Ux i z * g z + U z * gx i z
    let Vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i j z =>
      Uxx i j z * g z + Ux i z * gx j z + (Ux j z * gx i z + U z * gxx i j z)
    let w : ℝ × (Fin d → ℝ) → ℂ := fun z => U (timeMap Φ' z) * g (timeMap Φ' z)
    let wt := chainDTT Vt Vx Φ' Φt'
    let wx := chainDXT Vx Φ' DΦ'
    let wxx := chainDXXT Vx Vxx Φ' DΦ'
    let LF := obliqueOpL (pushA (spA a Ψ DΦ) DΦ' G) (pushB (spA a Ψ DΦ) (spB a b Ψ DΦ) Φt' DΦ' G)
      (fun y => c (spaceMap Ψ (G y))) lam
    obliqueOpL a b c lam (zext W fun z => w (spaceMap Φ z) * φ z)
        (zext W fun z => chainDT wt Φ z * φ z + w (spaceMap Φ z) * dT φ z)
        (fun i => zext W fun z => chainDX wx Φ DΦ i z * φ z + w (spaceMap Φ z) * dX φ i z)
        (fun i j => zext W fun z => chainDXX wx wxx Φ DΦ i j z * φ z +
          chainDX wx Φ DΦ i z * dX φ j z + (chainDX wx Φ DΦ j z * dX φ i z +
            w (spaceMap Φ z) * dXX φ i j z)) z =
      (g (timeMap Φ' (spaceMap Φ z)) : ℂ) * LF U Ut Ux Uxx (timeMap Φ' (spaceMap Φ z)) +
        (LF (fun z => U z * g z) Vt Vx Vxx (timeMap Φ' (spaceMap Φ z)) -
          (g (timeMap Φ' (spaceMap Φ z)) : ℂ) * LF U Ut Ux Uxx (timeMap Φ' (spaceMap Φ z))) := by
  intro Vt Vx Vxx w wt wx wxx LF
  rw [obliqueOpL_zext_of_mem a b c lam _ _ (fun i z => chainDX wx Φ DΦ i z * φ z +
    w (spaceMap Φ z) * dX φ i z) (fun i j z => chainDXX wx wxx Φ DΦ i j z * φ z +
      chainDX wx Φ DΦ i z * dX φ j z + (chainDX wx Φ DΦ j z * dX φ i z +
        w (spaceMap Φ z) * dXX φ i j z)) hzW]
  rcases hcase with h1 | ⟨h0, ht, hx, hxx⟩
  · rw [obliqueOpL_mul_cut_eq a b c lam (fun z => w (spaceMap Φ z)) (chainDT wt Φ)
      (chainDX wx Φ DΦ) (chainDXX wx wxx Φ DΦ) h1,
      spatial_operator_comp a b c lam Ψ Φ DΦ w wt wx wxx hz]
    exact back_operator_eq hfam hG (spA a Ψ DΦ) (spB a b Ψ DΦ) (fun y => c (spaceMap Ψ y)) lam
      U Ut Ux Uxx g gt gx gxx (spaceMap Φ z)
  · have hL0 : LF U Ut Ux Uxx (timeMap Φ' (spaceMap Φ z)) = 0 :=
      obliqueOpL_eq_zero_of _ _ _ _ h0 ht hx hxx
    have hL1 : LF (fun z => U z * g z) Vt Vx Vxx (timeMap Φ' (spaceMap Φ z)) = 0 :=
      obliqueOpL_eq_zero_of _ _ _ _ (by simp [h0]) (by simp [Vt, h0, ht])
        (fun i => by simp [Vx, h0, hx]) (fun i j => by simp [Vxx, h0, hx, hxx])
    rw [hL0, hL1, mul_zero, sub_zero, add_zero]
    refine obliqueOpL_eq_zero_of _ _ _ _ ?_ ?_ (fun i => ?_) (fun i j => ?_)
    · simp [w, h0]
    · simp [wt, w, chainDT, chainDTT, Vt, Vx, h0, ht, hx]
    · simp [wx, w, chainDX, chainDXT, Vx, h0, hx]
    · simp [wxx, wx, w, chainDX, chainDXX, chainDXT, chainDXXT, Vx, Vxx, h0, hx, hxx]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Measurability and bounds of the flattened coefficients

For the flattened coefficients `a₁ = spA a Ψ DΦ`, `b₁ = spB a b Ψ DΦ` of `BackSpatial`
(`a₁^{kl}(t, y) = Σ a^{ij} D_iΦ^k D_jΦ^l`, `b₁^k = Σ b^i D_iΦ^k + Σ a^{ij} D_jD_iΦ^k`, all at
`(t, Ψ y)`): measurability from measurable `a, b`, measurable `Ψ` and continuous `DΦ`
(`measurable_spA`, `measurable_spB`), and the bounds `|a₁| ≤ d² K_a M²`,
`|b₁| ≤ d K_b M + d² K_a K` from `|a| ≤ K_a`, `|b| ≤ K_b`, `‖DΦ‖ ≤ M` and `DΦ` `K`-Lipschitz
(`abs_spA_le`, `abs_spB_le`). These are the hypotheses `ham`, `hbm`, `haK`, `hbK` of
`backTransport_of_chart` / `memLp_backRc_le`.

### References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (equations after a change of variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Finset ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped NNReal

variable {d : ℕ} {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
  {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}

theorem measurable_spA (ha : ∀ i j, Measurable fun z => a z i j) (hΨm : Measurable Ψ)
    (hDΦ : Continuous DΦ) (k l : Fin d) : Measurable fun y => spA a Ψ DΦ y k l := by
  have hs := measurable_spaceMap hΨm
  have hP : ∀ i m, Measurable fun y : ℝ × (Fin d → ℝ) => dPhi DΦ i m (Ψ y.2) := fun i m =>
    (continuous_dPhi hDΦ i m).measurable.comp hs
  simp only [spA, Matrix.of_apply, congrR]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((ha i j).comp hs).mul ((hP i k).mul (hP j l))

theorem measurable_spB (ha : ∀ i j, Measurable fun z => a z i j) (hb : ∀ i, Measurable (b i))
    (hΨm : Measurable Ψ) (hDΦ : Continuous DΦ) (k : Fin d) :
    Measurable (spB a b Ψ DΦ k) := by
  have hs := measurable_spaceMap hΨm
  have hP : ∀ i m, Measurable fun y : ℝ × (Fin d → ℝ) => dPhi DΦ i m (Ψ y.2) := fun i m =>
    (continuous_dPhi hDΦ i m).measurable.comp hs
  have hQ : ∀ i j m, Measurable fun y : ℝ × (Fin d → ℝ) => d2Phi DΦ i j m (Ψ y.2) :=
    fun i j m => (measurable_d2Phi i j m).comp hs
  exact (Finset.measurable_sum _ fun i _ => ((hb i).comp hs).mul (hP i k)).add
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      ((ha i j).comp hs).mul (hQ i j k))

theorem abs_spA_le {Ka M : ℝ} (haK : ∀ z i j, |a z i j| ≤ Ka) (hM : ∀ x, ‖DΦ x‖ ≤ M)
    (y : ℝ × (Fin d → ℝ)) (k l : Fin d) :
    |spA a Ψ DΦ y k l| ≤ (d : ℝ) * d * (Ka * M ^ 2) :=
  abs_congrR_le (fun i j => haK _ i j) ((norm_nonneg _).trans (hM 0))
    (fun i m => abs_dPhi_le hM i m _) k l

theorem abs_spB_le {Ka Kb M : ℝ} {K : ℝ≥0} (haK : ∀ z i j, |a z i j| ≤ Ka)
    (hbK : ∀ z i, |b i z| ≤ Kb) (hM : ∀ x, ‖DΦ x‖ ≤ M) (hDΦ : LipschitzWith K DΦ)
    (y : ℝ × (Fin d → ℝ)) (k : Fin d) :
    |spB a b Ψ DΦ k y| ≤ (d : ℝ) * (Kb * M) + (d : ℝ) * d * (Ka * K) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 : |∑ i, b i (spaceMap Ψ y) * dPhi DΦ i k (Ψ y.2)| ≤ (d : ℝ) * (Kb * M) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |b i (spaceMap Ψ y) * dPhi DΦ i k (Ψ y.2)| ≤ ∑ _i : Fin d, Kb * M :=
          sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (hbK _ i) (abs_dPhi_le hM i k _) (abs_nonneg _)
              ((abs_nonneg _).trans (hbK y i))
      _ = (d : ℝ) * (Kb * M) := by simp [sum_const, card_univ, Fintype.card_fin]
  have h2 : |∑ i, ∑ j, a (spaceMap Ψ y) i j * d2Phi DΦ i j k (Ψ y.2)| ≤
      (d : ℝ) * d * (Ka * K) := by
    refine abs_sum_sum_le fun i j => ?_
    rw [abs_mul]
    exact mul_le_mul (haK _ i j) (abs_d2Phi_le hDΦ i j k _) (abs_nonneg _)
      ((abs_nonneg _).trans (haK y i j))
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Composition with the forward chart map in `L_p`

Boundary piece of the regulariser, error estimate. The forward map from original to flat
coordinates is `F = Ψ_Φ ∘ S_Ψ`, `S_Ψ(t, x) = (t, Ψ x)` (spatial chart, `spaceMap`) followed by
`Ψ_Φ(t, x) = (t, Φ(t, x))` (straightening, `timeMap` of a `C^{1,1}` family). For a function `g`
on a measurable set `N`, extended by zero,
`‖(1_N g) ∘ F‖_{L_p(Q)} ≤ L_Ψ^{d/p} L_Φ^{d/p} ‖g‖_{L_p(N)}` for every set `Q`
(`eLpNorm_indicator_comp_forward_le`): this is the hypothesis `hcomp` of
`locChartBody_of_backTransport` with `C_F = L_Ψ^{d/p} L_Φ^{d/p}` (`coe_forwardConst`).

### References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  (7.31) (change of variables).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Set ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The constant `L_Ψ^{d/p} L_Φ^{d/p}` of the forward composition, in `ℝ≥0`. -/
noncomputable def forwardConst (d : ℕ) (p : ℝ≥0∞) (L₁ L₂ : ℝ≥0) : ℝ≥0 :=
  (L₂ ^ (d : ℝ)) ^ (1 / p).toReal * (L₁ ^ (d : ℝ)) ^ (1 / p).toReal

theorem coe_forwardConst (d : ℕ) (p : ℝ≥0∞) (L₁ L₂ : ℝ≥0) :
    (forwardConst d p L₁ L₂ : ℝ≥0∞) =
      ((L₂ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * ((L₁ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp : (0 : ℝ) ≤ (1 / p).toReal := ENNReal.toReal_nonneg
  rw [forwardConst, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp,
    ENNReal.coe_rpow_of_nonneg _ hp, ENNReal.coe_rpow_of_nonneg _ hd,
    ENNReal.coe_rpow_of_nonneg _ hd]

/-- **Composition with the forward map.** For `F = timeMap Φ ∘ spaceMap Ψ` and `g` a.e. strongly
measurable on a measurable set `N`, `(1_N g) ∘ F` is a.e. strongly measurable on every `Q` and
`‖(1_N g) ∘ F‖_{L_p(Q)} ≤ C_F ‖g‖_{L_p(N)}`. -/
theorem eLpNorm_indicator_comp_forward_le {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {K L₁ : ℝ≥0} {M H : ℝ} (hfam : IsC11Family Φ DΦ Φt K L₁ M H)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {L₂ : ℝ≥0} (hΨm : Measurable Ψ)
    (hΨ : AntilipschitzWith L₂ Ψ) {N : Set (ℝ × (Fin d → ℝ))} (hN : MeasurableSet N)
    (Q : Set (ℝ × (Fin d → ℝ))) {p : ℝ≥0∞} (hp : p ≠ ∞) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict N)) :
    AEStronglyMeasurable (fun z => N.indicator g (timeMap Φ (spaceMap Ψ z)))
        (volume.restrict Q) ∧
      eLpNorm (fun z => N.indicator g (timeMap Φ (spaceMap Ψ z))) p (volume.restrict Q) ≤
        (forwardConst d p L₁ L₂ : ℝ≥0∞) * eLpNorm g p (volume.restrict N) := by
  set G := N.indicator g with hGdef
  have hG : AEStronglyMeasurable G (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact (aestronglyMeasurable_indicator_iff hN).2 hg
  have hF1 : AEStronglyMeasurable (fun w => G (timeMap Φ w)) (volume.restrict univ) := by
    have := hfam.aestronglyMeasurable_comp MeasurableSet.univ hG
    rwa [preimage_univ] at this
  have hF2 : AEStronglyMeasurable (fun z => G (timeMap Φ (spaceMap Ψ z))) volume := by
    have := AEStronglyMeasurable.comp_spaceMap hΨm hΨ MeasurableSet.univ hF1
    rwa [preimage_univ, Measure.restrict_univ] at this
  refine ⟨hF2.mono_measure Measure.restrict_le_self, ?_⟩
  have h1 : eLpNorm (fun z => G (timeMap Φ (spaceMap Ψ z))) p (volume.restrict Q) ≤
      eLpNorm (fun z => G (timeMap Φ (spaceMap Ψ z))) p
        (volume.restrict (spaceMap Ψ ⁻¹' univ)) := by
    rw [preimage_univ, Measure.restrict_univ]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h2 := eLpNorm_comp_spaceMap_le hΨm hΨ MeasurableSet.univ hp hF1
  have h3 := hfam.eLpNorm_comp_le MeasurableSet.univ hp hG
  rw [preimage_univ] at h3
  have h4 : eLpNorm G p (volume.restrict univ) = eLpNorm g p (volume.restrict N) := by
    rw [Measure.restrict_univ, hGdef, eLpNorm_indicator_eq_eLpNorm_restrict hN.nullMeasurableSet]
  rw [coe_forwardConst, mul_assoc, ← h4]
  exact h1.trans (h2.trans (by gcongr))

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The one-box body from a back-transport with an error identity

Boundary piece of the regulariser, error estimate. `LocChartBody` (the body of the chart
transport for one lattice box) asks for flat data and, for every flat solution `U`, a function
`u` in the original cylinder `Q_T = parabolicCyl Ω T` whose error `L u − φ_q h` is controlled by
the flat error `Ẽ = L̃ U − φ̃ h̃` and a commutator term.

**`locChartBody_of_backTransport`** reduces the body to:
* the flat set `E ⊆ {t > T′, y_k > 0}` of the box (bounded, measurable); the cut-off, weights and
  support set are then `ζ̃ = flatCut k E δ`, `φ̃ = χ̃ = 1_E`, `S̃ = symThick k E (2δ)`
  (`flatCut_package`), and the oscillation conjunct comes from the oscillation of `ã` on the
  `2δ`-neighbourhood of `E` (`ae_osc_flatCut`);
* bounds and measurability of the flat coefficients, the flat datum `h̃` with the `L_p` bound of
  `χ̃ h̃`;
* a forward map `F : Q_T → N` (original → flat coordinates) with the composition bound
  `‖g ∘ F‖_{L_p(Q_T)} ≤ C_F ‖g‖_{L_p(N)}` and `F z ∉ S̃` for `z ∉ latEnl r q`;
* the back-transport proper: for each flat `U` vanishing off `S̃` with `W̊(D_kU)`, some `u` with
  `W̊(Bu)`, a gauge factor `g` with `|g| ≤ B_G`, and a remainder `R` (`‖R‖ ≤ C_t λ^{-1/2} ‖U‖`,
  `R = 0` off `latEnl r q`) such that `L u − φ_q h = (Ẽ ∘ F) g + R` a.e. on `Q_T`.

The constant of the body is any `C_J ≥ B_G C_F` (and the constant of the datum bound).

For the flat set `E = flatBoxSet B N r q` of a back map `B` (`L_B`-Lipschitz, `2δL_B ≤ r`) with
`B (F z) = z` whenever `F z ∈ N`, the support hypothesis holds (`forward_notMem_symThick`), and
`E ⊆ N` (`flatBoxSet_subset`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (partitions of unity, flattening the boundary and the regularizer).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The one-box body from a back-transport with an error identity.** -/
theorem locChartBody_of_backTransport {p : ℝ≥0∞} (hp : 1 ≤ p) {κ : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {CJ : ℝ≥0} {ε r Ka K Λ Ct : ℝ} {T : WithBot ℝ} {lam : ℝ} {q : ℤ × (Fin d → ℤ)}
    {h : ℝ × (Fin d → ℝ) → ℂ} (T' : WithBot ℝ)
    (aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (bF : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (cF : ℝ × (Fin d → ℝ) → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsCh4Coeff κ fun _ => A)
    {E : Set (ℝ × (Fin d → ℝ))} (hEm : MeasurableSet E) (hEN : E ⊆ neumannCyl k T')
    {ρ₀ δ : ℝ} (hδ : 0 < δ) (hEρ : ∀ e ∈ E, ‖e‖ ≤ ρ₀) (hΛ : flatLam d δ ≤ Λ) (hε : 0 ≤ ε)
    (hosc : ∀ z ∈ Metric.thickening (2 * δ) E, 0 < z.2 k → ∀ i j, |aF z i j - A i j| ≤ ε)
    (ham : ∀ i j, AEStronglyMeasurable (fun z => aF z i j) (volume.restrict (neumannCyl k T')))
    (hbm : ∀ i, AEStronglyMeasurable (bF i) (volume.restrict (neumannCyl k T')))
    (hcm : AEStronglyMeasurable cF (volume.restrict (neumannCyl k T')))
    (haK : ∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j, |aF z i j| ≤ Ka)
    (hbK : ∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i, |bF i z| ≤ K)
    (hcK : ∀ᵐ z ∂(volume.restrict (neumannCyl k T')), |cF z| ≤ K)
    (h' : ℝ × (Fin d → ℝ) → ℂ) (hh' : MemLp h' p (volume.restrict (neumannCyl k T')))
    (hχ : eLpNorm (fun z => E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z • h' z) p
        (volume.restrict (neumannCyl k T')) ≤
      (CJ : ℝ≥0∞) * eLpNorm (fun z => latInd r q z • h z) p
        (volume.restrict (parabolicCyl Ω T)))
    (F : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)) {CF : ℝ≥0} {BG : ℝ} (hBG : 0 ≤ BG)
    (hCJ : ENNReal.ofReal BG * CF ≤ CJ)
    (hcomp : ∀ g : ℝ × (Fin d → ℝ) → ℂ,
      AEStronglyMeasurable g (volume.restrict (neumannCyl k T')) →
      AEStronglyMeasurable (fun z => (neumannCyl k T').indicator g (F z))
        (volume.restrict (parabolicCyl Ω T)) ∧
        eLpNorm (fun z => (neumannCyl k T').indicator g (F z)) p
          (volume.restrict (parabolicCyl Ω T)) ≤
          (CF : ℝ≥0∞) * eLpNorm g p (volume.restrict (neumannCyl k T')))
    (hFS : ∀ z ∈ parabolicCyl Ω T, z ∉ latEnl r q → F z ∈ neumannCyl k T' →
      F z ∉ symThick k E (2 * δ))
    (hback : ∀ U Ut Ux Uxx, IsW12pSobolev p (neumannCyl k T') U Ut Ux Uxx →
      IsW01pZero p (neumannCyl k T') (Ux k) →
      (∀ z ∉ symThick k E (2 * δ), U z = 0 ∧ Ut z = 0 ∧ (∀ i, Ux i z = 0) ∧
        ∀ i j, Uxx i j z = 0) →
      ∃ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (g : ℝ × (Fin d → ℝ) → ℝ)
        (Rc : ℝ × (Fin d → ℝ) → ℂ),
        IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
        IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) ∧
        AEStronglyMeasurable g (volume.restrict (parabolicCyl Ω T)) ∧ (∀ z, |g z| ≤ BG) ∧
        MemLp Rc p (volume.restrict (parabolicCyl Ω T)) ∧
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), z ∉ latEnl r q → Rc z = 0) ∧
        eLpNorm Rc p (volume.restrict (parabolicCyl Ω T)) ≤
          ENNReal.ofReal (Ct * (Real.sqrt lam)⁻¹) * wNormH p (neumannCyl k T') lam U Ut Ux Uxx ∧
        ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
          obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z =
            (neumannCyl k T').indicator (fun y => obliqueOpL aF bF cF lam U Ut Ux Uxx y -
              ((E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y : ℝ) : ℂ) * h' y) (F z) *
              (g z : ℂ) + Rc z) :
    LocChartBody p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ :=
    flatCut_package k hEm hδ hEρ (volume.restrict (neumannCyl k T'))
  refine ⟨T', aF, bF, cF, A, flatCut k E δ, ρ₀ + 2 * δ, E.indicator 1, E.indicator 1,
    symThick k E (2 * δ), h', hA, c1, c2, c3, c4, c5, c6, c7, fun z => (c8 z).trans hΛ,
    fun i z => (c9 i z).trans hΛ, fun i j z => (c10 i j z).trans hΛ,
    ae_osc_flatCut k (fun e he => (hEN he).2.le) hδ hε T' hosc, ham, hbm, hcm, haK, hbK, hcK,
    c11, c12, c13, c14, c15, hh', hχ, fun U Ut Ux Uxx hU hBU hS hE hE0 => ?_⟩
  obtain ⟨u, ut, ux, uxx, g, Rc, hu, hBu, hgm, hgb, hRc, hRc0, hRcb, hid⟩ :=
    hback U Ut Ux Uxx hU hBU hS
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set μQ := volume.restrict (parabolicCyl Ω T)
  set μN := volume.restrict (neumannCyl k T')
  set S := symThick k E (2 * δ)
  set Et : ℝ × (Fin d → ℝ) → ℂ := fun y => obliqueOpL aF bF cF lam U Ut Ux Uxx y -
    ((E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y : ℝ) : ℂ) * h' y with hEt
  obtain ⟨hFm, hFb⟩ := hcomp Et hE.aestronglyMeasurable
  set P : ℝ × (Fin d → ℝ) → ℂ := fun z => (neumannCyl k T').indicator Et (F z) * (g z : ℂ)
  have hPb : eLpNorm P p μQ ≤ ENNReal.ofReal BG * ((CF : ℝ≥0∞) * eLpNorm Et p μN) :=
    (eLpNorm_mul_ofReal_le_ae hBG hFm hgm (ae_of_all _ hgb)).trans (by gcongr)
  have hsum : (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) =ᵐ[μQ]
      P + Rc := hid
  have hfin : ENNReal.ofReal BG * ((CF : ℝ≥0∞) * eLpNorm Et p μN) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hE)
  have hPL : MemLp P p μQ := hPb.trans_lt hfin
  -- the support of the error
  set g₀ : ℝ × (Fin d → ℝ) → ℂ := Sᶜ.indicator Et
  have hg₀ : g₀ =ᵐ[μN] 0 := by
    filter_upwards [hE0] with y hy
    by_cases hyS : y ∈ S
    · exact indicator_of_notMem (by simpa using hyS) _
    · change Sᶜ.indicator Et y = 0
      rw [indicator_of_mem hyS]
      exact hy hyS
  have hg₀m : AEStronglyMeasurable g₀ μN := aestronglyMeasurable_zero.congr hg₀.symm
  obtain ⟨-, hg₀Fb⟩ := hcomp g₀ hg₀m
  have hg₀F : (fun z => (neumannCyl k T').indicator g₀ (F z)) =ᵐ[μQ] 0 := by
    have h0 : eLpNorm (fun z => (neumannCyl k T').indicator g₀ (F z)) p μQ = 0 := by
      refine le_antisymm (hg₀Fb.trans (le_of_eq ?_)) zero_le
      rw [eLpNorm_congr_ae hg₀, eLpNorm_zero, mul_zero]
    exact (eLpNorm_eq_zero_iff hp0).1 h0
  have hQm : MeasurableSet (parabolicCyl Ω T) := (isOpen_parabolicCyl hΩ T).measurableSet
  refine ⟨u, ut, ux, uxx, hu, hBu, (memLp_congr_ae hsum).2 (hPL.add hRc), ?_, ?_⟩
  · filter_upwards [hsum, hg₀F, hRc0, ae_restrict_mem hQm] with z hz hz0 hzR hzQ hzE
    rw [hz, Pi.add_apply, hzR hzE]
    have : (neumannCyl k T').indicator g₀ (F z) = (neumannCyl k T').indicator Et (F z) := by
      by_cases hN : F z ∈ neumannCyl k T'
      · have hFz : F z ∈ Sᶜ := hFS z hzQ hzE hN
        rw [indicator_of_mem hN, indicator_of_mem hN]
        exact indicator_of_mem hFz _
      · rw [indicator_of_notMem hN, indicator_of_notMem hN]
    simp only [Pi.zero_apply] at hz0
    simp [P, ← this, hz0]
  · rw [eLpNorm_congr_ae hsum]
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ hRcb)
    refine hPb.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left hCJ _

/-- The flat set of a box lies in `N`. -/
theorem flatBoxSet_subset (B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)) (N : Set (ℝ × (Fin d → ℝ)))
    (r : ℝ) (q : ℤ × (Fin d → ℤ)) : flatBoxSet B N r q ⊆ N :=
  fun _ h => h.1

/-- **The support hypothesis `hFS` of `locChartBody_of_backTransport`** for the flat set
`E = flatBoxSet B N r q`, `N = neumannCyl k T′`, when `B` is `L_B`-Lipschitz, `2δL_B ≤ r` and
`B (F z) = z` for the points `z ∈ Q` with `F z ∈ N`. -/
theorem forward_notMem_symThick {B F : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} {LB : ℝ}
    (hB : ∀ y y', dist (B y) (B y') ≤ LB * dist y y') (hLB : 0 ≤ LB) (k : Fin d)
    (T' : WithBot ℝ) {r δ : ℝ} (hr : 0 < r) (hδr : 2 * δ * LB ≤ r) (q : ℤ × (Fin d → ℤ))
    {Q : Set (ℝ × (Fin d → ℝ))} (hBF : ∀ z ∈ Q, F z ∈ neumannCyl k T' → B (F z) = z) :
    ∀ z ∈ Q, z ∉ latEnl r q → F z ∈ neumannCyl k T' →
      F z ∉ symThick k (flatBoxSet B (neumannCyl k T') r q) (2 * δ) :=
  fun z hz hzE hN => not_mem_symThick_of_not_mem_latEnl hB hLB k
    (nonneg_of_mem_neumannCyl k T') hr hδr (nonneg_of_mem_neumannCyl k T' _ hN)
    (by rwa [hBF z hz hN])

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The coefficients of the back-transport of one boundary chart

The coefficient inputs of `backTransport_of_chart` / `backTransportData_of_chart`:

* **`exists_chart_coeffs`**: from the hypotheses on `a, b, c` (symmetry, ellipticity, uniform
  continuity of `a` on `ℝ × Ω`; `b, c` a.e.-measurable and bounded), measurable coefficients
  `a′, b′, c′`, bounded everywhere, with `a′ = a` on `ℝ × Ω` and `hcoef` (`a = a′`, `b = b′`,
  `c = c′` a.e. on every `Q_T`). `a′` is `coeffExt`, `b′, c′` are `exists_measurable_clamp`.
* `chart_spCoeff_bounds`: measurability and bounds of the spatially transported coefficients
  `spA a′ Ψ DΦ`, `spB a′ b′ Ψ DΦ` (the `ham hbm haK hbK` of `backTransport_of_chart`).
* `abs_spA_sub_le`, **`abs_pushA_spA_sub_le`**: the oscillation of the flat coefficient
  `a_F = pushA (spA a′ Ψ DΦ) (DinvFam DΦ̃ Φ̃) (timeMap Φ̃)` around its value frozen at an anchor
  `timeMap Φ̃ w₀`, in terms of the oscillation of `a′` at the back-mapped points, the distance of
  the spatial images and the oscillation `‖DΦ̃(w₀) − DΦ̃(y)‖` of the forward straightening
  (bounded by `norm_straightenGlobD_sub_le`).
* `sum_dPhi_mul_dPhi_eq`, **`isCh4Coeff_frozen_chart`**: ellipticity of the frozen matrix when
  `a′` at the anchor is an elliptic matrix and `DΦ(Ψ x) ∘ DΨ(x) = id`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (freezing the coefficients near the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Measurable, everywhere bounded versions of the coefficients.** -/
theorem exists_chart_coeffs {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {κ K : ℝ}
    (hκ : 0 < κ) (hK : 0 ≤ K)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K) :
    ∃ (a' : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b' : Fin d → ℝ × (Fin d → ℝ) → ℝ)
      (c' : ℝ × (Fin d → ℝ) → ℝ),
      (∀ i j, Measurable fun z => a' z i j) ∧ (∀ z i j, |a' z i j| ≤ κ⁻¹) ∧
      (∀ z ∈ parabolicCyl Ω ⊥, a' z = a z) ∧ (∀ i, Measurable (b' i)) ∧
      (∀ z i, |b' i z| ≤ K) ∧ Measurable c' ∧ (∀ z, |c' z| ≤ K) ∧
      ∀ T : WithBot ℝ, ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)),
        a z = a' z ∧ (∀ i, b i z = b' i z) ∧ c z = c' z := by
  set Q := parabolicCyl Ω ⊥ with hQ
  have hQm : MeasurableSet Q := measurableSet_parabolicCyl_bot_of_isOpen hΩ
  choose b' hb'm hb'K hb'ae using fun i => exists_measurable_clamp hQm (hb_meas i) hK (hb_bdd i)
  obtain ⟨c', hc'm, hc'K, hc'ae⟩ := exists_measurable_clamp hQm hc_meas hK hc_bdd
  have hκ' : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
  refine ⟨coeffExt Q a 0, b', c', measurable_coeffExt hQm (fun i j => (ha_uc i j).continuousOn) 0,
    abs_coeffExt_le (fun z hz i j => abs_entry_le_of_ell hκ (ha_symm z hz) (ha_ell z hz) i j)
      (fun i j => by simpa using hκ'),
    fun z hz => coeffExt_of_mem 0 hz, hb'm, fun z i => hb'K i z, hc'm, hc'K, fun T => ?_⟩
  have hall : ∀ᵐ z ∂(volume.restrict Q), z ∈ Q ∧ (∀ i, b' i z = b i z) ∧ c' z = c z :=
    (ae_restrict_mem hQm).and ((ae_all_iff.2 hb'ae).and hc'ae)
  refine (ae_restrict_of_ae_restrict_of_subset (parabolicCyl_subset_bot T) hall).mono ?_
  rintro z ⟨hz, hb, hc⟩
  exact ⟨(coeffExt_of_mem 0 hz).symm, fun i => (hb i).symm, hc.symm⟩

/-- **The spatially transported coefficients** are measurable and bounded. -/
theorem chart_spCoeff_bounds {a' : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b' : Fin d → ℝ × (Fin d → ℝ) → ℝ} {Ka₀ Kb₀ : ℝ}
    (ham : ∀ i j, Measurable fun z => a' z i j) (haK : ∀ z i j, |a' z i j| ≤ Ka₀)
    (hbm : ∀ i, Measurable (b' i)) (hbK : ∀ z i, |b' i z| ≤ Kb₀)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} (hΨm : Measurable Ψ)
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K : ℝ≥0} {M : ℝ}
    (hDΦ : LipschitzWith K DΦ) (hM : ∀ x, ‖DΦ x‖ ≤ M) :
    (∀ i j, Measurable fun z => spA a' Ψ DΦ z i j) ∧ (∀ i, Measurable (spB a' b' Ψ DΦ i)) ∧
      (∀ z i j, |spA a' Ψ DΦ z i j| ≤ (d : ℝ) * d * (Ka₀ * M ^ 2)) ∧
      ∀ z i, |spB a' b' Ψ DΦ i z| ≤ (d : ℝ) * (Kb₀ * M) + (d : ℝ) * d * (Ka₀ * K) :=
  ⟨measurable_spA ham hΨm hDΦ.continuous, fun i => measurable_spB ham hbm hΨm hDΦ.continuous i,
    abs_spA_le haK hM, fun z i => abs_spB_le haK hbK hM hDΦ z i⟩

/-- **Oscillation of `spA`.** -/
theorem abs_spA_sub_le {a' : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K : ℝ≥0} {M Ka εa : ℝ} (hM : ∀ x, ‖DΦ x‖ ≤ M) (hDΦ : LipschitzWith K DΦ)
    {z z' : ℝ × (Fin d → ℝ)}
    (ha : ∀ i j, |a' (spaceMap Ψ z) i j - a' (spaceMap Ψ z') i j| ≤ εa)
    (haK : ∀ i j, |a' (spaceMap Ψ z') i j| ≤ Ka) (k l : Fin d) :
    |spA a' Ψ DΦ z k l - spA a' Ψ DΦ z' k l| ≤
      (d : ℝ) * d * (εa * M ^ 2 + 2 * Ka * M * (K * ‖Ψ z.2 - Ψ z'.2‖)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  simp only [spA, Matrix.of_apply]
  exact abs_congrR_sub_le ha haK hM0 (fun i m => abs_dPhi_le hM i m _)
    (fun i m => abs_dPhi_le hM i m _) (fun i m => abs_dPhi_sub_le hDΦ i m _ _) k l

/-- **Oscillation of the flat coefficient** `a_F = pushA (spA a′ Ψ DΦ) (DinvFam DΦ̃ Φ̃)
(timeMap Φ̃)` around its value frozen at the anchor `timeMap Φ̃ w₀`. -/
theorem abs_pushA_spA_sub_le {Φs Φt Φt' : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦs : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₁ L₁ K₂ L₂ : ℝ≥0}
    {M₁ H₁ M₂ H₂ : ℝ} (hfam : IsC11Family Φs DΦs Φt K₁ L₁ M₁ H₁)
    (hfamI : IsC11Family (invFam Φs) (DinvFam DΦs Φs) Φt' K₂ L₂ M₂ H₂)
    {a' : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K : ℝ≥0} {M : ℝ} (hM : ∀ x, ‖DΦ x‖ ≤ M) (hDΦ : LipschitzWith K DΦ)
    {y w₀ : ℝ × (Fin d → ℝ)} {εa εx εs Ka : ℝ}
    (ha : ∀ i j, |a' (spaceMap Ψ (timeMap Φs y)) i j -
      a' (spaceMap Ψ (timeMap Φs w₀)) i j| ≤ εa)
    (haK : ∀ i j, |a' (spaceMap Ψ (timeMap Φs w₀)) i j| ≤ Ka)
    (hx : ‖Ψ (Φs y.1 y.2) - Ψ (Φs w₀.1 w₀.2)‖ ≤ εx)
    (hs : ‖DΦs w₀.1 w₀.2 - DΦs y.1 y.2‖ ≤ εs) (k l : Fin d) :
    |pushA (spA a' Ψ DΦ) (DinvFam DΦs Φs) (timeMap Φs) y k l -
        congrR (fun i j => spA a' Ψ DΦ (timeMap Φs w₀) i j)
          (fun i m => dPhiT (DinvFam DΦs Φs) i m (timeMap Φs w₀)) k l| ≤
      (d : ℝ) * d * (((d : ℝ) * d * (εa * M ^ 2 + 2 * Ka * M * (K * εx))) * M₂ ^ 2 +
        2 * ((d : ℝ) * d * (Ka * M ^ 2)) * M₂ * (L₁ * εs * L₁)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hKa : 0 ≤ Ka := (abs_nonneg _).trans (haK k k)
  have hεa : 0 ≤ εa := (abs_nonneg _).trans (ha k k)
  have ha₁ : ∀ i j, |spA a' Ψ DΦ (timeMap Φs y) i j - spA a' Ψ DΦ (timeMap Φs w₀) i j| ≤
      (d : ℝ) * d * (εa * M ^ 2 + 2 * Ka * M * (K * εx)) := by
    intro i j
    refine (abs_spA_sub_le hM hDΦ ha haK i j).trans ?_
    gcongr
    exact hx
  have ha₀ : ∀ i j, |spA a' Ψ DΦ (timeMap Φs w₀) i j| ≤ (d : ℝ) * d * (Ka * M ^ 2) := by
    intro i j
    simp only [spA, Matrix.of_apply]
    exact abs_congrR_le haK hM0 (fun i m => abs_dPhi_le hM i m _) i j
  have hJ : ‖DinvFam DΦs Φs (timeMap Φs y).1 (timeMap Φs y).2 -
      DinvFam DΦs Φs (timeMap Φs w₀).1 (timeMap Φs w₀).2‖ ≤ L₁ * εs * L₁ := by
    have := hfam.norm_DinvFam_sub_le_deriv y.1 w₀.1 (Φs y.1 y.2) (Φs w₀.1 w₀.2)
    rw [hfam.invFam_apply, hfam.invFam_apply] at this
    refine this.trans ?_
    gcongr
  exact abs_pushA_sub_le hfamI ha₁ ha₀ hJ k l

/-- `Σ_i D_mΨ^i(x) D_iΦ^k(Ψ x) = δ_{mk}` when `DΦ(Ψ x) ∘ DΨ(x) = id`. -/
theorem sum_dPhi_mul_dPhi_eq {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {x : Fin d → ℝ}
    (hinv : ∀ v, DΦ (Ψ x) (DΨ x v) = v) (m k : Fin d) :
    ∑ i, dPhi DΨ m i x * dPhi DΦ i k (Ψ x) = if m = k then 1 else 0 := by
  set v := DΨ x (Pi.single m 1) with hv
  have hsum : v = ∑ i, v i • (Pi.single i 1 : Fin d → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ∑ i, dPhi DΨ m i x * dPhi DΦ i k (Ψ x) = DΦ (Ψ x) v k := by
    conv_rhs => rw [hsum]
    simp [dPhi, map_sum, map_smul, Finset.sum_apply, hv]
  rw [h1, hv, hinv]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [Ne.symm hmk, hmk]

/-- **Ellipticity of the frozen matrix of one box.** If `a′` at the back-mapped anchor
`spaceMap Ψ z₀` is the elliptic matrix `A₀` and `DΦ(Ψ x) ∘ DΨ(x) = id` at `x = z₀.2`, with all
Jacobian entries bounded by `M₀ ≥ max(M₂, L₂)`, then the frozen flat matrix is in
`IsCh4Coeff (κ / (1 + d² M₀²)²)`. -/
theorem isCh4Coeff_frozen_chart (hd : 0 < d) {Φ' Φt' : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ' : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₂ L₂ : ℝ≥0} {M₂ H₂ : ℝ}
    (hfamI : IsC11Family Φ' DΦ' Φt' K₂ L₂ M₂ H₂) {κ : ℝ} (hκ : 0 < κ)
    {A₀ : Matrix (Fin d) (Fin d) ℝ} (hsymm : ∀ i j, A₀ i j = A₀ j i)
    (hell : ∀ ξ : Fin d → ℝ, κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A₀ i j * ξ i * ξ j ∧
      ∑ i, ∑ j, A₀ i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {a' : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {z₀ : ℝ × (Fin d → ℝ)}
    (ha : a' (spaceMap Ψ z₀) = A₀) (hinv : ∀ v, DΦ (Ψ z₀.2) (DΨ z₀.2 v) = v)
    {M₀ : ℝ} (hM₀ : 0 < M₀) (hR : ∀ i k, |dPhi DΦ i k (Ψ z₀.2)| ≤ M₀)
    (hQR : ∀ m i, |dPhi DΨ m i z₀.2| ≤ M₀) (hMM : M₂ ≤ M₀) (hLM : (L₂ : ℝ) ≤ M₀) :
    IsCh4Coeff (κ / (1 + (d : ℝ) * d * M₀ ^ 2) ^ 2) fun _ =>
      Matrix.of (congrR (fun i j => spA a' Ψ DΦ z₀ i j) (fun i m => dPhiT DΦ' i m z₀)) := by
  have hA : IsCh4Coeff κ fun _ => A₀ :=
    ⟨fun _ _ => aemeasurable_const, fun _ => hsymm, fun _ => hell⟩
  refine isCh4Coeff_pushA_frozen hd hfamI hκ hA hM₀ hR hQR (sum_dPhi_mul_dPhi_eq hinv) hMM hLM
    (a₁ := spA a' Ψ DΦ) (z₀ := z₀) fun i j => ?_
  simp [spA, ha]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
