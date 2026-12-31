/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Damping.Data
public import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinW12p
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import ReactionDiffusionLib.EllipticOblique.Internal.Damping.Estimate
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCBoundary
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.OscLift
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Bounded imaginary parts from the parabolic estimate

Let `u + i w` satisfy `a^{ij}D_{ij}φ + b^iD_iφ + cφ = −μφ` in `Ω` (`μ = α + iτ`), with the
oblique/Robin condition `β^iD_iφ + γφ ∈ W̊^1_p(Ω)`. The function `W(t, x) = ζ(t) e^{iτt} φ(x)`
on `(0, ∞) × Ω` (`ζ` a fixed bump supported in `[1, 3]`) satisfies
`W_t + a^{ij}D_{ij}W + b^iD_iW + cW − λW = (ζ' − (α + λ)ζ) e^{iτt} φ`: the terms in `τ` cancel.
The parabolic estimate (ii) of `ParabolicOblique.parabolic_obliqueRobin_W12p` (boundary datum
`g = 0`), `‖W_t‖ ≤ N ‖W_t + LW − λW‖`, and `|W_t| ≥ |τ| |ζ| |φ|`, with all `L_p` norms on the
cylinder factorised, give `|τ| ‖ζ‖ ≤ N (‖ζ'‖ + |α + λ₀| ‖ζ‖)`, hence `|τ| ≤ C (1 + |α|)`.

## Main statements

* `exists_im_bound_of_parabolic`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3 (elliptic estimates from parabolic ones).
* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6.
-/

public section

open MeasureTheory Filter Topology Set TauCeti.PDE ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.Krylov hiding gradNorm
open ReactionDiffusionLib.EllipticOblique ReactionDiffusionLib.EllipticOblique.Internal
open Complex (I)
open scoped ENNReal NNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {d : ℕ}

/-- Linearity of `Σ βᵢ Xᵢ` in the combination `C f − S g + i (S f + C g)`. -/
theorem sum_comb (β : Fin d → ℂ) (C S : ℂ) (f g : Fin d → ℂ) :
    ∑ i, β i * (C * f i + -1 * (S * g i) + I * (S * f i + C * g i)) =
      C * ∑ i, β i * f i + -1 * (S * ∑ i, β i * g i) +
        I * (S * ∑ i, β i * f i + C * ∑ i, β i * g i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Linearity of `Σ Aᵢⱼ Xᵢⱼ` in the combination `C f − S g + i (S f + C g)`. -/
theorem sum2_comb (A : Fin d → Fin d → ℂ) (C S : ℂ) (f g : Fin d → Fin d → ℂ) :
    ∑ i, ∑ j, A i j * (C * f i j + -1 * (S * g i j) + I * (S * f i j + C * g i j)) =
      C * ∑ i, ∑ j, A i j * f i j + -1 * (S * ∑ i, ∑ j, A i j * g i j) +
        I * (S * ∑ i, ∑ j, A i j * f i j + C * ∑ i, ∑ j, A i j * g i j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem exp_mul_I_eq (θ : ℝ) :
    Complex.exp (θ * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The operator identity: with `μ = α + iτ`, the `τ`-terms cancel. -/
theorem op_eq (ζ ζ' τ α lam θ : ℝ) (A2u A2w B1u B1w c0 U V : ℂ)
    (hu : A2u + B1u + c0 * U = -(α : ℂ) * U + (τ : ℂ) * V)
    (hv : A2w + B1w + c0 * V = -(τ : ℂ) * U - (α : ℂ) * V) :
    ((ζ' * Real.cos θ - τ * (ζ * Real.sin θ) : ℝ) : ℂ) * U +
        -1 * (((ζ' * Real.sin θ + τ * (ζ * Real.cos θ) : ℝ) : ℂ) * V) +
        I * (((ζ' * Real.sin θ + τ * (ζ * Real.cos θ) : ℝ) : ℂ) * U +
          ((ζ' * Real.cos θ - τ * (ζ * Real.sin θ) : ℝ) : ℂ) * V) +
      (((ζ * Real.cos θ : ℝ) : ℂ) * A2u + -1 * (((ζ * Real.sin θ : ℝ) : ℂ) * A2w) +
        I * (((ζ * Real.sin θ : ℝ) : ℂ) * A2u + ((ζ * Real.cos θ : ℝ) : ℂ) * A2w)) +
      (((ζ * Real.cos θ : ℝ) : ℂ) * B1u + -1 * (((ζ * Real.sin θ : ℝ) : ℂ) * B1w) +
        I * (((ζ * Real.sin θ : ℝ) : ℂ) * B1u + ((ζ * Real.cos θ : ℝ) : ℂ) * B1w)) +
      c0 * (((ζ * Real.cos θ : ℝ) : ℂ) * U + -1 * (((ζ * Real.sin θ : ℝ) : ℂ) * V) +
        I * (((ζ * Real.sin θ : ℝ) : ℂ) * U + ((ζ * Real.cos θ : ℝ) : ℂ) * V)) -
      (lam : ℂ) * (((ζ * Real.cos θ : ℝ) : ℂ) * U + -1 * (((ζ * Real.sin θ : ℝ) : ℂ) * V) +
        I * (((ζ * Real.sin θ : ℝ) : ℂ) * U + ((ζ * Real.cos θ : ℝ) : ℂ) * V)) =
      ((ζ' - (α + lam) * ζ : ℝ) : ℂ) * (Complex.exp (θ * I) * (U + I * V)) := by
  rw [exp_mul_I_eq]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add]
  linear_combination ((ζ : ℂ) * Real.cos θ + I * ((ζ : ℂ) * Real.sin θ)) * hu +
    (-((ζ : ℂ) * Real.sin θ) + I * ((ζ : ℂ) * Real.cos θ)) * hv +
    (-(((ζ' : ℂ) - ((α : ℂ) + lam) * ζ) * Real.sin θ * V)) * Complex.I_sq

/-- The time derivative of `ζ(t) e^{iτt} φ(x)` has modulus at least `|τ| |ζ| |φ|`. -/
theorem le_norm_wt (ζ ζ' τ θ : ℝ) (U V : ℂ) :
    |τ * ζ| * ‖U + I * V‖ ≤
      ‖((ζ' * Real.cos θ - τ * (ζ * Real.sin θ) : ℝ) : ℂ) * U +
          -1 * (((ζ' * Real.sin θ + τ * (ζ * Real.cos θ) : ℝ) : ℂ) * V) +
          I * (((ζ' * Real.sin θ + τ * (ζ * Real.cos θ) : ℝ) : ℂ) * U +
            ((ζ' * Real.cos θ - τ * (ζ * Real.sin θ) : ℝ) : ℂ) * V)‖ := by
  have e : ((ζ' * Real.cos θ - τ * (ζ * Real.sin θ) : ℝ) : ℂ) * U +
          -1 * (((ζ' * Real.sin θ + τ * (ζ * Real.cos θ) : ℝ) : ℂ) * V) +
          I * (((ζ' * Real.sin θ + τ * (ζ * Real.cos θ) : ℝ) : ℂ) * U +
            ((ζ' * Real.cos θ - τ * (ζ * Real.sin θ) : ℝ) : ℂ) * V) =
      ((ζ' : ℂ) + I * ((τ * ζ : ℝ) : ℂ)) * (Complex.exp (θ * I) * (U + I * V)) := by
    rw [exp_mul_I_eq]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add]
    linear_combination (-((τ : ℂ) * ζ * (Real.sin θ * U + Real.cos θ * V) +
      ((ζ' : ℂ) + I * (τ * ζ)) * Real.sin θ * V)) * Complex.I_sq
  rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  gcongr
  have := Complex.abs_im_le_norm ((ζ' : ℂ) + I * ((τ * ζ : ℝ) : ℂ))
  simpa using this

/-- **Bounded imaginary parts, from the parabolic estimate.** For the elliptic data of
`EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier` (with `β`, `γ` Lipschitz on `Ω̄`), there
is `C` such that: if `u, w ∈ W^2_p(Ω)` (Krylov) satisfy `a^{ij}D_{ij}u + b^iD_iu + cu = −αu + τw`,
`a^{ij}D_{ij}w + b^iD_iw + cw = −τu − αw` a.e. (that is, `φ = u + iw` solves the equation with
`−μφ`, `μ = α + iτ`), `β^iD_iu + γu`, `β^iD_iw + γw ∈ W̊^1_p(Ω)`, and `u + iw ≠ 0` in `L_p(Ω)`,
then `|τ| ≤ C (1 + |α|)`. -/
theorem exists_im_bound_of_parabolic (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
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
    ∃ C : ℝ, ∀ (u w : EuclideanSpace ℝ (Fin d) → ℂ)
      (Du Dw : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
      (D2u D2w : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ) (α τ : ℝ),
      IsW2pSobolevOn p Ω u Du D2u → IsW2pSobolevOn p Ω w Dw D2w →
      IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x) →
      IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Dw i x + (γ x : ℂ) * w x) →
      (∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
        ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x = -(α : ℂ) * u x + (τ : ℂ) * w x) →
      (∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, (a x i j : ℂ) * D2w i j x +
        ∑ i, (b i x : ℂ) * Dw i x + (c x : ℂ) * w x = -(τ : ℂ) * u x - (α : ℂ) * w x) →
      eLpNorm (fun x => u x + I * w x) p (volume.restrict Ω) ≠ 0 →
      |τ| ≤ C * (1 + |α|) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpt : p ≠ ∞ := hp'.ne
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  -- bounds for `β`, `γ` on `Ω̄`
  choose Cβ hCβ using fun i => exists_bound_of_lip hΩb (hβ_lip i)
  obtain ⟨Cγ, hCγ⟩ := exists_bound_of_lip hΩb hγ_lip
  set K' : ℝ := K + ∑ i, |Cβ i| + |Cγ| with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hKK' : K ≤ K' := by
    have : 0 ≤ ∑ i, |Cβ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith [abs_nonneg Cγ]
  have hmapsc : ∀ z ∈ closure (parabolicCyl Ω ⊥), WithLp.toLp 2 z.2 ∈ closure Ω := fun z hz =>
    map_mem_closure (f := fun z : ℝ × (Fin d → ℝ) => WithLp.toLp 2 z.2) continuous_toLp_snd' hz
      fun w hw => hw.2
  have hqmp := quasiMeasurePreserving_toLp_snd hΩm (⊥ : WithBot ℝ)
  -- the parabolic theorem for the `t`-independent lifts
  obtain ⟨lam0, hlam0, N, hP⟩ := parabolic_obliqueRobin_W12p d hd hp hp' hΩ hκ hK'0 hδ
    (θ := 1) (by norm_num)
    (fun z => a (WithLp.toLp 2 z.2)) (fun i z => b i (WithLp.toLp 2 z.2))
    (fun z => c (WithLp.toLp 2 z.2)) (fun i z => β i (WithLp.toLp 2 z.2))
    (fun z => γ (WithLp.toLp 2 z.2))
    (fun z hz i j => ha_symm _ hz.2 i j) (fun z hz ξ => ha_ell _ hz.2 ξ)
    (uniformContinuousOn_lift_of_continuousOn hΩb ha_cont)
    (fun i => (hb_meas i).comp_quasiMeasurePreserving hqmp)
    (fun i z hz => (hb_bdd i _ hz.2).trans hKK')
    (hc_meas.comp_quasiMeasurePreserving hqmp)
    (fun z hz => (hc_bdd _ hz.2).trans hKK')
    (fun i => by
      obtain ⟨L, hL⟩ := hβ_lip i
      exact ⟨L, fun t x hx y hy => by simpa using hL x hx y hy⟩)
    (fun i => ⟨0, fun t s x hx => by simp⟩)
    (fun i z hz => by
      refine (hCβ i _ (hmapsc z hz)).trans ((le_abs_self _).trans ?_)
      have h1 : |Cβ i| ≤ ∑ j, |Cβ j| :=
        Finset.single_le_sum (f := fun j => |Cβ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
      linarith [abs_nonneg Cγ])
    (by
      obtain ⟨L, hL⟩ := hγ_lip
      exact ⟨L, fun t x hx y hy => by simpa using hL x hx y hy⟩)
    ⟨0, fun t s x hx => by simp⟩
    (fun z hz => by
      refine (hCγ _ (hmapsc z hz)).trans ((le_abs_self _).trans ?_)
      have : 0 ≤ ∑ i, |Cβ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith)
    (fun t x hx => by simpa using hobl x hx)
  -- the fixed bump and its norms on `(0, ∞)`
  set T : WithBot ℝ := ((0 : ℝ) : WithBot ℝ) with hTdef
  have hT : halfLine T = Ioi 0 := Ch04c.halfLine_coe 0
  set ζ : ℝ → ℝ := (oscBump : ℝ → ℝ) with hζdef
  set ζ' : ℝ → ℝ := deriv (oscBump : ℝ → ℝ) with hζ'def
  have hζc : Continuous ζ := contDiff_oscBump.continuous
  have hζ'c : Continuous ζ' := contDiff_oscBump.continuous_deriv (by simp)
  have hζs : HasCompactSupport ζ := oscBump.hasCompactSupport
  have hζ's : HasCompactSupport ζ' := oscBump.hasCompactSupport.deriv
  set Z := eLpNorm ζ p (volume.restrict (halfLine T)) with hZ
  set Z' := eLpNorm ζ' p (volume.restrict (halfLine T)) with hZ'
  have hZt : Z ≠ ∞ := ((hζc.memLp_of_hasCompactSupport hζs).restrict _).eLpNorm_lt_top.ne
  have hZ't : Z' ≠ ∞ := ((hζ'c.memLp_of_hasCompactSupport hζ's).restrict _).eLpNorm_lt_top.ne
  have hZ0 : Z ≠ 0 := by
    intro h0
    rw [hZ, eLpNorm_eq_zero_iff hp0, hT] at h0
    have h2 := Measure.eqOn_open_of_ae_eq h0 isOpen_Ioi hζc.continuousOn
      continuousOn_const (show (2 : ℝ) ∈ Ioi 0 by norm_num)
    have h1 : ζ 2 = 1 :=
      oscBump.one_of_mem_closedBall (Metric.mem_closedBall_self oscBump.rIn_pos.le)
    rw [h1] at h2
    exact one_ne_zero h2
  set z := Z.toReal with hz
  set z' := Z'.toReal with hz'
  have hzpos : 0 < z := ENNReal.toReal_pos hZ0 hZt
  have hz'0 : 0 ≤ z' := ENNReal.toReal_nonneg
  have hN0 : (0 : ℝ) ≤ N := N.coe_nonneg
  refine ⟨N * (z' / z + lam0) + N, fun u w Du Dw D2u D2w α τ hu hw hBu hBw heu hew hφ0 => ?_⟩
  -- the lift `W = ζ(t) e^{iτt} (u + iw)`
  have hwC := isWeight_oscC (p := p) (T := T) τ
  have hwS := isWeight_oscS (p := p) (T := T) τ
  have hW := ((isW12pSobolev_liftE hp0 hpt hΩm hwC hu).add
    ((isW12pSobolev_liftE hp0 hpt hΩm hwS hw).const_smul (-1))).add
    (((isW12pSobolev_liftE hp0 hpt hΩm hwS hu).add
      (isW12pSobolev_liftE hp0 hpt hΩm hwC hw)).const_smul I)
  have hsC : tsupport (oscC τ) ⊆ Ioi 0 := (tsupport_oscC_subset τ).trans tsupport_oscBump
  have hsS : tsupport (oscS τ) ⊆ Ioi 0 := (tsupport_oscS_subset τ).trans tsupport_oscBump
  have k1 := isW01pZero_liftE_of_tsupport hp1 hpt hΩo (contDiff_oscC τ)
    (hasCompactSupport_oscC τ) hsC hBu
  have k2 := isW01pZero_liftE_of_tsupport hp1 hpt hΩo (contDiff_oscS τ)
    (hasCompactSupport_oscS τ) hsS hBw
  have k3 := isW01pZero_liftE_of_tsupport hp1 hpt hΩo (contDiff_oscS τ)
    (hasCompactSupport_oscS τ) hsS hBu
  have k4 := isW01pZero_liftE_of_tsupport hp1 hpt hΩo (contDiff_oscC τ)
    (hasCompactSupport_oscC τ) hsC hBw
  have hBW := BoundaryStraightening.IsW01pZero.add
    (BoundaryStraightening.IsW01pZero.add k1 (isW01pZero_const_smul k2 (-1)))
    (isW01pZero_const_smul (BoundaryStraightening.IsW01pZero.add k3 k4) I)
  have hBW' : IsW01pZero p (parabolicCyl Ω T) (fun z =>
      ∑ i, (β i (WithLp.toLp 2 z.2) : ℂ) *
        ((fun i => liftE (oscC τ) (Du i)) + (-1 : ℂ) • (fun i => liftE (oscS τ) (Dw i)) +
          I • ((fun i => liftE (oscS τ) (Du i)) + fun i => liftE (oscC τ) (Dw i))) i z +
      (γ (WithLp.toLp 2 z.2) : ℂ) *
        (liftE (oscC τ) u + (-1 : ℂ) • liftE (oscS τ) w +
          I • (liftE (oscS τ) u + liftE (oscC τ) w)) z - (0 : ℝ × (Fin d → ℝ) → ℂ) z) := by
    convert hBW using 1
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftE, Pi.zero_apply, sub_zero,
      sum_comb]
    ring
  have est := (hP T lam0 le_rfl).2 _ _ _ _ hW 0 0 (fun _ => 0)
    (ParabolicOblique.Assembly.isLiftClassG_zero p _) hBW'
  have hg0 : gradNorm (fun _ : Fin d => (0 : ℝ × (Fin d → ℝ) → ℂ)) = 0 := by
    funext z; simp [gradNorm]
  simp only [hg0, eLpNorm_zero, mul_zero, add_zero] at est
  set Wt := liftE (oscC' τ) u + (-1 : ℂ) • liftE (oscS' τ) w +
    I • (liftE (oscS' τ) u + liftE (oscC' τ) w) with hWt
  have hest : eLpNorm Wt p (volume.restrict (parabolicCyl Ω T)) ≤ (N : ℝ≥0∞) *
      eLpNorm (fun z => Wt z +
        ∑ i, ∑ j, (a (WithLp.toLp 2 z.2) i j : ℂ) *
          ((fun i j => liftE (oscC τ) (D2u i j)) +
              (-1 : ℂ) • (fun i j => liftE (oscS τ) (D2w i j)) +
            I • ((fun i j => liftE (oscS τ) (D2u i j)) +
              fun i j => liftE (oscC τ) (D2w i j))) i j z +
        ∑ i, (b i (WithLp.toLp 2 z.2) : ℂ) *
          ((fun i => liftE (oscC τ) (Du i)) + (-1 : ℂ) • (fun i => liftE (oscS τ) (Dw i)) +
            I • ((fun i => liftE (oscS τ) (Du i)) + fun i => liftE (oscC τ) (Dw i))) i z +
        (c (WithLp.toLp 2 z.2) : ℂ) *
          (liftE (oscC τ) u + (-1 : ℂ) • liftE (oscS τ) w +
            I • (liftE (oscS τ) u + liftE (oscC τ) w)) z -
        (lam0 : ℂ) * (liftE (oscC τ) u + (-1 : ℂ) • liftE (oscS τ) w +
            I • (liftE (oscS τ) u + liftE (oscC τ) w)) z) p
        (volume.restrict (parabolicCyl Ω T)) :=
    le_trans (le_add_right (le_add_right (le_add_right le_rfl))) est
  -- norms on the cylinder
  set φ : EuclideanSpace ℝ (Fin d) → ℂ := fun x => u x + I * w x with hφdef
  have hφm : MemLp φ p (volume.restrict Ω) := hu.1.add (hw.1.const_mul I)
  have hΦt : eLpNorm φ p (volume.restrict Ω) ≠ ∞ := hφm.eLpNorm_lt_top.ne
  set Ψ : ℝ → ℝ := fun t => ζ' t - (α + lam0) * ζ t with hΨdef
  have hΨc : Continuous Ψ := hζ'c.sub (continuous_const.mul hζc)
  have hqmp := quasiMeasurePreserving_toLp_snd hΩm T
  have hRHS : eLpNorm (fun z => Wt z +
        ∑ i, ∑ j, (a (WithLp.toLp 2 z.2) i j : ℂ) *
          ((fun i j => liftE (oscC τ) (D2u i j)) +
              (-1 : ℂ) • (fun i j => liftE (oscS τ) (D2w i j)) +
            I • ((fun i j => liftE (oscS τ) (D2u i j)) +
              fun i j => liftE (oscC τ) (D2w i j))) i j z +
        ∑ i, (b i (WithLp.toLp 2 z.2) : ℂ) *
          ((fun i => liftE (oscC τ) (Du i)) + (-1 : ℂ) • (fun i => liftE (oscS τ) (Dw i)) +
            I • ((fun i => liftE (oscS τ) (Du i)) + fun i => liftE (oscC τ) (Dw i))) i z +
        (c (WithLp.toLp 2 z.2) : ℂ) *
          (liftE (oscC τ) u + (-1 : ℂ) • liftE (oscS τ) w +
            I • (liftE (oscS τ) u + liftE (oscC τ) w)) z -
        (lam0 : ℂ) * (liftE (oscC τ) u + (-1 : ℂ) • liftE (oscS τ) w +
            I • (liftE (oscS τ) u + liftE (oscC τ) w)) z) p
        (volume.restrict (parabolicCyl Ω T)) =
      eLpNorm Ψ p (volume.restrict (halfLine T)) * eLpNorm φ p (volume.restrict Ω) := by
    have hG : AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => (Ψ z.1 : ℂ) *
        (Complex.exp (((τ * z.1 : ℝ) : ℂ) * I) * φ (WithLp.toLp 2 z.2)))
        (volume.restrict (parabolicCyl Ω T)) := by
      have h1 : Continuous fun z : ℝ × (Fin d → ℝ) =>
          (Ψ z.1 : ℂ) * Complex.exp (((τ * z.1 : ℝ) : ℂ) * I) :=
        (Complex.continuous_ofReal.comp (hΨc.comp continuous_fst)).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_fst)).mul continuous_const))
      have h2 := aestronglyMeasurable_comp_toLp_snd hΩm T hφm.aestronglyMeasurable
      refine (h1.aestronglyMeasurable.mul h2).congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.mul_apply, mul_assoc]
    rw [eLpNorm_congr_ae (g := fun z : ℝ × (Fin d → ℝ) => (Ψ z.1 : ℂ) *
        (Complex.exp (((τ * z.1 : ℝ) : ℂ) * I) * φ (WithLp.toLp 2 z.2))) ?_]
    · refine eLpNorm_prod_eqE hp0 hpt hΩm T hΨc.aestronglyMeasurable hφm.aestronglyMeasurable hG
        fun z => ?_
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    · filter_upwards [hqmp.tendsto_ae.eventually heu, hqmp.tendsto_ae.eventually hew] with z h1 h2
      simp only [hWt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftE, oscC, oscS, oscC', oscS']
      simp only [sum2_comb]
      simp only [sum_comb]
      exact op_eq _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
  have hLHS : ENNReal.ofReal |τ| * Z * eLpNorm φ p (volume.restrict Ω) ≤
      eLpNorm Wt p (volume.restrict (parabolicCyl Ω T)) := by
    have hm : AEStronglyMeasurable (liftE (fun t => τ * ζ t) φ)
        (volume.restrict (parabolicCyl Ω T)) :=
      aestronglyMeasurable_liftE hΩm T (continuous_const.mul hζc) hφm.aestronglyMeasurable
    have e1 : eLpNorm (liftE (fun t => τ * ζ t) φ) p (volume.restrict (parabolicCyl Ω T)) =
        eLpNorm (fun t => τ * ζ t) p (volume.restrict (halfLine T)) *
          eLpNorm φ p (volume.restrict Ω) :=
      eLpNorm_liftE hp0 hpt hΩm T (continuous_const.mul hζc) hφm.aestronglyMeasurable
    have e2 : eLpNorm (fun t => τ * ζ t) p (volume.restrict (halfLine T)) =
        ENNReal.ofReal |τ| * Z := by
      rw [show (fun t => τ * ζ t) = τ • ζ from rfl, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    rw [← e2, ← e1]
    refine eLpNorm_mono hm fun z => ?_
    simp only [hWt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftE, oscC', oscS', norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have := le_norm_wt (ζ z.1) (ζ' z.1) τ (τ * z.1) (u (WithLp.toLp 2 z.2))
      (w (WithLp.toLp 2 z.2))
    rw [abs_mul] at this
    exact this
  have hΨ : eLpNorm Ψ p (volume.restrict (halfLine T)) ≤
      Z' + ENNReal.ofReal |α + lam0| * Z := by
    refine (eLpNorm_sub_le (f := ζ') (g := fun t => (α + lam0) * ζ t) hp1).trans ?_
    rw [show (fun t => (α + lam0) * ζ t) = (α + lam0) • ζ from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal_abs]
  -- conclusion
  have hmain : eLpNorm φ p (volume.restrict Ω) * (ENNReal.ofReal |τ| * Z) ≤
      eLpNorm φ p (volume.restrict Ω) * ((N : ℝ≥0∞) * (Z' + ENNReal.ofReal |α + lam0| * Z)) := by
    calc eLpNorm φ p (volume.restrict Ω) * (ENNReal.ofReal |τ| * Z)
        = ENNReal.ofReal |τ| * Z * eLpNorm φ p (volume.restrict Ω) := by ring
      _ ≤ (N : ℝ≥0∞) * (eLpNorm Ψ p (volume.restrict (halfLine T)) *
          eLpNorm φ p (volume.restrict Ω)) := (hLHS.trans hest).trans_eq (by rw [hRHS])
      _ ≤ (N : ℝ≥0∞) * ((Z' + ENNReal.ofReal |α + lam0| * Z) *
          eLpNorm φ p (volume.restrict Ω)) := by gcongr
      _ = _ := by ring
  have h2 := (ENNReal.mul_le_mul_iff_right hφ0 hΦt).1 hmain
  have hfin : (N : ℝ≥0∞) * (Z' + ENNReal.ofReal |α + lam0| * Z) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨hZ't, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZt⟩)
  have h3 := ENNReal.toReal_mono hfin h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_add hZ't (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZt), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.coe_toReal] at h3
  rw [← hz, ← hz'] at h3
  have habs : |α + lam0| ≤ |α| + lam0 := (abs_add_le α lam0).trans (by rw [abs_of_pos hlam0])
  have hC : (N * (z' / z + lam0) + N) * z = N * z' + N * lam0 * z + N * z := by
    field_simp
  have key : |τ| * z ≤ (N * (z' / z + lam0) + N) * (1 + |α|) * z := by
    have e : (N * (z' / z + lam0) + N) * (1 + |α|) * z =
        (N * z' + N * lam0 * z + N * z) * (1 + |α|) := by rw [mul_right_comm, hC]
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg hN0 hzpos.le) (sub_nonneg.2 habs),
      mul_nonneg (abs_nonneg α) (mul_nonneg hN0 hz'0),
      mul_nonneg (abs_nonneg α) (mul_nonneg (mul_nonneg hN0 hlam0.le) hzpos.le),
      mul_nonneg (abs_nonneg α) (mul_nonneg hN0 hzpos.le), mul_nonneg hN0 hzpos.le,
      mul_nonneg hN0 hlam0.le]
  exact le_of_mul_le_mul_right key hzpos

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
