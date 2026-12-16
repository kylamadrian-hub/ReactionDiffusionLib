/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Existence.Boundary
public import ReactionDiffusionLib.EllipticOblique.Internal.Damping.Estimate

/-!
# Existence for the elliptic oblique/Robin problem from the parabolic theorem

The existence part of clause (i) of `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p`
(existence part of `elliptic_obliqueRobin_W2p`).1–(i).6). The parabolic theorem
`ParabolicOblique.parabolic_obliqueRobin_W12p` with `T = 0`, `t`-independent lifted coefficients,
`λᴾ = λ − 1` and data `e^{−t}f(x)`, `e^{−t}g(x)` gives a unique solution `w` on
`Q₀ = (0, ∞) × Ω`. Uniqueness gives `e^{s}w(t + s, x) = w(t, x)` (`shift_ae_eq_of_unique`),
hence `w_t = −w` (`ut_ae_eq_neg_of_shift`); the time average `u = ∫_0^1 e^t w(t, ·) dt` is then
in `W^2_p(Ω)` (`isW2pSobolevOn_tavg`), solves `Lu − λu = f` (`tavg_equation`) and
`Bu − g ∈ W̊^1_p(Ω)` (`isW1pZeroOn_tavg`).

## Main statements

* `exists_solution_of_parabolic`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3, Section 9.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Existence

open MeasureTheory Filter Topology Set TauCeti.PDE ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.Krylov hiding gradNorm
open ReactionDiffusionLib.EllipticOblique.Internal
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The averaged boundary expression. -/
theorem tavg_boundary_ae {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩ : volume Ω ≠ ∞)
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) {w : ℝ × (Fin d → ℝ) → ℂ}
    {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : MemLp w p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))))
    (hwx : ∀ i, MemLp (wx i) p (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ)))) :
    tavg (fun z => opB (fun i y => β i (WithLp.toLp 2 y)) (fun y => γ (WithLp.toLp 2 y)) w wx z -
        expLift (fun y => g (WithLp.toLp 2 y)) z) =ᵐ[volume.restrict Ω]
      fun x => ∑ i, (β i x : ℂ) * tavg (wx i) x + (γ x : ℂ) * tavg w x - g x := by
  filter_upwards [ae_integrable_slice hp1 hΩm hΩ hw,
    ae_all_iff.2 fun i => ae_integrable_slice hp1 hΩm hΩ (hwx i)] with x hiw hiwx
  unfold tavg
  have e : ∀ t : ℝ, (Real.exp t : ℂ) * (opB (fun i y => β i (WithLp.toLp 2 y))
      (fun y => γ (WithLp.toLp 2 y)) w wx (t, WithLp.ofLp x) -
        expLift (fun y => g (WithLp.toLp 2 y)) (t, WithLp.ofLp x)) =
      (∑ i, (β i x : ℂ) * ((Real.exp t : ℂ) * wx i (t, WithLp.ofLp x)) +
        (γ x : ℂ) * ((Real.exp t : ℂ) * w (t, WithLp.ofLp x))) - g x := fun t => by
    simp only [opB, expLift]
    rw [mul_sub, mul_add, Finset.mul_sum]
    have h1 : (Real.exp t : ℂ) * ((Real.exp (-t) : ℂ) * g (WithLp.toLp 2 (WithLp.ofLp x))) =
        g x := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    rw [h1]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  simp only [e]
  set μ := volume.restrict (Ioo (0 : ℝ) 1)
  have i1 : Integrable (fun t => ∑ i, (β i x : ℂ) * ((Real.exp t : ℂ) * wx i (t, WithLp.ofLp x)))
      μ := integrable_finsetSum _ fun i _ => (hiwx i).const_mul _
  have i2 : Integrable (fun t => (γ x : ℂ) * ((Real.exp t : ℂ) * w (t, WithLp.ofLp x))) μ :=
    hiw.const_mul _
  have i12 : Integrable (fun t => ∑ i, (β i x : ℂ) * ((Real.exp t : ℂ) * wx i (t, WithLp.ofLp x))
      + (γ x : ℂ) * ((Real.exp t : ℂ) * w (t, WithLp.ofLp x))) μ := i1.add i2
  rw [integral_sub i12 (integrable_const _), integral_add i1 i2,
    integral_finsetSum _ fun i _ => (hiwx i).const_mul _]
  simp [μ, integral_const_mul]

theorem liftE_expW_one (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    liftE (Ch04c.expW 1) f = expLift (fun y => f (WithLp.toLp 2 y)) := by
  funext z
  simp [liftE, expLift, Ch04c.expW]

/-- **Existence for the elliptic oblique/Robin problem**, derived from the parabolic
theorem. Same binders as `elliptic_obliqueRobin_W2p`. -/
theorem exists_solution_of_parabolic (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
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
    (hβ_lip : ∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i x - β i y| ≤ L * dist x y)
    (hγ_lip : ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ x - γ y| ≤ L * dist x y)
    (hobl : ∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f p (volume.restrict Ω) →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          ∃ u Du D2u, IsW2pSobolevOn p Ω u Du D2u ∧
            (∀ᵐ x ∂(volume.restrict Ω),
              ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x + ∑ i, (b i x : ℂ) * Du i x +
                (c x : ℂ) * u x - (lam : ℂ) * u x = f x) ∧
            IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpt : p ≠ ∞ := hp'.ne
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hΩv : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  -- bounds for `β`, `γ` on `Ω̄` (as in `Internal.estimate_of_parabolic`)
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
  refine ⟨lam0 + 1, by linarith, fun lam hlam f hf g Dg hg => ?_⟩
  have hlamP : lam0 ≤ lam - 1 := by linarith
  have hwgt := Ch04c.isWeight_expW one_pos hp0 hpt
  have hF : MemLp (liftE (Ch04c.expW 1) f) p
      (volume.restrict (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))) :=
    memLp_liftE hp0 hpt hΩm (Ch04c.continuous_expW 1) hwgt.memLp hf
  have hG := isLiftClassG_liftE hp0 hpt hΩm hwgt (contDiff_expW 1) hg
  obtain ⟨w, wt, wx, wxx, hw, heq, hbd, huniq⟩ :=
    (hP ((0 : ℝ) : WithBot ℝ) (lam - 1) hlamP).1 _ hF _ _ _ hG
  rw [liftE_expW_one] at heq hbd
  -- shift invariance and `w_t = −w`
  have hshift : ∀ s : ℝ, 0 ≤ s → (fun z => (Real.exp s : ℂ) * w (z + tshift s)) =ᵐ[volume.restrict
      (parabolicCyl Ω ((0 : ℝ) : WithBot ℝ))] w := fun s hs =>
    shift_ae_eq_of_unique hp1 hpt (fun y => a (WithLp.toLp 2 y))
      (fun i y => b i (WithLp.toLp 2 y)) (fun y => c (WithLp.toLp 2 y))
      (fun i y => β i (WithLp.toLp 2 y)) (fun y => γ (WithLp.toLp 2 y)) (lam - 1)
      (fun y => f (WithLp.toLp 2 y)) (fun y => g (WithLp.toLp 2 y)) hw heq hbd
      (fun u' ut' ux' uxx' h1 h2 h3 => huniq u' ut' ux' uxx' h1
        (by rw [liftE_expW_one]; exact h2) (by rw [liftE_expW_one]; exact h3)) hs
  have hwt := ut_ae_eq_neg_of_shift hp1 hΩo hw hshift
  refine ⟨tavg w, fun i => tavg (wx i), fun i j => tavg (wxx i j),
    isW2pSobolevOn_tavg hp1 hpt hΩo hΩb hw, ?_, ?_⟩
  · exact tavg_equation hp1 hΩm hΩv a b c lam f hw hwt heq
  · have h1 := isW1pZeroOn_tavg hp1 hpt hΩo hΩb hbd
    exact ReactionDiffusionLib.EllipticOblique.Existence.IsW1pZeroOn.congr_ae h1
      (tavg_boundary_ae hp1 hΩm hΩv β γ g hw.1 hw.2.2.1)

end ReactionDiffusionLib.EllipticOblique.Existence

end
