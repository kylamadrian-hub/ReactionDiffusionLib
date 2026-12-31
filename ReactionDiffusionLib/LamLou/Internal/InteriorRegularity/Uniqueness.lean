/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Hopf
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# A strong solution agrees with a classical solution having the same data

Let `B` be a bounded open set, `L₀ = aⁱʲDᵢⱼ + bⁱDᵢ` satisfy (9.47) in `B`, `w ∈ W^{2,n}(B)` be
continuous on `B̄`, and `u ∈ C²(B) ∩ C⁰(B̄)` have bounded first and second derivatives in `B`. If
`L₀ w = L₀ u` almost everywhere in `B` and `w = u` on `∂B`, then `w = u` in `B`: the weak maximum
principle for strong solutions (Gilbarg–Trudinger, Theorem 9.1, here through the weak Harnack
inequality, `ReactionDiffusionLib.LamLou.StrongMax.nonpos_of_strongOp_nonneg`) applies to
`±(w − u)`.

## Main statements

* `hasW2pWeakDerivs_classD`: a `C²` function with bounded derivatives in a bounded open set `B`
  belongs to `W^{2,p}(B)`, with its classical derivatives.
* `eqOn_of_strongOp_eq_nonDivergenceOp`: the uniqueness statement above.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Theorem 9.1 and Theorem 9.22.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.InteriorRegularity

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- A bounded function continuous on a bounded open set `B` is in `Lᵖ(B)`. -/
theorem memLp_of_continuousOn_of_bound {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B)
    (hBb : Bornology.IsBounded B) {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f B) {M : ℝ} (hM : ∀ x ∈ B, |f x| ≤ M) :
    MemLp f p (volume.restrict B) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBb.measure_lt_top.ne
  refine MemLp.of_bound (hf.aestronglyMeasurable hB.measurableSet) M ?_
  exact (ae_restrict_iff' hB.measurableSet).2 (Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs]; exact hM x hx)

/-- **`W^{2,p}` data of a `C²` function with bounded derivatives** on a bounded open set, with the
classical derivatives. -/
theorem hasW2pWeakDerivs_classD {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsOpen B)
    (hBb : Bornology.IsBounded B) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u B) {M : ℝ}
    (hM : ∀ x ∈ B, |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M) :
    HasW2pWeakDerivs B p u (classD u) (classD2 u) := by
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) B := hu.fderiv_of_isOpen hB (by norm_num)
  have hDc : ContinuousOn (fderiv ℝ u) B := hu1.continuousOn
  have hD2c : ContinuousOn (fderiv ℝ (fderiv ℝ u)) B :=
    hu1.continuousOn_fderiv_of_isOpen hB le_rfl
  have hc1 : ∀ i, ContinuousOn (classD u i) B := fun i =>
    hDc.clm_apply continuousOn_const
  have hc2 : ∀ i j, ContinuousOn (classD2 u i j) B := fun i j =>
    (hD2c.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hdiff : ∀ x ∈ B, DifferentiableAt ℝ u x := fun x hx =>
    (hu.differentiableOn (by norm_num) x hx).differentiableAt (hB.mem_nhds hx)
  have hdiff1 : ∀ x ∈ B, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx =>
    (hu1.differentiableOn (by norm_num) x hx).differentiableAt (hB.mem_nhds hx)
  have hsymm : ∀ x ∈ B, ∀ v w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v := fun x hx v w =>
    ((hu.contDiffAt (hB.mem_nhds hx)).isSymmSndFDerivAt (by simp)) v w
  refine PrincipalEigen.hasW2pWeakDerivs_of_hasWeakLineDerivOn hB hp
    (memLp_of_continuousOn_of_bound hB hBb hu.continuousOn fun x hx => (hM x hx).1)
    (fun i => memLp_of_continuousOn_of_bound (M := M) hB hBb (hc1 i) fun x hx => ?_)
    (fun i j => memLp_of_continuousOn_of_bound (M := M) hB hBb (hc2 i j)
      fun x hx => ?_)
    (fun i => ?_) (fun i j => ?_)
  · calc |classD u i x| = ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ := rfl
      _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ u x).le_opNorm _
      _ ≤ M := by simpa using (hM x hx).2.1
  · have h := (iteratedFDeriv ℝ 2 u x).le_opNorm
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1]
    rw [iteratedFDeriv_two_apply] at h
    calc |classD2 u i j x| = ‖fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖ := rfl
      _ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by simpa [Fin.prod_univ_two] using h
      _ ≤ M := (hM x hx).2.2
  · refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu.continuousOn.locallyIntegrableOn hB.measurableSet)
      ((hc1 i).locallyIntegrableOn hB.measurableSet) fun x hx => ?_
    exact (hdiff x hx).hasFDerivAt.hasLineDerivAt _
  · refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hc1 i).locallyIntegrableOn hB.measurableSet)
      ((hc2 i j).locallyIntegrableOn hB.measurableSet) fun x hx => ?_
    have hd : DifferentiableAt ℝ (classD u i) x :=
      (hdiff1 x hx).clm_apply (differentiableAt_const _)
    have h := hd.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j (1 : ℝ))
    convert h using 1
    rw [show classD u i = fun y => fderiv ℝ u y (EuclideanSpace.single i 1) from rfl,
      fderiv_clm_apply (hdiff1 x hx) (differentiableAt_const _)]
    simp only [classD2, fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact hsymm x hx _ _

/-- **Uniqueness for the Dirichlet problem, strong against classical.** Let `B ≠ ℝⁿ` be a bounded
open set, `L₀ = aⁱʲDᵢⱼ + bⁱDᵢ` satisfy (9.47) in `B`, `w ∈ W^{2,n}(B)` be continuous on `B̄`, and
`u ∈ C²(B) ∩ C⁰(B̄)` have bounded derivatives up to order two in `B`. If `L₀ w = L₀ u` almost
everywhere in `B` and `w = u` on `∂B`, then `w = u` in `B`. -/
theorem eqOn_of_strongOp_eq_nonDivergenceOp (hn : 0 < n) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsOpen B) (hBb : Bornology.IsBounded B) (hBu : B ≠ univ)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {lam γ ν : ℝ}
    (hcond : Condition947 B a b (fun _ => 0) lam γ ν) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hw : HasW2pWeakDerivs B n w Dw D2w)
    (hwc : ContinuousOn w (closure B)) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u B) {M : ℝ}
    (hM : ∀ x ∈ B, |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M)
    (huc : ContinuousOn u (closure B))
    (hL : ∀ᵐ x ∂(volume.restrict B),
      strongOp a b (fun _ => 0) w Dw D2w x = nonDivergenceOp a b (fun _ => 0) u x)
    (hfr : ∀ z ∈ frontier B, w z = u z) :
    ∀ x ∈ B, w x = u x := by
  have hp : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  have hU := hasW2pWeakDerivs_classD hB hBb hp hu hM
  have key : ∀ s : ℝ, ∀ x ∈ B, s * w x + -s * u x ≤ 0 := by
    intro s
    have hW := StrongMax.HasW2pWeakDerivs.add (StrongMax.HasW2pWeakDerivs.const_mul hw s)
      (StrongMax.HasW2pWeakDerivs.const_mul hU (-s))
    refine StrongMax.nonpos_of_strongOp_nonneg hn hB hBb hBu hcond (fun _ _ => le_rfl) hW ?_
      ((continuousOn_const.mul hwc).add (continuousOn_const.mul huc)) fun z hz => ?_
    · filter_upwards [hL] with x hx
      rw [StrongMax.strongOp_add, StrongMax.strongOp_const_mul, StrongMax.strongOp_const_mul,
        strongOp_classD, hx]
      ring_nf
      rfl
    · rw [hfr z hz]
      ring_nf
      rfl
  intro x hx
  have h1 := key 1 x hx
  have h2 := key (-1) x hx
  linarith

end ReactionDiffusionLib.LamLou.Internal.InteriorRegularity
