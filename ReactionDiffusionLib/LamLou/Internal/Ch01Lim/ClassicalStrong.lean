/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
public import PaperLib.Analysis.EllipticPDE.NonDivergence
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.ClassicalStrongUnique
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.NeumannEstimate
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup

/-!
# A classical solution of the oblique problem is the strong solution

Lam–Lou, p. 16: "Given `f ∈ C(Ω̄)`, it is well-known that (1.25) has a unique solution
`v ∈ ∩_{p>1} W^{2,p}(Ω)`", (1.25): `L v = f` in `Ω`, `B v = 0` on `∂Ω`. Here, in the setting
of Chapter 1 with `p`, `p_0` of class `C¹` on `∂Ω` (as in Corollary 1.2.4, second part), a
classical solution `w ∈ C²(Ω) ∩ C¹(Ω̄)` of `L w = g` in `Ω`, `B w = 0` on `∂Ω`, with
`g ∈ C(Ω̄)`, is a strong solution (`IsObliqueStrongSolution`); in particular
`w ∈ ∩_{1<q<∞} W^{2,q}(Ω)`.

Existence for `L + λ` comes from `EigenfunctionLimit.setting_exists_strong_of_w2p` (the
`W^{2,q}` theory of the oblique problem); the classical solution agrees with it by the maximum
principle `Ch01Lim.exists_eqOn_zero_of_strongOp_eq_zero` for `C¹(Ω̄) ∩ W^{2,N+2}_loc(Ω)`
functions.

## Main statements

* `exists_lipschitzOnWith_frontier_of_contDiff`
* `isObliqueStrongSolution_of_classical`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open MeasureTheory Set Metric Filter TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- A function that agrees on `∂Ω` (`Ω` bounded) with a `C¹` function on `ℝ^N` is Lipschitz on
`∂Ω`. -/
theorem exists_lipschitzOnWith_frontier_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hΩb : Bornology.IsBounded Ω) {q : EuclideanSpace ℝ (Fin N) → F}
    (hq : ∃ P : EuclideanSpace ℝ (Fin N) → F, ContDiff ℝ 1 P ∧ EqOn q P (frontier Ω)) :
    ∃ K : ℝ≥0, LipschitzOnWith K q (frontier Ω) := by
  obtain ⟨P, hP, hqP⟩ := hq
  obtain ⟨R, hR⟩ := hΩb.isCompact_closure.isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := (hP.contDiffOn (s := closedBall 0 R)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  refine ⟨K, fun x hx y hy => ?_⟩
  rw [hqP hx, hqP hy]
  exact hK (hR (frontier_subset_closure hx)) (hR (frontier_subset_closure hy))

/-- A `C²` function on an open set is of class `W^{2,p}` on a ball around every point, with its
classical derivatives. -/
theorem exists_ball_hasW2pWeakDerivs_of_contDiffOn (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : ContDiffOn ℝ 2 w Ω) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ r > 0, ball x r ⊆ Ω ∧
      HasW2pWeakDerivs (ball x r) q w (Comparison.classD w) (Comparison.classD2 w) := by
  obtain ⟨r, hr, hrΩ, θ, hθ, hev⟩ := Comparison.exists_contDiff_eventuallyEq hΩ hx hw
  refine ⟨r, hr, hrΩ, ?_⟩
  refine PrincipalEigen.HasW2pWeakDerivs.congr_ae
    (Comparison.hasW2pWeakDerivs_of_contDiff isBounded_ball hq hθ)
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ((hev y hy).eq_of_nhds).symm)
    (fun i => ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    (fun i j => ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
  · simp only [Comparison.classD, (hev y hy).fderiv_eq]
  · simp only [Comparison.classD2, (hev y hy).fderiv.fderiv_eq]

/-- `strongOp` with the derivative `Dw` of a classical function is `nonDivergenceOp`. -/
theorem strongOp_eq_nonDivergenceOp {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {Dw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hDw : HasFDerivAt w (Dw x) x)
    (c' : EuclideanSpace ℝ (Fin N) → ℝ) :
    strongOp a b c' w (fun i y => Dw y (EuclideanSpace.single i 1)) (Comparison.classD2 w) x =
      nonDivergenceOp a b c' w x := by
  rw [← Comparison.strongOp_classD]
  simp only [strongOp, Comparison.classD, hDw.fderiv]

/-- **A classical solution of the oblique problem is the strong solution** (Lam–Lou, p. 16).
In the setting of Chapter 1, `N ≥ 1`, with `p` and `p_0` agreeing on `∂Ω` with `C¹` functions
on `ℝ^N`: let `w ∈ C²(Ω)` be continuous on `Ω̄`, with derivative `Dw` in `Ω` extending
continuously to `Ω̄`, `L w = g` in `Ω` classically (`L w = -nonDivergenceOp a b c w`), with
`g ∈ C(Ω̄)`, and `Dw(x) p(x) + p_0(x) w(x) = 0` on `∂Ω`. Then `w` is a strong solution of
`L w = g`, `B w = 0`. -/
theorem isObliqueStrongSolution_of_classical (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N)
    (hp_C1 : ∃ P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    (hp0_C1 : ∃ P0 : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 P0 ∧ EqOn p0 P0 (frontier Ω))
    {w g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hw : ContDiffOn ℝ 2 w Ω) (hwc : ContinuousOn w (closure Ω))
    {Dw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    (hDwc : ContinuousOn Dw (closure Ω)) (hDw : ∀ x ∈ Ω, HasFDerivAt w (Dw x) x)
    (hL : ∀ x ∈ Ω, -nonDivergenceOp a b c w x = g x)
    (hB : ∀ x ∈ frontier Ω, Dw x (p x) + p0 x * w x = 0) :
    IsObliqueStrongSolution Ω a b c p p0 w g := by
  have hΩo := PrincipalEigen.setting_isOpen hset
  have hΩb := PrincipalEigen.setting_isBounded hset
  have hp := exists_lipschitzOnWith_frontier_of_contDiff hΩb hp_C1
  have hp0 := exists_lipschitzOnWith_frontier_of_contDiff hΩb hp0_C1
  obtain ⟨lam1, hU⟩ := exists_eqOn_zero_of_strongOp_eq_zero hset
  obtain ⟨lam0, -, hS⟩ := EigenfunctionLimit.setting_exists_strong_of_w2p hset hN hp hp0
    (r := (N : ℝ) + 3) le_rfl
  set lam := max lam0 lam1 with hlam
  obtain ⟨-, -, -, v, -, hv, -⟩ := hS lam (le_max_left _ _) (fun x => g x + lam * w x)
    (hg.add (continuousOn_const.mul hwc))
  obtain ⟨hvc, G, D2v, hvW, hGc, hveq, hvB⟩ := hv
  have hvW' : HasW2pWeakDerivs Ω ((N + 2 : ℕ) : ℝ≥0∞) v G D2v :=
    hvW _ (by exact_mod_cast (by omega : 1 < N + 2)) (ENNReal.natCast_lt_top _)
  have hv' := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hvW' (hvc.mono subset_closure)
    fun i => (hGc i).mono subset_closure
  have hw' : ∀ x ∈ Ω, HasFDerivAt w
      (∑ i, Dw x (EuclideanSpace.single i 1) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    fun x hx => (hDw x hx).congr_fderiv (Comparison.eq_sum_smul_proj _)
  set z : EuclideanSpace ℝ (Fin N) → ℝ := fun x => 1 * w x + (-1) * v x with hz
  set Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun i x => 1 * Dw x (EuclideanSpace.single i 1) + (-1) * G i x with hDz
  set D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun i j x => 1 * Comparison.classD2 w i j x + (-1) * D2v i j x with hD2z
  have hzc : ContinuousOn z (closure Ω) :=
    (continuousOn_const.mul hwc).add (continuousOn_const.mul hvc)
  have hDzc : ∀ i, ContinuousOn (Dz i) (closure Ω) := fun i =>
    (continuousOn_const.mul (hDwc.clm_apply continuousOn_const)).add
      (continuousOn_const.mul (hGc i))
  have hzd : ∀ x ∈ Ω, HasFDerivAt z (∑ i, Dz i x • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    fun x hx => Comparison.hasFDerivAt_lin (u := w) (v := v)
      (Du := fun i y => Dw y (EuclideanSpace.single i 1)) (Dv := G) (hw' x hx) (hv' x hx) 1 (-1)
  have hzW : ∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧
      HasW2pWeakDerivs (ball x r) ((N + 2 : ℕ) : ℝ≥0∞) z Dz D2z := by
    intro x hx
    obtain ⟨r, hr, hrΩ, hWw⟩ := exists_ball_hasW2pWeakDerivs_of_contDiffOn hΩo hw hx
      (q := ((N + 2 : ℕ) : ℝ≥0∞)) (by exact_mod_cast (by omega : 1 ≤ N + 2))
    have hWw' : HasW2pWeakDerivs (ball x r) ((N + 2 : ℕ) : ℝ≥0∞) w
        (fun i y => Dw y (EuclideanSpace.single i 1)) (Comparison.classD2 w) :=
      PrincipalEigen.HasW2pWeakDerivs.congr_ae hWw (ae_eq_refl _)
        (fun i => ae_restrict_of_forall_mem measurableSet_ball fun y hy => by
          simp only [Comparison.classD, (hDw y (hrΩ hy)).fderiv])
        (fun i j => ae_eq_refl _)
    exact ⟨r, hr, hrΩ, Comparison.hasW2pWeakDerivs_lin hWw'
      (GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hvW' hrΩ) 1 (-1)⟩
  have hzL : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b (fun y => c y - lam) z Dz D2z x = 0 := by
    filter_upwards [hveq, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    have e0 : strongOp a b (fun y => c y - lam) z Dz D2z x =
        1 * strongOp a b (fun y => c y - lam) w
          (fun i y => Dw y (EuclideanSpace.single i 1)) (Comparison.classD2 w) x +
        (-1) * strongOp a b (fun y => c y - lam) v G D2v x :=
      Comparison.strongOp_lin _ _ _ _ _ _ _ _ _ 1 (-1) x
    rw [e0, strongOp_eq_nonDivergenceOp (hDw x hxΩ)]
    have h1 : nonDivergenceOp a b (fun y => c y - lam) w x =
        nonDivergenceOp a b c w x - lam * w x := by
      simp only [nonDivergenceOp_def]; ring
    have h2 := hL x hxΩ
    have h3 : -strongOp a b (fun y => c y - lam) v G D2v x = g x + lam * w x := hx
    rw [h1]
    linarith
  have hzB : ∀ x ∈ frontier Ω, ∑ i, p x i * Dz i x + p0 x * z x = 0 := by
    intro x hx
    have e0 : ∑ i, p x i * Dz i x = 1 * ∑ i, p x i * Dw x (EuclideanSpace.single i 1) +
        (-1) * ∑ i, p x i * G i x := Comparison.sum_mul_lin _ _ _ 1 (-1)
    rw [e0, Comparison.sum_mul_apply_single]
    have h1 := hB x hx
    have h2 := hvB x hx
    simp only [hz]
    linear_combination h1 - h2
  have hzero := hU lam (le_max_right _ _) z Dz D2z hzc hDzc hzd hzW hzL hzB
  have hwv : ∀ x ∈ closure Ω, w x = v x := fun x hx => by
    have := hzero x hx
    simp only [hz] at this
    linarith
  refine (PrincipalEigen.isObliqueStrongSolution_sub_const_iff lam).2
    ⟨hwc, G, D2v, fun q hq hq' => ?_, hGc, ?_, fun x hx => ?_⟩
  · exact PrincipalEigen.HasW2pWeakDerivs.congr_ae (hvW q hq hq')
      (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx => hwv x (subset_closure hx))
      (fun i => ae_eq_refl _) (fun i j => ae_eq_refl _)
  · filter_upwards [hveq, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    have e : strongOp a b (fun y => c y - lam) w G D2v x =
        strongOp a b (fun y => c y - lam) v G D2v x := by
      simp only [strongOp, hwv x (subset_closure hxΩ)]
    rw [e]
    exact hx
  · rw [hwv x (frontier_subset_closure hx)]
    exact hvB x hx

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
