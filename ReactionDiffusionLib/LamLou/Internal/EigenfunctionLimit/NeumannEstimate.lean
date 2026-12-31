/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.RealSolver
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.EllipticOblique.ObliqueRobinW2pOfFrontier
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import ReactionDiffusionLib.EllipticOblique.Internal.NonVacuity
import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.ZeroClass
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovRe
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovToGT
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.BoundaryTrace
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# The `W^{2,q}` estimate for strong solutions of the Neumann problem

Lam–Lou, p. 14: "the eigenfunctions for the elliptic problem thus belong to
`∩_{p>1} W^{2,p}(Ω)`"; the proof of Proposition 1.3.19 (p. 26) uses the `W^{2,p}` bounds of the
normalized eigenfunctions. Here:
* (`setting_exists_w2pEstimate`) the estimate part of
  `elliptic_obliqueRobin_W2p_of_frontier`, in the real form of `IsObliqueW2pSolution`:
  `‖D²u‖_q + ‖Du‖_q + ‖u‖_q ≤ C ‖F‖_q` for `λ ≥ λ₀`;
* (`setting_exists_strong_of_w2p`) for `q ≥ N + 3` and continuous `f`, the `W^{2,q}` solution of
  `L u − λ u = −f` is a strong solution (`IsObliqueStrongSolution`), as in
  `PrincipalEigen.setting_exists_shift_solution` but for every `λ ≥ λ₀(q)`;
* (`exists_neumann_w2p_estimate`) hence, by uniqueness of strong solutions (weak maximum
  principle), every strong solution `u` of `−Δu + λu = f`, `∂u/∂n = 0`, `f ∈ C(Ω̄)`, satisfies
  the estimate, for any choice of its weak derivatives.

## Main statements

* `setting_exists_w2pEstimate`, `setting_exists_strong_of_w2p`
* `exists_neumann_w2p_estimate`
-/

public section

open MeasureTheory Set Filter TauCeti.PDE
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.EllipticOblique
  ReactionDiffusionLib.Krylov ReactionDiffusionLib.ParabolicOblique PrincipalEigen

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- `|D2u i j| ≤ |D²u|` pointwise. -/
theorem abs_le_hessNorm (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    |D2u i j x| ≤ hessNorm (fun i j x => (D2u i j x : ℂ)) x := by
  unfold hessNorm
  refine Real.abs_le_sqrt ?_
  have h1 : ‖(D2u i j x : ℂ)‖ ^ 2 ≤ ∑ j, ‖(D2u i j x : ℂ)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖(D2u i j x : ℂ)‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  have h2 : ∑ j, ‖(D2u i j x : ℂ)‖ ^ 2 ≤ ∑ i, ∑ j, ‖(D2u i j x : ℂ)‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖(D2u i j x : ℂ)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
  have h3 : D2u i j x ^ 2 = ‖(D2u i j x : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

/-- `|Du i| ≤ |Du|` pointwise. -/
theorem abs_le_gradNorm (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    |Du i x| ≤ gradNorm (fun i x => (Du i x : ℂ)) x := by
  unfold gradNorm
  refine Real.abs_le_sqrt ?_
  have h1 : ‖(Du i x : ℂ)‖ ^ 2 ≤ ∑ i, ‖(Du i x : ℂ)‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖(Du i x : ℂ)‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have h3 : Du i x ^ 2 = ‖(Du i x : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

/-- `X ≤ A⁻¹ B` from `A X ≤ B` (`A ≠ 0, ∞`), with `A⁻¹ ≤ A₀⁻¹`. -/
theorem le_inv_mul_of_mul_le {X A A₀ B : ℝ≥0∞} (hA : A ≠ 0) (hA' : A ≠ ∞) (hA₀ : A₀ ≤ A)
    (h : A * X ≤ B) : X ≤ A₀⁻¹ * B := by
  calc X = A⁻¹ * (A * X) := (ENNReal.inv_mul_cancel_left hA hA').symm
    _ ≤ A⁻¹ * B := by gcongr
    _ ≤ A₀⁻¹ * B := by gcongr

/-- **The `W^{2,q}` estimate** (estimate part of
`elliptic_obliqueRobin_W2p_of_frontier`, real form). In the setting of Lam–Lou, §1.1, with `p`,
`p_0` Lipschitz on `∂Ω` and `N ≥ 1`, for `1 < q < ∞` there are `λ₀ > 0` and `C < ∞` such that
every real `W^{2,q}` solution of `a^{ij} D_{ij} u + b^i D_i u + c u − λ u = F`, `B u = 0`,
`λ ≥ λ₀`, satisfies `‖D_{ij}u‖_q, ‖D_iu‖_q, ‖u‖_q ≤ C ‖F‖_q`. -/
theorem setting_exists_w2pEstimate (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) {q : ℝ≥0∞} (hq : 1 < q)
    (hq' : q < ∞) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ lam : ℝ, lam0 ≤ lam →
      ∀ u Du D2u F, AEStronglyMeasurable F (volume.restrict Ω) →
        IsObliqueW2pSolution q Ω a b c p p0 lam u Du D2u F →
        (∀ i j, eLpNorm (D2u i j) q (volume.restrict Ω) ≤
          C * eLpNorm F q (volume.restrict Ω)) ∧
        (∀ i, eLpNorm (Du i) q (volume.restrict Ω) ≤ C * eLpNorm F q (volume.restrict Ω)) ∧
        eLpNorm u q (volume.restrict Ω) ≤ C * eLpNorm F q (volume.restrict Ω) := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hΩ := setting_isC11Domain hset hN
  obtain ⟨κ, hκ, hell⟩ := setting_exists_symmPart_elliptic hset
  obtain ⟨K, hK, hKb⟩ := setting_exists_coeff_bound hset
  obtain ⟨Kp, hKp⟩ := hp
  obtain ⟨Kp0, hKp0⟩ := hp0
  obtain ⟨δ, hδ, hobl⟩ := setting_exists_oblique_lower hset hN hKp.continuousOn
  have hb_meas : ∀ i, AEMeasurable (fun x => b x i) (volume.restrict Ω) := fun i =>
    (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
      (hset.2.2.1.mono subset_closure)).aemeasurable hΩo.measurableSet
  have hc_meas : AEMeasurable c (volume.restrict Ω) :=
    (hset.2.2.2.1.mono subset_closure).aemeasurable hΩo.measurableSet
  have hb_bdd : ∀ i, ∀ x ∈ Ω, |b x i| ≤ K := fun i x hx =>
    (PiLp.norm_apply_le (b x) i).trans (hKb x (subset_closure hx)).2.1
  have hc_bdd : ∀ x ∈ Ω, |c x| ≤ K := fun x hx => (hKb x (subset_closure hx)).2.2
  obtain ⟨lam0, hlam0, N0, hsol⟩ := elliptic_obliqueRobin_W2p_of_frontier N hN hq hq' hΩ hκ hK
    hδ (symmPart a) (fun i x => b x i) c (fun i x => p x i) p0
    (fun x _ i j => symmPart_symm x i j) hell (continuousOn_symmPart hset.2.1) hb_meas hb_bdd
    hc_meas hc_bdd (fun i => ⟨Kp, lipschitz_apply_of_lipschitzOnWith hKp i⟩)
    ⟨Kp0, lipschitz_of_lipschitzOnWith hKp0⟩ hobl
  set A1 : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt lam0) with hA1
  set A2 : ℝ≥0∞ := ENNReal.ofReal lam0 with hA2
  have hA1p : 0 < Real.sqrt lam0 := Real.sqrt_pos.2 hlam0
  have hA10 : A1 ≠ 0 := by rw [hA1]; exact (ENNReal.ofReal_pos.2 hA1p).ne'
  have hA20 : A2 ≠ 0 := by rw [hA2]; exact (ENNReal.ofReal_pos.2 hlam0).ne'
  refine ⟨lam0, hlam0, N0 + A1⁻¹ * N0 + A2⁻¹ * N0, ?_, fun lam hlam u Du D2u F hFm h => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hA10) ENNReal.coe_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hA20) ENNReal.coe_ne_top
  obtain ⟨-, hest⟩ := hsol lam hlam
  have hW := h.hasW2pWeakDerivs hΩb hq.le
  have hs : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, D2u i j x = D2u j i x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact HasW2pWeakDerivs.hess_symm hΩo hW i j
  obtain ⟨hK1, heq, β', γ', hβ, hγ, hag, hZ⟩ := h
  have hZ' : IsW1pZeroOn q Ω (fun x => ∑ i, (β' i x : ℂ) * (Du i x : ℂ) +
      (γ' x : ℂ) * (u x : ℂ) - (0 : EuclideanSpace ℝ (Fin N) → ℂ) x) := by
    convert hZ using 2 with x
    push_cast; simp
  have key := hest (fun x => (u x : ℂ)) (fun i x => (Du i x : ℂ))
    (fun i j x => (D2u i j x : ℂ)) hK1 0 0 (EllipticOblique.isW1pSobolevOn_zero q Ω)
    ⟨β', γ', hβ, hγ, hag, hZ'⟩
  have hrhs : eLpNorm (fun x => ∑ i, ∑ j, ((symmPart a x i j : ℝ) : ℂ) * (D2u i j x : ℂ) +
      ∑ i, ((b x i : ℝ) : ℂ) * (Du i x : ℂ) + (c x : ℂ) * (u x : ℂ) -
        (lam : ℂ) * (u x : ℂ)) q (volume.restrict Ω) = eLpNorm F q (volume.restrict Ω) := by
    have e1 : eLpNorm (fun x => (F x : ℂ)) q (volume.restrict Ω) =
        eLpNorm F q (volume.restrict Ω) :=
      eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hFm) hFm
        (Eventually.of_forall fun x => by rw [Complex.norm_real])
    rw [← e1]
    refine eLpNorm_congr_ae ?_
    filter_upwards [heq, hs] with x hx hsx
    have hr : ∑ i, ∑ j, symmPart a x i j * D2u i j x + ∑ i, b x i * Du i x + c x * u x -
        lam * u x = F x := by
      rw [sum_symmPart_mul_of_symm x hsx]; exact hx
    rw [← hr]
    push_cast
    rfl
  have hz1 : eLpNorm (gradNorm (0 : Fin N → EuclideanSpace ℝ (Fin N) → ℂ)) q
      (volume.restrict Ω) = 0 := by
    have : gradNorm (0 : Fin N → EuclideanSpace ℝ (Fin N) → ℂ) = 0 := by
      funext x; simp [gradNorm]
    rw [this]; exact eLpNorm_zero
  rw [hrhs, hz1, eLpNorm_zero, mul_zero, add_zero, add_zero] at key
  set R := eLpNorm F q (volume.restrict Ω)
  have hL1 : eLpNorm (hessNorm fun i j x => (D2u i j x : ℂ)) q (volume.restrict Ω) ≤ N0 * R :=
    le_trans (le_trans le_self_add le_self_add) key
  have hL2 : ENNReal.ofReal (Real.sqrt lam) *
      eLpNorm (gradNorm fun i x => (Du i x : ℂ)) q (volume.restrict Ω) ≤ N0 * R :=
    le_trans (le_trans le_add_self le_self_add) key
  have hL3 : ENNReal.ofReal lam * eLpNorm (fun x => (u x : ℂ)) q (volume.restrict Ω) ≤
      N0 * R := le_trans le_add_self key
  have hlp : 0 < lam := lt_of_lt_of_le hlam0 hlam
  have hC1 : (N0 : ℝ≥0∞) * R ≤ (N0 + A1⁻¹ * N0 + A2⁻¹ * N0) * R := by
    gcongr; exact le_trans le_self_add le_self_add
  have hC2 : A1⁻¹ * (N0 * R) ≤ (N0 + A1⁻¹ * N0 + A2⁻¹ * N0) * R := by
    rw [← mul_assoc]; gcongr; exact le_trans le_add_self le_self_add
  have hC3 : A2⁻¹ * (N0 * R) ≤ (N0 + A1⁻¹ * N0 + A2⁻¹ * N0) * R := by
    rw [← mul_assoc]; gcongr; exact le_add_self
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · refine le_trans ?_ (hL1.trans hC1)
    refine eLpNorm_mono (hW.2.2.2.1 i j).aestronglyMeasurable fun x => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_le_hessNorm D2u x i j).trans (le_abs_self _)
  · have h1 : eLpNorm (Du i) q (volume.restrict Ω) ≤
        eLpNorm (gradNorm fun i x => (Du i x : ℂ)) q (volume.restrict Ω) := by
      refine eLpNorm_mono (hW.2.2.1 i).aestronglyMeasurable fun x => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (abs_le_gradNorm Du x i).trans (le_abs_self _)
    refine le_trans h1 (le_trans ?_ hC2)
    refine le_inv_mul_of_mul_le ?_ ENNReal.ofReal_ne_top ?_ hL2
    · exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hlp)).ne'
    · exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hlam)
  · have h1 : eLpNorm u q (volume.restrict Ω) =
        eLpNorm (fun x => (u x : ℂ)) q (volume.restrict Ω) :=
      eLpNorm_congr_norm_ae hW.2.1.aestronglyMeasurable
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hW.2.1.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [Complex.norm_real])
    rw [h1]
    refine le_trans ?_ hC3
    refine le_inv_mul_of_mul_le ?_ ENNReal.ofReal_ne_top ?_ hL3
    · exact (ENNReal.ofReal_pos.2 hlp).ne'
    · exact ENNReal.ofReal_le_ofReal hlam

/-- **`W^{2,q}` solutions are strong solutions** (`q ≥ N + 3`, continuous data). In the setting
of Lam–Lou, §1.1, with `p`, `p_0` Lipschitz on `∂Ω` and `N ≥ 1`, there is `λ₀ > 0` such that for
`λ ≥ λ₀` and `f` continuous on `Ω̄` the problem `L u − λ u = −f`, `B u = 0` has a `W^{2,q}`
solution `z` (`IsObliqueW2pSolution`) which agrees a.e. with a strong solution `v`
(`IsObliqueStrongSolution` for the coefficient `c − λ`). The proof is that of
`PrincipalEigen.setting_exists_shift_solution`, at the exponent `q` and for every `λ ≥ λ₀(q)`. -/
theorem setting_exists_strong_of_w2p (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) {r : ℝ} (hr : (N : ℝ) + 3 ≤ r) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ lam : ℝ, lam0 ≤ lam →
      ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn f (closure Ω) →
        ∃ (z : EuclideanSpace ℝ (Fin N) → ℝ) (Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
          (D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
          (v : EuclideanSpace ℝ (Fin N) → ℝ),
          IsObliqueW2pSolution (ENNReal.ofReal r) Ω a b c p p0 lam z Dz D2z (fun x => -f x) ∧
          IsObliqueStrongSolution Ω a b (fun x => c x - lam) p p0 v f ∧
          z =ᵐ[volume.restrict Ω] v := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hΩv : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set q0 : ℝ≥0∞ := ENNReal.ofReal r with hq0
  have hq01 : 1 < q0 := ENNReal.one_lt_ofReal.2 (by linarith)
  have hq0t : q0 < ∞ := ENNReal.ofReal_lt_top
  have hqN : (N : ℝ≥0∞) < q0 := by
    rw [hq0, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  obtain ⟨lam0, hlam0, hS⟩ := setting_exists_w2pSolver hset hN hp hp0 hq01 hq0t
  set p' : ℝ := 2 * (N + 2) / 3 with hp'
  have hp'1 : 1 ≤ p' := by rw [hp', le_div_iff₀ (by norm_num)]; linarith
  have hp'r : p' ≤ r := by rw [hp', div_le_iff₀ (by norm_num)]; linarith
  have hm : 2 - (N + 2 : ℝ) / p' = 1 / 2 := by
    have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
    rw [hp']; field_simp; ring
  obtain ⟨Ch, hCh⟩ := exists_holderRep hN (setting_isC2Domain hset hN) hΩo hΩb hp'1
    (by rw [hm]; norm_num) (by rw [hm]; norm_num)
  refine ⟨lam0, hlam0, fun k hlk f hf => ?_⟩
  obtain ⟨u, Du, D2u, hsol⟩ := (hS k hlk).1 (fun x => -f x)
    (hf.neg.memLp_restrict_of_subset_isCompact hΩb.isCompact_closure hΩo.measurableSet
      subset_closure q0)
  have hW0 := hsol.hasW2pWeakDerivs hΩb hq01.le
  have hWp' : HasW2pWeakDerivs Ω (ENNReal.ofReal p') u Du D2u :=
    hasW2pWeakDerivs_mono_exponent hΩb (ENNReal.one_le_ofReal.2 hp'1)
      (ENNReal.ofReal_le_ofReal hp'r) hW0
  obtain ⟨ũ, hũc, hũae, -, -⟩ := hCh u Du D2u hWp'
  -- exponent independence
  have hall : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q u Du D2u := by
    intro q hq hqt
    rcases le_total q q0 with hle | hle
    · exact hasW2pWeakDerivs_mono_exponent hΩb hq.le hle hW0
    obtain ⟨lamq, -, hSq⟩ := setting_exists_w2pSolver hset hN hp hp0 hq hqt
    have hF'c : ContinuousOn (fun x => -f x - (max k lamq - k) * ũ x) (closure Ω) :=
      hf.neg.sub (continuousOn_const.mul hũc)
    obtain ⟨w, Dw, D2w, hw⟩ := (hSq (max k lamq) (le_max_right _ _)).1 _
      (hF'c.memLp_restrict_of_subset_isCompact hΩb.isCompact_closure hΩo.measurableSet
        subset_closure q)
    have hw0 := hw.mono_exponent hΩv hq01.le hle hqt.ne
    have hu' : IsObliqueW2pSolution q0 Ω a b c p p0 (max k lamq) u Du D2u
        (fun x => -f x - (max k lamq - k) * ũ x) := by
      obtain ⟨hK1, heq, hbc⟩ := hsol
      refine ⟨hK1, ?_, hbc⟩
      filter_upwards [heq, hũae] with x hx hx'
      rw [hx']
      linear_combination hx
    have hwu := (hS (max k lamq) (hlk.trans (le_max_left _ _))).2 u Du D2u w Dw D2w _
      (hF'c.memLp_restrict_of_subset_isCompact hΩb.isCompact_closure hΩo.measurableSet
        subset_closure q0) hu' hw0
    have hWq := hw.hasW2pWeakDerivs hΩb hq.le
    exact HasW2pWeakDerivs.congr_ae hWq hwu.symm
      (fun i => (HasW2pWeakDerivs.ae_eq_grad hΩo hWq hW0 hwu i).symm)
      (fun i j => (HasW2pWeakDerivs.ae_eq_hess hΩo hWq hW0 hwu i j).symm)
  -- continuous representative of the gradient
  obtain ⟨G, hGc, hGae⟩ := exists_gradRep hN (setting_isC2Domain hset hN) hΩo hΩb
    (q := r) (by linarith) hW0
  refine ⟨u, Du, D2u, ũ, hsol, ⟨hũc, G, D2u, fun q hq hqt => HasW2pWeakDerivs.congr_ae
    (hall q hq hqt) hũae hGae (fun _ _ => ae_eq_refl _), hGc, ?_, ?_⟩, hũae.symm⟩
  · filter_upwards [hsol.2.1, hũae, ae_all_iff.2 hGae] with x hx hx' hG'
    rw [strongOp_sub_const]
    have : strongOp a b c ũ G D2u x = strongOp a b c u Du D2u x := by
      simp only [strongOp, hx', hG']
    rw [this, hx']
    linarith
  · obtain ⟨β', γ', hβL, hγL, hag, hZ⟩ := hsol.2.2
    have hZ' : IsW1pZeroOn q0 Ω (fun x => ((∑ i, β' i x * G i x + γ' x * ũ x : ℝ) : ℂ)) :=
      EllipticOblique.Internal.IsW1pZeroOn.congr_ae hZ (by
        filter_upwards [hũae, ae_all_iff.2 hGae] with x hx hG'
        simp only [hx, hG'])
    have hβc : ∀ i, ContinuousOn (β' i) (closure Ω) := fun i => by
      obtain ⟨L, hL⟩ := hβL i
      exact (LipschitzOnWith.of_dist_le_mul (K := L) fun x hx y hy => by
        rw [Real.dist_eq]; exact hL x hx y hy).continuousOn
    have hγc : ContinuousOn γ' (closure Ω) := by
      obtain ⟨L, hL⟩ := hγL
      exact (LipschitzOnWith.of_dist_le_mul (K := L) fun x hx y hy => by
        rw [Real.dist_eq]; exact hL x hx y hy).continuousOn
    have hcont : ContinuousOn (fun x => ((∑ i, β' i x * G i x + γ' x * ũ x : ℝ) : ℂ))
        (closure Ω) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_finsetSum _ fun i _ => (hβc i).mul (hGc i)).add (hγc.mul hũc))
    intro x hx
    have h0 := eqOn_frontier_zero_of_isW1pZeroOn (setting_isC2AlphaDomain hset hN (α := 1)
      le_rfl) hqN hq0t.ne hZ' hcont x hx
    have h0' : ∑ i, β' i x * G i x + γ' x * ũ x = 0 := by exact_mod_cast h0
    obtain ⟨hβx, hγx⟩ := hag x hx
    simpa only [hβx, hγx] using h0'

/-- The setting of (1.37) with `p^0 ≡ 0` after the scaling `a = 1 · I`: `−Δ` with the Neumann
condition `n · ∇u = 0`. -/
theorem neumann_setting (hΩ : IsSmoothConnectedDomain Ω) :
    IsObliqueEllipticSetting Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
      (fun x => -inwardUnitNormal Ω x) 0 :=
  ⟨hΩ, continuousOn_const, continuousOn_const, continuousOn_const,
    SmallDiffusion.ell_smul_one one_pos, SmallDiffusion.inner_normal_pos hΩ,
    fun _ _ => le_rfl⟩

/-- **The `W^{2,q}` estimate for strong solutions of the Neumann problem** (`q ≥ N + 3`). For a
bounded connected domain with smooth boundary, `N ≥ 1`, there are `λ > 0` and `C < ∞` such that
every strong solution `u` of `−Δu + λu = f` in `Ω`, `n · ∇u = 0` on `∂Ω`, with `f` continuous
on `Ω̄`, satisfies `‖D_{ij}u‖_q, ‖D_iu‖_q, ‖u‖_q ≤ C ‖f‖_q` for every choice of weak
derivatives `Du`, `D2u` in `W^{2,q}(Ω)`. -/
theorem exists_neumann_w2p_estimate (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {r : ℝ}
    (hr : (N : ℝ) + 3 ≤ r) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ u f : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn f (closure Ω) →
        IsObliqueStrongSolution Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
          (fun _ => -lam) (fun x => -inwardUnitNormal Ω x) 0 u f →
        ∀ (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
          (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
          HasW2pWeakDerivs Ω (ENNReal.ofReal r) u Du D2u →
          (∀ i j, eLpNorm (D2u i j) (ENNReal.ofReal r) (volume.restrict Ω) ≤
            C * eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω)) ∧
          (∀ i, eLpNorm (Du i) (ENNReal.ofReal r) (volume.restrict Ω) ≤
            C * eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω)) ∧
          eLpNorm u (ENNReal.ofReal r) (volume.restrict Ω) ≤
            C * eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω) := by
  have hset := neumann_setting (N := N) hΩ
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hp := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hp0 : ∃ K : ℝ≥0, LipschitzOnWith K (0 : EuclideanSpace ℝ (Fin N) → ℝ) (frontier Ω) :=
    ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq1 : 1 < ENNReal.ofReal r := ENNReal.one_lt_ofReal.2 (by linarith)
  obtain ⟨l1, hl1, hB⟩ := setting_exists_strong_of_w2p hset hN hp hp0 hr
  obtain ⟨l2, -, C, hC, hE⟩ := setting_exists_w2pEstimate hset hN hp hp0 hq1 ENNReal.ofReal_lt_top
  set lam := max l1 l2 with hlam
  have hlam0 : 0 < lam := lt_of_lt_of_le hl1 (le_max_left _ _)
  refine ⟨lam, hlam0, C, hC, fun u f hf hu Du D2u hW => ?_⟩
  obtain ⟨z, Dz, D2z, v, hz, hv, hzv⟩ := hB lam (le_max_left _ _) f hf
  have hcf : (fun x => (0 : EuclideanSpace ℝ (Fin N) → ℝ) x - lam) = fun _ => -lam := by
    funext x; simp
  rw [hcf] at hv
  have hset' := setting_sub_const hset lam
  rw [hcf] at hset'
  have heq := eqOn_closure_of_isObliqueStrongSolution hset' (fun _ _ => by linarith) hu hv
  have hzu : z =ᵐ[volume.restrict Ω] u := by
    refine hzv.trans ?_
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    exact (heq (subset_closure hx)).symm
  have hWz := hz.hasW2pWeakDerivs hΩb hq1.le
  have hFm : AEStronglyMeasurable (fun x => -f x) (volume.restrict Ω) :=
    (hf.neg.mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  obtain ⟨h1, h2, h3⟩ := hE lam (le_max_right _ _) z Dz D2z _ hFm hz
  have hnf : eLpNorm (fun x => -f x) (ENNReal.ofReal r) (volume.restrict Ω) =
      eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω) := eLpNorm_neg f _ _
  rw [hnf] at h1 h2 h3
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · rw [eLpNorm_congr_ae (HasW2pWeakDerivs.ae_eq_hess hΩo hW hWz hzu.symm i j)]
    exact h1 i j
  · rw [eLpNorm_congr_ae (HasW2pWeakDerivs.ae_eq_grad hΩo hW hWz hzu.symm i)]
    exact h2 i
  · rw [eLpNorm_congr_ae hzu.symm]
    exact h3

end ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit

end
