/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
import ReactionDiffusionLib.EllipticOblique.Internal.NonVacuity
import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.OfMain
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Resolvent
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ImagBound
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.ParabolicSource
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Imaginary parts with a source term for one component (Lam–Lou, Theorem 3.2.5)

The scalar input of the uniform spectral gap of Lam–Lou, Theorem 3.2.5 (item 2): in the setting
of §1.1 (`N ≥ 1`, `p`, `p_0` Lipschitz on `∂Ω`) there is an exponent `q₀ ∈ (1, ∞)` such that for
every `q ∈ (1, q₀]` some `C` has the following property. If `u`, `w` are strong solutions of
`L u = g_u + α u − τ w`, `L w = g_w + τ u + α w` with `g_u`, `g_w` continuous on `Ω̄`, then
`|τ| ‖u + i w‖_q ≤ C ((1 + |α|) ‖u + i w‖_q + ‖g_u + i g_w‖_q)` (norms in `L_q(Ω)`).

As in `PrincipalEigen.setting_exists_im_bound`, `u` and `w` agree a.e. with `W^{2,q₀}` solutions
in Krylov's class (`setting_exists_shift_solution`, uniqueness of strong solutions); these are
also in the class for `q ≤ q₀`, and `exists_im_bound_of_parabolic_source` applies.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Sys.setting_exists_im_bound_source`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorems
  1.3.6 and 3.2.5.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3.
-/

public section

open MeasureTheory Filter Set TauCeti.PDE
open Complex (I)
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.EllipticOblique
  ReactionDiffusionLib.EllipticOblique.Internal ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **Imaginary parts with a source term** (one scalar equation). In the setting of §1.1 with
`N ≥ 1` and `p`, `p_0` Lipschitz on `∂Ω`, there is `q₀ ∈ (1, ∞)` such that for every
`q ∈ (1, q₀]` some `C` has: if `L u = g_u + α u − τ w`, `L w = g_w + τ u + α w` (strong
solutions, `g_u`, `g_w` continuous on `Ω̄`), then
`|τ| ‖u + i w‖_q ≤ C ((1 + |α|) ‖u + i w‖_q + ‖g_u + i g_w‖_q)`. -/
theorem setting_exists_im_bound_source (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) :
    ∃ q0 : ℝ≥0∞, 1 < q0 ∧ q0 < ∞ ∧ ∀ q : ℝ≥0∞, 1 < q → q ≤ q0 → ∃ Cb : ℝ,
      ∀ (α τ : ℝ) (u w gu gw : EuclideanSpace ℝ (Fin N) → ℝ),
        IsObliqueStrongSolution Ω a b c p p0 u (fun x => gu x + (α * u x - τ * w x)) →
        IsObliqueStrongSolution Ω a b c p p0 w (fun x => gw x + (τ * u x + α * w x)) →
        ContinuousOn gu (closure Ω) → ContinuousOn gw (closure Ω) →
        |τ| * (eLpNorm (fun x => (u x : ℂ) + I * (w x : ℂ)) q (volume.restrict Ω)).toReal ≤
          Cb * ((1 + |α|) *
              (eLpNorm (fun x => (u x : ℂ) + I * (w x : ℂ)) q (volume.restrict Ω)).toReal +
            (eLpNorm (fun x => (gu x : ℂ) + I * (gw x : ℂ)) q (volume.restrict Ω)).toReal) := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hΩv : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  obtain ⟨k, hk, q0, hq01, hq0t, _m, _hm, hex⟩ := setting_exists_shift_solution hset hN hp hp0
  refine ⟨q0, hq01, hq0t, fun q hq1 hqq => ?_⟩
  have hqt : q < ∞ := hqq.trans_lt hq0t
  have hkΩ : ∀ x ∈ Ω, c x - k < 0 := fun x hx => by linarith [hk x (subset_closure hx)]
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
  choose βh hβh using fun i => exists_lipschitz_extension_of_frontier Ω (fun x => p x i)
    ⟨Kp, lipschitz_apply_of_lipschitzOnWith hKp i⟩
  obtain ⟨γh, hγhL, hγeq⟩ := exists_lipschitz_extension_of_frontier Ω p0
    ⟨Kp0, lipschitz_of_lipschitzOnWith hKp0⟩
  have hβhL := fun i => (hβh i).1
  have hobl' : ∀ x ∈ frontier Ω, δ ≤ |∑ i, βh i x * c1OutwardNormal hN Ω x i| := by
    intro x hx
    have e : ∀ i, βh i x = p x i := fun i => (hβh i).2 x hx
    simp only [e]
    exact hobl x hx
  obtain ⟨Cb, hCb⟩ := exists_im_bound_of_parabolic_source N hN hq1 hqt
    (setting_isC11Domain hset hN) hκ hK hδ (symmPart a) (fun i x => b x i) c βh γh
    (fun x _ i j => symmPart_symm x i j) hell (continuousOn_symmPart hset.2.1) hb_meas hb_bdd
    hc_meas hc_bdd hβhL hγhL hobl'
  -- boundary condition with the fixed extensions
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hΩu : Ω ≠ univ := fun h =>
    NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin N)) (h ▸ hΩb)
  have hBC : ∀ {z : EuclideanSpace ℝ (Fin N) → ℝ} {Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
      {D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ} {F : EuclideanSpace ℝ (Fin N) → ℝ},
      IsObliqueW2pSolution q Ω a b c p p0 k z Dz D2z F →
      IsW1pZeroOn q Ω (fun x => ∑ i, (βh i x : ℂ) * (Dz i x : ℂ) + (γh x : ℂ) * (z x : ℂ)) := by
    intro z Dz D2z F h
    obtain ⟨hK1, -, β', γ', hβ', hγ', hag, hZ⟩ := h
    have h1 : IsW1pZeroOn q Ω (fun x => ∑ i, (β' i x : ℂ) * (Dz i x : ℂ) +
        (γ' x : ℂ) * (z x : ℂ) - (0 : EuclideanSpace ℝ (Fin N) → ℂ) x) := by
      convert hZ using 2 with x
      push_cast
      simp
    have h2 := isW1pZeroOn_boundary_transfer hΩo hΩb hΩu hq1.le hqt.ne hK1 hβ' hβhL hγ' hγhL
      (fun x hx => ⟨fun i => ((hβh i).2 x hx).trans ((hag x hx).1 i).symm,
        (hγeq x hx).trans (hag x hx).2.symm⟩) h1
    convert h2 using 2 with x
    simp
  -- the equation with the symmetric part of `a`
  have hEq : ∀ {z : EuclideanSpace ℝ (Fin N) → ℝ} {Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
      {D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ} {F : EuclideanSpace ℝ (Fin N) → ℝ},
      IsObliqueW2pSolution q Ω a b c p p0 k z Dz D2z F →
      ∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, symmPart a x i j * D2z i j x +
        ∑ i, b x i * Dz i x + c x * z x = F x + k * z x := by
    intro z Dz D2z F h
    have hW := h.hasW2pWeakDerivs hΩb hq1.le
    have hs : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, D2z i j x = D2z j i x := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      exact HasW2pWeakDerivs.hess_symm hΩo hW i j
    filter_upwards [h.2.1, hs] with x hx hsx
    rw [sum_symmPart_mul_of_symm x hsx]
    simp only [strongOp] at hx
    linarith
  refine ⟨Cb, fun α τ u w gu gw hu hw hgu hgw => ?_⟩
  have hgu' : ContinuousOn (fun x => gu x + (α * u x - τ * w x)) (closure Ω) :=
    hgu.add ((continuousOn_const.mul hu.1).sub (continuousOn_const.mul hw.1))
  have hgw' : ContinuousOn (fun x => gw x + (τ * u x + α * w x)) (closure Ω) :=
    hgw.add ((continuousOn_const.mul hu.1).add (continuousOn_const.mul hw.1))
  obtain ⟨zu, Dzu, D2zu, hzu0, hzuu⟩ :=
    exists_krylov_of_isObliqueStrongSolution hset hkΩ hex hu hgu'
  obtain ⟨zw, Dzw, D2zw, hzw0, hzww⟩ :=
    exists_krylov_of_isObliqueStrongSolution hset hkΩ hex hw hgw'
  have hzu := hzu0.mono_exponent hΩv hq1.le hqq hq0t.ne
  have hzw := hzw0.mono_exponent hΩv hq1.le hqq hq0t.ne
  have eu : ∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, ((symmPart a x i j : ℝ) : ℂ) *
      (D2zu i j x : ℂ) + ∑ i, ((b x i : ℝ) : ℂ) * (Dzu i x : ℂ) + (c x : ℂ) * (zu x : ℂ) =
      -(α : ℂ) * (zu x : ℂ) + (τ : ℂ) * (zw x : ℂ) + (-(gu x : ℂ)) := by
    filter_upwards [hEq hzu, hzuu, hzww] with x h1 h2 h3
    have h4 : ∑ i, ∑ j, symmPart a x i j * D2zu i j x + ∑ i, b x i * Dzu i x + c x * zu x =
        -α * zu x + τ * zw x + -gu x := by
      rw [h1, h2, h3]; ring
    exact_mod_cast h4
  have ew : ∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, ((symmPart a x i j : ℝ) : ℂ) *
      (D2zw i j x : ℂ) + ∑ i, ((b x i : ℝ) : ℂ) * (Dzw i x : ℂ) + (c x : ℂ) * (zw x : ℂ) =
      -(τ : ℂ) * (zu x : ℂ) - (α : ℂ) * (zw x : ℂ) + (-(gw x : ℂ)) := by
    filter_upwards [hEq hzw, hzuu, hzww] with x h1 h2 h3
    have h4 : ∑ i, ∑ j, symmPart a x i j * D2zw i j x + ∑ i, b x i * Dzw i x + c x * zw x =
        -τ * zu x - α * zw x + -gw x := by
      rw [h1, h2, h3]; ring
    exact_mod_cast h4
  have hGc : ContinuousOn (fun x => (gu x : ℂ) + I * (gw x : ℂ)) (closure Ω) :=
    (Complex.continuous_ofReal.comp_continuousOn hgu).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hgw))
  have hGm : MemLp (fun x => (gu x : ℂ) + I * (gw x : ℂ)) q (volume.restrict Ω) :=
    hGc.memLp_restrict_of_subset_isCompact hΩb.isCompact_closure hΩo.measurableSet
      subset_closure q
  have hFm : MemLp (fun x => -(gu x : ℂ) + I * -(gw x : ℂ)) q (volume.restrict Ω) := by
    convert hGm.neg using 1
    funext x
    simp only [Pi.neg_apply]
    ring
  have hτ := hCb _ _ _ _ _ _ _ _ α τ hzu.1 hzw.1 (hBC hzu) (hBC hzw) hFm eu ew
  have e1 : eLpNorm (fun x => (zu x : ℂ) + I * (zw x : ℂ)) q (volume.restrict Ω) =
      eLpNorm (fun x => (u x : ℂ) + I * (w x : ℂ)) q (volume.restrict Ω) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hzuu, hzww] with x h1 h2
    rw [h1, h2]
  have e2 : eLpNorm (fun x => -(gu x : ℂ) + I * -(gw x : ℂ)) q (volume.restrict Ω) =
      eLpNorm (fun x => (gu x : ℂ) + I * (gw x : ℂ)) q (volume.restrict Ω) := by
    rw [← eLpNorm_neg]
    congr 1
    funext x
    simp only [Pi.neg_apply]
    ring
  rw [e1, e2] at hτ
  exact hτ

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
