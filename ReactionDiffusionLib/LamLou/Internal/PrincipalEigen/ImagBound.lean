/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.RealSolver
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import ReactionDiffusionLib.EllipticOblique.Internal.NonVacuity
import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.OfMain
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Resolvent
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ParabolicBound

/-!
# Eigenvalues in a vertical strip have bounded imaginary parts

The second input of item 2 of Lam–Lou, Theorem 1.3.6 (the uniform spectral gap) in the resolvent
route: eigenvalues `μ` of (1.23) with `A ≤ Re μ ≤ B` satisfy `|Im μ| ≤ M(A, B)`.

The real and imaginary parts `u`, `w` of an eigenfunction are strong solutions; by uniqueness of
strong solutions of `(L + k) v = f` they agree a.e. with the `W^{2,q₀}` solutions in Krylov's
class given by `setting_exists_shift_solution`, whose boundary condition lies in `W̊^1_{q₀}(Ω)`.
The parabolic bound `exists_im_bound_of_parabolic` (with the symmetric part of `a` and Lipschitz
extensions of `p`, `p_0`) then gives `|Im μ| ≤ C (1 + |Re μ|)`.

## Main statements

* `exists_krylov_of_isObliqueStrongSolution`
* `setting_exists_im_bound`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.3.6 and its proof.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Exercise 5.2.3.
-/

public section

open MeasureTheory Filter Set TauCeti.PDE
open Complex (I)
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.EllipticOblique
  ReactionDiffusionLib.EllipticOblique.Internal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- A strong solution of `L u = g` (`g ∈ C(Ω̄)`) agrees a.e. with a `W^{2,q₀}` solution of
`(L + k) z = g + k u` in Krylov's class, given the solvability statement of
`setting_exists_shift_solution`. -/
theorem exists_krylov_of_isObliqueStrongSolution (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {k : ℝ} (hk : ∀ x ∈ Ω, c x - k < 0) {q0 : ℝ≥0∞} {m : ℝ}
    (hex : ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn f (closure Ω) →
      ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
        IsObliqueStrongSolution Ω a b (fun x => c x - k) p p0 v f ∧
        (∃ M : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ M * dist x y ^ m) ∧
        ∃ (z : EuclideanSpace ℝ (Fin N) → ℝ) (Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
          (D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
          IsObliqueW2pSolution q0 Ω a b c p p0 k z Dz D2z (fun x => -f x) ∧
          z =ᵐ[volume.restrict Ω] v)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsObliqueStrongSolution Ω a b c p p0 u g)
    (hg : ContinuousOn g (closure Ω)) :
    ∃ (z : EuclideanSpace ℝ (Fin N) → ℝ) (Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      IsObliqueW2pSolution q0 Ω a b c p p0 k z Dz D2z (fun x => -(g x + k * u x)) ∧
      z =ᵐ[volume.restrict Ω] u := by
  obtain ⟨v, hv, -, z, Dz, D2z, hz, hzv⟩ :=
    hex (fun x => g x + k * u x) (hg.add (continuousOn_const.mul hu.1))
  have heq := eqOn_closure_of_isObliqueStrongSolution (setting_sub_const hset k) hk
    ((isObliqueStrongSolution_sub_const_iff k).1 hu) hv
  refine ⟨z, Dz, D2z, hz, hzv.trans ?_⟩
  filter_upwards [ae_restrict_mem (setting_isOpen hset).measurableSet] with x hx
  exact (heq (subset_closure hx)).symm

/-- **Bounded imaginary parts on vertical strips.** In the setting of Lam–Lou, §1.1, with
`N ≥ 1` and `p`, `p_0` Lipschitz on `∂Ω`, for every `A ≤ B` there is `M` with `|Im μ| ≤ M` for
every eigenvalue `μ` of (1.23) with `A ≤ Re μ ≤ B`. -/
theorem setting_exists_im_bound (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) :
    ∀ A B : ℝ, ∃ M : ℝ, ∀ μ : ℂ, IsObliqueEigenvalue Ω a b c p p0 μ → A ≤ μ.re →
      μ.re ≤ B → |μ.im| ≤ M := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  obtain ⟨k, hk, q0, hq01, hq0t, _m, _hm, hex⟩ := setting_exists_shift_solution hset hN hp hp0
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
  obtain ⟨C, hC⟩ := exists_im_bound_of_parabolic N hN hq01 hq0t (setting_isC11Domain hset hN)
    hκ hK hδ (symmPart a) (fun i x => b x i) c βh γh (fun x _ i j => symmPart_symm x i j) hell
    (continuousOn_symmPart hset.2.1) hb_meas hb_bdd hc_meas hc_bdd hβhL hγhL hobl'
  -- boundary condition with the fixed extensions
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hΩu : Ω ≠ univ := fun h =>
    NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin N)) (h ▸ hΩb)
  have hBC : ∀ {z : EuclideanSpace ℝ (Fin N) → ℝ} {Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
      {D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ} {F : EuclideanSpace ℝ (Fin N) → ℝ},
      IsObliqueW2pSolution q0 Ω a b c p p0 k z Dz D2z F →
      IsW1pZeroOn q0 Ω (fun x => ∑ i, (βh i x : ℂ) * (Dz i x : ℂ) + (γh x : ℂ) * (z x : ℂ)) := by
    intro z Dz D2z F h
    obtain ⟨hK1, -, β', γ', hβ', hγ', hag, hZ⟩ := h
    have h1 : IsW1pZeroOn q0 Ω (fun x => ∑ i, (β' i x : ℂ) * (Dz i x : ℂ) +
        (γ' x : ℂ) * (z x : ℂ) - (0 : EuclideanSpace ℝ (Fin N) → ℂ) x) := by
      convert hZ using 2 with x
      push_cast
      simp
    have h2 := isW1pZeroOn_boundary_transfer hΩo hΩb hΩu hq01.le hq0t.ne hK1 hβ' hβhL hγ' hγhL
      (fun x hx => ⟨fun i => ((hβh i).2 x hx).trans ((hag x hx).1 i).symm,
        (hγeq x hx).trans (hag x hx).2.symm⟩) h1
    convert h2 using 2 with x
    simp
  -- the equation with the symmetric part of `a`
  have hEq : ∀ {z : EuclideanSpace ℝ (Fin N) → ℝ} {Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
      {D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ} {F : EuclideanSpace ℝ (Fin N) → ℝ},
      IsObliqueW2pSolution q0 Ω a b c p p0 k z Dz D2z F →
      ∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, symmPart a x i j * D2z i j x +
        ∑ i, b x i * Dz i x + c x * z x = F x + k * z x := by
    intro z Dz D2z F h
    have hW := h.hasW2pWeakDerivs hΩb hq01.le
    have hs : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j, D2z i j x = D2z j i x := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      exact HasW2pWeakDerivs.hess_symm hΩo hW i j
    filter_upwards [h.2.1, hs] with x hx hsx
    rw [sum_symmPart_mul_of_symm x hsx]
    simp only [strongOp] at hx
    linarith
  intro A B
  refine ⟨|C| * (1 + (|A| + |B|)), fun μ hμ hA hB => ?_⟩
  obtain ⟨u, w, ⟨x₀, hx₀, hne0⟩, hu, hw⟩ := hμ
  have hgu : ContinuousOn (fun x => μ.re * u x - μ.im * w x) (closure Ω) :=
    (continuousOn_const.mul hu.1).sub (continuousOn_const.mul hw.1)
  have hgw : ContinuousOn (fun x => μ.im * u x + μ.re * w x) (closure Ω) :=
    (continuousOn_const.mul hu.1).add (continuousOn_const.mul hw.1)
  obtain ⟨zu, Dzu, D2zu, hzu, hzuu⟩ :=
    exists_krylov_of_isObliqueStrongSolution hset hkΩ hex hu hgu
  obtain ⟨zw, Dzw, D2zw, hzw, hzww⟩ :=
    exists_krylov_of_isObliqueStrongSolution hset hkΩ hex hw hgw
  have eu : ∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, ((symmPart a x i j : ℝ) : ℂ) *
      (D2zu i j x : ℂ) + ∑ i, ((b x i : ℝ) : ℂ) * (Dzu i x : ℂ) + (c x : ℂ) * (zu x : ℂ) =
      -(μ.re : ℂ) * (zu x : ℂ) + (μ.im : ℂ) * (zw x : ℂ) := by
    filter_upwards [hEq hzu, hzuu, hzww] with x h1 h2 h3
    have h4 : ∑ i, ∑ j, symmPart a x i j * D2zu i j x + ∑ i, b x i * Dzu i x + c x * zu x =
        -μ.re * zu x + μ.im * zw x := by
      rw [h1, h2, h3]; ring
    exact_mod_cast h4
  have ew : ∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, ((symmPart a x i j : ℝ) : ℂ) *
      (D2zw i j x : ℂ) + ∑ i, ((b x i : ℝ) : ℂ) * (Dzw i x : ℂ) + (c x : ℂ) * (zw x : ℂ) =
      -(μ.im : ℂ) * (zu x : ℂ) - (μ.re : ℂ) * (zw x : ℂ) := by
    filter_upwards [hEq hzw, hzuu, hzww] with x h1 h2 h3
    have h4 : ∑ i, ∑ j, symmPart a x i j * D2zw i j x + ∑ i, b x i * Dzw i x + c x * zw x =
        -μ.im * zu x - μ.re * zw x := by
      rw [h1, h2, h3]; ring
    exact_mod_cast h4
  have hnd : eLpNorm (fun x => (zu x : ℂ) + I * (zw x : ℂ)) q0 (volume.restrict Ω) ≠ 0 := by
    intro h0
    rw [eLpNorm_eq_zero_iff (zero_lt_one.trans hq01).ne'] at h0
    have hae : (fun x => (u x : ℂ) + I * (w x : ℂ)) =ᵐ[volume.restrict Ω] 0 := by
      filter_upwards [h0, hzuu, hzww] with x h1 h2 h3
      simp only [Pi.zero_apply] at h1 ⊢
      rw [← h2, ← h3]
      exact h1
    have hcont : ContinuousOn (fun x => (u x : ℂ) + I * (w x : ℂ)) Ω :=
      (Complex.continuous_ofReal.comp_continuousOn (hu.1.mono subset_closure)).add
        (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (hw.1.mono subset_closure)))
    have h5 := Measure.eqOn_open_of_ae_eq hae hΩo hcont continuousOn_const hx₀
    have hre : u x₀ = 0 := by simpa using congrArg Complex.re h5
    have him : w x₀ = 0 := by simpa using congrArg Complex.im h5
    rcases hne0 with h | h
    · exact h hre
    · exact h him
  have hτ := hC _ _ _ _ _ _ μ.re μ.im hzu.1 hzw.1 (hBC hzu) (hBC hzw) eu ew hnd
  have hre : |μ.re| ≤ |A| + |B| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, abs_nonneg B], by linarith [le_abs_self B, abs_nonneg A]⟩
  calc |μ.im| ≤ C * (1 + |μ.re|) := hτ
    _ ≤ |C| * (1 + |μ.re|) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (1 + (|A| + |B|)) := by gcongr

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
