/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_15
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TimeConst
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# Time-independent potentials: periodic and elliptic principal eigenvalues (internal)

Lam–Lou, Remark 2.2.9 (p. 42), the case `c = c(x)`. The positive elliptic principal eigenfunction
`ψ` of `−dΔψ − c ψ = μ ψ`, `n · ∇ψ = 0` (Theorem 1.3.6), extended constantly in time, is a
positive periodic strong eigenfunction of `φ_t − dΔφ − c φ = μ φ` (`T = 1`):
`W^{2,1}_q` by `PrincipalEigen.isW21pSobolev_timeConst`, the classical boundary condition from the
continuous weak gradient (`hasFDerivAt_of_hasW2pWeakDerivs`). Item 4 of the periodic principal
eigenvalue then gives `λ₁(d) = μ₁(d)`, and Proposition 1.3.15 gives the monotonicity
in `d`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Qual.isPeriodicParabolicStrongSolution_timeConst`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Qual.rem_2_2_9`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Qual

open MeasureTheory Set Filter Topology ReactionDiffusionLib.LamLou TauCeti.PDE
open scoped NNReal ENNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Time-constant lift of an elliptic strong eigenfunction.** If `ψ` is a strong solution of
`−dΔψ − c' ψ = μ ψ`, `n · ∇ψ = 0`, and `c(x, t) = c'(x)` in `Ω × (0, 1]`, then `(x, t) ↦ ψ(x)`
is a periodic strong solution of `φ_t − dΔφ − c φ = μ φ`, `n · ∇φ = 0` with `T = 1`. -/
theorem isPeriodicParabolicStrongSolution_timeConst {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {d μ : ℝ} {c' : E → ℝ} {c : E × ℝ → ℝ}
    (hcc : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 1, c X = c' X.1) {ψ : E → ℝ}
    (hψ : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c'
      (fun x => -inwardUnitNormal Ω x) (fun _ => 0) ψ (fun x => μ * ψ x)) :
    IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun X => -inwardUnitNormal Ω X.1) 0 (fun X => ψ X.1) (fun X => μ * ψ X.1) := by
  obtain ⟨hψc, Du, D2u, hW, hDc, hL, hB⟩ := hψ
  -- the gradient as a continuous linear map
  set G : E × ℝ → E →L[ℝ] ℝ := fun X => ∑ i, Du i X.1 • EuclideanSpace.proj (𝕜 := ℝ) i with hG
  have hGapply : ∀ X v, G X v = ∑ i, Du i X.1 * v i := fun X v => by
    simp [hG, smul_eq_mul]
  have hGc : ContinuousOn G (closure Ω ×ˢ Icc 0 1) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((hDc i).comp continuousOn_fst
      fun X (hX : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1) => hX.1).smul continuousOn_const
  have hφc : ContinuousOn (fun X : E × ℝ => ψ X.1) (closure Ω ×ˢ Icc 0 1) :=
    hψc.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1) => hX.1
  have hW2 := hW 2 (by norm_num) (by simp)
  have hGd : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => ψ y) (G X) X.1 := fun X hX =>
    Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩ hW2 (hψc.mono subset_closure)
      (fun i => (hDc i).mono subset_closure) X.1 hX.1
  have hGB : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1,
      G X (-inwardUnitNormal Ω X.1) + (0 : E × ℝ → ℝ) X * ψ X.1 = 0 := by
    intro X hX
    have h := hB X.1 hX.1
    rw [hGapply]
    simp only [Pi.zero_apply, zero_mul, add_zero] at h ⊢
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨fun q hq => ?_, ⟨hφc, G, hGc, hGd, fun X hX => (hGB X hX).le⟩,
    ⟨hφc, G, hGc, hGd, fun X hX => (hGB X hX).ge⟩, fun x _ => rfl⟩
  -- the interior equation
  have hq' : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hWq := hW (ENNReal.ofReal q) (by simpa using hq) (lt_top_iff_ne_top.2 hq')
  refine ⟨0, fun i X => Du i X.1, fun i j X => D2u i j X.1, ?_, ?_⟩
  · have h := PrincipalEigen.isW21pSobolev_timeConst hΩ hΩb hq.le hWq
    convert h using 1
  · have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
        -GilbargTrudinger.strongOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c' ψ Du D2u
          X.1 = μ * ψ X.1 :=
      (PrincipalEigen.measurePreserving_fst_restrict (Ω := Ω)
        (I := Ioc (0 : ℝ) 1)).quasiMeasurePreserving.ae hL
    have hmem : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)), X ∈ Ω ×ˢ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioc)
    filter_upwards [hae, hmem] with X hX hXm
    simp only [GilbargTrudinger.strongOp] at hX
    simp only [Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      sub_zero, zero_sub] at hX ⊢
    rw [hcc X hXm]
    linarith

/-- The `x`-slice at `t = 0` of a function Hölder on `Ω̄ × ℝ` is Hölder on `Ω`. -/
theorem holderOnWith_slice_zero {Ω : Set E} {c : E × ℝ → ℝ} {K α : ℝ≥0}
    (hc : HolderOnWith K α c (closure Ω ×ˢ univ)) :
    HolderOnWith K α (fun x => c (x, 0)) Ω := by
  intro x hx y hy
  have h := hc (x, 0) ⟨subset_closure hx, mem_univ _⟩ (y, 0) ⟨subset_closure hy, mem_univ _⟩
  simpa [Prod.edist_eq] using h

/-- **Lam–Lou, Remark 2.2.9** (internal form of `lamlou_rem_2_2_9`). -/
theorem rem_2_2_9 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hct : ∀ x ∈ Ω, ∀ t s : ℝ, c (x, t) = c (x, s))
    {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) :
    (∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) =
        sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) ∧
      MonotoneOn lam1 (Ioi 0) := by
  set c' : E → ℝ := fun x => c (x, 0) with hc'
  have hsl : ∀ t : ℝ, (fun x => c (x, t)) '' Ω = c' '' Ω := fun t =>
    image_congr fun x hx => hct x hx t 0
  have hav : (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω = c' '' Ω := by
    refine image_congr fun x hx => ?_
    have : (fun t => c (x, t)) = fun _ => c' x := funext fun t => hct x hx t 0
    simp [this]
  refine ⟨by simp [hsl, hav], ?_⟩
  -- the elliptic problem
  obtain ⟨K, hK⟩ := hc
  have hc'H : HolderOnWith K α c' Ω := holderOnWith_slice_zero hK
  have hc'c : ContinuousOn c' (closure Ω) :=
    (hK.continuousOn hα).comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, mem_univ _⟩
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isSmoothBoundedDomain.isBounded
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hex : ∀ d : ℝ, 0 < d → ∃ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c' (fun x => -inwardUnitNormal Ω x)
      (fun _ => 0) μ := fun d hd =>
    lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const, hc'c,
      SmallDiffusion.ell_smul_one hd, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
      ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  set μ1 : ℝ → ℝ := fun d => if hd : 0 < d then Classical.choose (hex d hd) else 0 with hμ1
  have hμ1e : ∀ d, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c' (fun x => -inwardUnitNormal Ω x)
      (fun _ => 0) (μ1 d) := fun d hd => by
    simp only [hμ1, hd, dite_true]
    exact Classical.choose_spec (hex d hd)
  -- `λ₁(d) = μ₁(d)`
  have heq : ∀ d, 0 < d → lam1 d = μ1 d := by
    intro d hd
    obtain ⟨ψ, hψ, hψpos, -⟩ := hμ1e d hd
    obtain ⟨-, -, -, -, -, -, h4⟩ := hlam1 d hd
    have hcc : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 1, c X = c' X.1 := fun X hX => by
      simpa [hc'] using hct X.1 hX.1 X.2 0
    have hlift := isPeriodicParabolicStrongSolution_timeConst hΩo hΩb hcc hψ
    obtain ⟨x₀, hx₀⟩ := hΩ.isConnected.nonempty
    exact (h4 (μ1 d) _ hlift (fun X hX => (hψpos X.1 hX.1).le)
      ⟨(x₀, 1), ⟨hx₀, by norm_num, le_rfl⟩, (hψpos x₀ (subset_closure hx₀)).ne'⟩).symm
  have hmono := (lamlou_prop_1_3_15 hΩ hα hα1 ⟨K, hc'H⟩ (p0 := fun _ => 0)
    (fun _ _ => le_rfl)
    ⟨continuousOn_const, contDiffOn_const, 0, fun x _ => by simp, fun x _ y _ => by simp⟩
    hμ1e).2.1
  intro d hd d' hd' hdd'
  rw [heq d hd, heq d' hd']
  exact hmono hd hd' hdd'

end ReactionDiffusionLib.LamLou.Internal.Ch02Qual

end
