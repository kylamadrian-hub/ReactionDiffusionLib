/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import PaperLib.Analysis.EllipticPDE.TubularProjection
import PaperLib.Analysis.EllipticPDE.RegularDomains
import PaperLib.Analysis.FreeBoundary.SmoothDomain
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A boundary chart in which the inward normal is the first coordinate direction (internal)

For a smooth bounded connected domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) and `x₀ ∈ ∂Ω` we construct a `C²` map
`F` on a ball `B_ρ(0)` (`IsNeumannChart`) with `F 0 = x₀`, injective with invertible derivative,
mapping `{z₀ > 0}` into `Ω`, `{z₀ = 0}` into `∂Ω` and `{z₀ < 0}` outside `Ω`, with open images of
smaller balls, and such that on `{z₀ = 0}` the derivative `DF(z) e₀` is a multiple of the inward
unit normal at `F z`. The construction (`exists_isNeumannChart`) is
`F(z) = Γ(z) + z₀ ∇ψ(Γ(z))`, `Γ(z) = Ψ(Φ(x₀) + P z)`,
where `(Φ, Ψ)` is a `C²` flattening chart of the `C²` domain `Ω` (`EllipticPDE.IsC2Domain`),
`P` the projection `z ↦ z − z₀ e₀` and `ψ` a `C³` local defining function (`Ω = {ψ > 0}`
near `x₀`). `DF(0)` is invertible because `∇ψ(x₀)` is transversal to the tangent hyperplane, and
the inverse function theorem gives the local injectivity; the sides of `{z₀ = 0}` are identified
by the mean value theorem for `ψ ∘ F` along `e₀`.

The local defining function `exists_localDefining3` is
`ReactionDiffusionLib.LamLou.Internal.exists_localDefining_of_isSmoothBoundedDomain`
(`LamLou/Internal/GenMaxPrinciple/SmoothBall.lean`) with `C³` in place of `C²`, same proof.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.isC2Domain_of_isSmoothConnectedDomain`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.exists_isNeumannChart`

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, §6.2 (boundary charts), §14.6 (distance function and normal coordinates).
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open Set Metric Filter TauCeti.PDE
open scoped NNReal Topology ContDiff RealInnerProductSpace Gradient

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- A smooth bounded connected domain is a `C²` domain. -/
theorem isC2Domain_of_isSmoothConnectedDomain (hn : 0 < n) {Ω : Set 𝔼}
    (hΩ : IsSmoothConnectedDomain Ω) : EllipticPDE.IsC2Domain hn Ω := by
  have hα : IsC2AlphaDomain hn Ω 1 := by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      obtain ⟨x, r, hr, hxr⟩ := PrincipalEigen.exists_eq_ball_of_dim_one
        hΩ.isSmoothBoundedDomain.isOpen hΩ.isSmoothBoundedDomain.isBounded hΩ.isConnected
      rw [hxr]
      exact isC2AlphaDomain_ball hn x hr le_rfl
    · exact IsSmoothBoundedDomain.toIsC2AlphaDomain h2 hΩ.isSmoothBoundedDomain
        hΩ.isConnected.nonempty le_rfl
  obtain ⟨ho, hb, hne, hch⟩ := (isC2AlphaDomain_iff hn Ω 1).1 hα
  refine (EllipticPDE.isC2Domain_iff hn Ω).2 ⟨ho, hb, hne, fun x₀ hx₀ => ?_⟩
  obtain ⟨U, V, Φ, Ψ, -, hU, hV, hx, h1, h2, h3, h4, h5, h6, -, -, h7⟩ := hch x₀ hx₀
  exact ⟨U, V, Φ, Ψ, hU, hV, hx, h1, h2, h3, h4, h5, h6, h7⟩

/-- **Local `C³` defining function of a smooth bounded domain** (the proof of
`exists_localDefining_of_isSmoothBoundedDomain`, with `C³`). -/
theorem exists_localDefining3 {Ω : Set 𝔼} (hΩ : IsSmoothBoundedDomain Ω) {z : 𝔼}
    (hz : z ∈ frontier Ω) :
    ∃ (U : Set 𝔼) (ψ : 𝔼 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiff ℝ 3 ψ ∧ (∀ x ∈ U, x ∈ Ω ↔ 0 < ψ x) ∧
        (∀ x ∈ U, x ∈ frontier Ω ↔ ψ x = 0) ∧ (∀ x ∈ U, gradient ψ x ≠ 0) := by
  obtain ⟨hΩo, -, hloc⟩ := isSmoothBoundedDomain_iff.1 hΩ
  obtain ⟨V, φ, hV, hzV, hφ, hφz, hgz, hVΩ⟩ := hloc z hz
  have hφ3 : ContDiff ℝ 3 φ := hφ.of_le (by simp)
  have hcontD : Continuous (fderiv ℝ φ) := hφ3.continuous_fderiv (by norm_num)
  set ψ : 𝔼 → ℝ := fun x ↦ -φ x with hψ
  have hfdψ : ∀ x, fderiv ℝ ψ x = -fderiv ℝ φ x := fun x ↦ by
    simp only [hψ, fderiv_fun_neg]
  set U := V ∩ {x | fderiv ℝ φ x ≠ 0} with hUdef
  have hU : IsOpen U := hV.inter (isOpen_ne_fun hcontD continuous_const)
  have hmemV : ∀ x ∈ V, x ∈ Ω ↔ 0 < ψ x := fun x hx ↦ by
    have h := congrArg (x ∈ ·) hVΩ
    simp only [mem_inter_iff, eq_iff_iff, mem_ofPred_eq, hx, true_and] at h
    rw [h, hψ, neg_pos]
  have hψc : Continuous ψ := hφ3.continuous.neg
  refine ⟨U, ψ, hU, ⟨hzV, (ReactionDiffusionLib.LamLou.Internal.gradient_ne_zero_iff).1 hgz⟩,
    hφ3.neg, fun x hx ↦ hmemV x hx.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hΩo.frontier_eq]
    constructor
    · rintro ⟨hcl, hnot⟩
      have hle : ψ x ≤ 0 := not_lt.1 fun h ↦ hnot ((hmemV x hx.1).2 h)
      refine le_antisymm hle (not_lt.1 fun hneg ↦ ?_)
      have hS : IsOpen (V ∩ ψ ⁻¹' Iio 0) := hV.inter (hψc.isOpen_preimage _ isOpen_Iio)
      obtain ⟨y, ⟨hyV, hyneg⟩, hyΩ⟩ := mem_closure_iff.1 hcl _ hS ⟨hx.1, hneg⟩
      have := (hmemV y hyV).1 hyΩ
      simp only [mem_preimage, mem_Iio] at hyneg
      linarith
    · intro h0
      refine ⟨?_, fun hxΩ ↦ by simpa [h0] using (hmemV x hx.1).1 hxΩ⟩
      by_contra hncl
      have hW : (closure Ω)ᶜ ∩ V ∈ 𝓝 x :=
        inter_mem (isClosed_closure.isOpen_compl.mem_nhds hncl) (hV.mem_nhds hx.1)
      have hmax : IsLocalMax ψ x := Filter.mem_of_superset hW fun y ⟨hy1, hy2⟩ ↦ by
        simp only [mem_ofPred_eq, h0]
        exact not_lt.1 fun h ↦ hy1 (subset_closure ((hmemV y hy2).2 h))
      have h1 := hmax.fderiv_eq_zero
      rw [hfdψ, neg_eq_zero] at h1
      exact hx.2 h1
  · rw [ReactionDiffusionLib.LamLou.Internal.gradient_ne_zero_iff, hfdψ, neg_ne_zero]
    exact hx.2

/-- The first coordinate direction `e₀`. -/
abbrev e0 (hn : 0 < n) : 𝔼 := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)

/-- The projection `z ↦ z − z₀ e₀`. -/
def proj0 (hn : 0 < n) : 𝔼 →L[ℝ] 𝔼 :=
  ContinuousLinearMap.id ℝ 𝔼 - (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).smulRight (e0 hn)

theorem proj0_apply (hn : 0 < n) (z : 𝔼) (k : Fin n) :
    proj0 hn z k = if k = ⟨0, hn⟩ then 0 else z k := by
  simp only [proj0, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

theorem proj0_e0 (hn : 0 < n) : proj0 hn (e0 hn) = 0 := by
  ext k; rw [proj0_apply]; split_ifs with h <;> simp [h]

theorem norm_proj0_add_le (hn : 0 < n) (z : 𝔼) {s : ℝ} (hs : |s| ≤ |z ⟨0, hn⟩|) :
    ‖proj0 hn z + s • e0 hn‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
  simp only [PiLp.add_apply, PiLp.smul_apply, proj0_apply, PiLp.single_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  split_ifs with h
  · subst h; simpa using sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2 |>.trans (le_of_eq (by
      rw [sq_abs]))
  · simp

/-- **Neumann chart** at `x₀ ∈ ∂Ω` on the ball `B_ρ(0)`. -/
structure IsNeumannChart (hn : 0 < n) (Ω : Set 𝔼) (x₀ : 𝔼) (ρ : ℝ) (F : 𝔼 → 𝔼) : Prop where
  pos : 0 < ρ
  zero : F 0 = x₀
  contDiffOn : ContDiffOn ℝ 2 F (ball 0 ρ)
  injOn : InjOn F (ball 0 ρ)
  det_ne : ∀ z ∈ ball (0 : 𝔼) ρ, (fderiv ℝ F z).det ≠ 0
  mem_of_pos : ∀ z ∈ ball (0 : 𝔼) ρ, 0 < z ⟨0, hn⟩ → F z ∈ Ω
  not_mem_of_neg : ∀ z ∈ ball (0 : 𝔼) ρ, z ⟨0, hn⟩ < 0 → F z ∉ Ω
  frontier_of_zero : ∀ z ∈ ball (0 : 𝔼) ρ, z ⟨0, hn⟩ = 0 → F z ∈ frontier Ω
  normal : ∀ z ∈ ball (0 : 𝔼) ρ, z ⟨0, hn⟩ = 0 →
    ∃ κ : ℝ, fderiv ℝ F z (e0 hn) = κ • inwardUnitNormal Ω (F z)
  isOpen_image : ∀ r ≤ ρ, IsOpen (F '' ball 0 r)

/-- Points of a flattening chart on the hyperplane `{y₀ = 0}` are boundary points. -/
theorem mem_frontier_of_chart (hn : 0 < n) {Ω U V : Set 𝔼} (hΩo : IsOpen Ω) {Φ Ψ : 𝔼 → 𝔼}
    (hV : IsOpen V) (hΨm : MapsTo Ψ V U) (hr : RightInvOn Ψ Φ V) (hΨc : ContinuousOn Ψ V)
    (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) {y : 𝔼} (hy : y ∈ V) (hy0 : y ⟨0, hn⟩ = 0) :
    Ψ y ∈ frontier Ω := by
  rw [hΩo.frontier_eq]
  refine ⟨?_, fun h => ?_⟩
  · have hcont : Tendsto (fun t : ℝ => Ψ (y + t • e0 hn)) (𝓝[>] 0) (𝓝 (Ψ y)) := by
      have h1 : Tendsto (fun t : ℝ => y + t • e0 hn) (𝓝 0) (𝓝 y) := by
        have : Continuous fun t : ℝ => y + t • e0 hn := by fun_prop
        simpa using this.tendsto 0
      exact ((hΨc.continuousAt (hV.mem_nhds hy)).tendsto.comp h1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hcont ?_
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, y + t • e0 hn ∈ V := by
      have : Continuous fun t : ℝ => y + t • e0 hn := by fun_prop
      exact this.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hy)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht htpos
    rw [hmem _ (hΨm ht), hr ht]
    simpa [hy0, PiLp.single_apply] using htpos
  · have := (hmem _ (hΨm hy)).1 h
    rw [hr hy, hy0] at this
    exact lt_irrefl _ this

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
