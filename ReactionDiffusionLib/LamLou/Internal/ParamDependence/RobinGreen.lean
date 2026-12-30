/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus

/-!
# Green's second identity for the Robin problem (towards Lam–Lou, Proposition 1.3.15)

The proof of Proposition 1.3.15 (p. 21, (1.39)) uses `∫_Ω φ_1 Δφ_1' = ∫_Ω φ_1' Δφ_1` for two
functions with the same Robin condition `n · ∇φ + p^0 φ = 0`. This file proves
`∫_Ω (g Δu − u Δg) = 0` whenever the flux `g ∇u − u ∇g` has zero normal component on `∂Ω`, on
every bounded smooth connected domain (`robinGreen_of_isSmoothConnectedDomain`), by the cut-off
argument of `ZeroFlux.lean`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.HasDefiningFunction`
* `Internal.ParamDependence.hasDefiningFunction_of_isSmoothConnectedDomain`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.integral_eq_zero_of_cutoff_identity`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.integral_sym_eq_zero_of_definingFunction`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.RobinGreen`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.robinGreen_of_isSmoothConnectedDomain`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal

variable {N : ℕ}

/-- `ρ` is a `C²` defining function of `Ω` whose gradient on `∂Ω` is a nonzero, positive multiple
of the inward unit normal. -/
@[expose] def HasDefiningFunction (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ ρ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 2 ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
    (∀ x ∉ Ω, ρ x ≤ 0) ∧
    (∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2) ∧
    ∀ x ∈ frontier Ω, ∃ k : ℝ, 0 < k ∧ ∀ i,
      fderiv ℝ ρ x (EuclideanSpace.single i 1) = k * TauCeti.PDE.inwardUnitNormal Ω x i

/-- Every bounded smooth connected domain has a defining function (all dimensions). -/
theorem hasDefiningFunction_of_isSmoothConnectedDomain {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) : HasDefiningFunction Ω := by
  obtain ⟨hΩs, hΩc⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.1 hΩ
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · -- a point: `Ω = univ`, no boundary
      have huniv : Ω = univ := by
        obtain ⟨y, hy⟩ := hΩc.nonempty
        exact eq_univ_of_forall fun x => (Subsingleton.elim x y) ▸ hy
      refine ⟨fun _ => 1, contDiff_const, fun _ _ => one_pos, fun x hx => ?_, ?_, ?_⟩
      · exact absurd (huniv ▸ mem_univ x) hx
      · rw [huniv, frontier_univ]
        exact fun x hx => absurd hx (notMem_empty x)
      · rw [huniv, frontier_univ]
        exact fun x hx => absurd hx (notMem_empty x)
    · obtain ⟨a, b, hab, rfl⟩ := eq_interval_of_isConnected hΩs.isOpen hΩs.isBounded hΩc
      set p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
      set ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w => (p w - a) * (b - p w)
      have hp : ∀ w, p w = w 0 := fun w => rfl
      have hρd : ∀ w, HasFDerivAt ρ ((p w - a) • (-p) + (b - p w) • p) w := fun w => by
        have h1 : HasFDerivAt (fun w => p w - a) p w := p.hasFDerivAt.sub_const a
        have h2 : HasFDerivAt (fun w => b - p w) (-p) w := p.hasFDerivAt.const_sub b
        exact h1.mul h2
      have hρ' : ∀ w, fderiv ℝ ρ w (EuclideanSpace.single 0 1) = (b - w 0) - (w 0 - a) := by
        intro w
        rw [(hρd w).fderiv]
        simp [p]
        ring
      have hfr : ∀ x ∈ frontier {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b},
          x 0 = a ∨ x 0 = b := by
        intro x hx
        have hcl : closure {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} ⊆
            {w : EuclideanSpace ℝ (Fin 1) | a ≤ w 0 ∧ w 0 ≤ b} :=
          closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
            ((isClosed_le continuous_const p.continuous).inter
              (isClosed_le p.continuous continuous_const))
        have h1 := hcl hx.1
        have h2 : x ∉ {w : EuclideanSpace ℝ (Fin 1) | a < w 0 ∧ w 0 < b} := fun h =>
          hx.2 (by rw [hΩs.isOpen.interior_eq]; exact h)
        by_contra hne
        push Not at hne
        exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hne.1), lt_of_le_of_ne h1.2 hne.2⟩
      refine ⟨ρ, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
        fun x hx => ⟨b - a, by linarith, fun i => ?_⟩⟩
      · have := p.contDiff (n := 2)
        exact (this.sub contDiff_const).mul (contDiff_const.sub this)
      · rcases hx with ⟨h1, h2⟩
        simp only [ρ, hp]
        exact mul_pos (by linarith) (by linarith)
      · simp only [ρ, hp]
        by_cases h1 : a < x 0
        · have h2 : b ≤ x 0 := by
            by_contra h
            exact hx ⟨h1, not_le.1 h⟩
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · rw [Fin.sum_univ_one, hρ']
        rcases hfr x hx with h | h <;> rw [h] <;> nlinarith
      · have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rw [hρ']
        rcases hfr x hx with h | h
        · rw [TauCeti.PDE.inwardUnitNormal_slab_of_eq_left 0 hab h, h]
          simp
        · rw [TauCeti.PDE.inwardUnitNormal_slab_of_eq_right 0 hab h, h]
          simp
  · obtain ⟨ρ, hρ, hpos, hfr, hneg, hgr⟩ := TauCeti.PDE.exists_globalSmoothDefiningFunction hN hΩs
    have hΩo : IsOpen Ω := hΩs.isOpen
    have hn : ∀ x ∈ frontier Ω, TauCeti.PDE.inwardUnitNormal Ω x = gradient ρ x := fun x hx =>
      TauCeti.PDE.inwardUnitNormal_eq_of_unique (((hgr x hx).2 _).2 rfl)
        fun ν' h => ((hgr x hx).2 ν').1 h
    refine ⟨ρ, hρ.of_le (by simp), hpos, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ⟨1, one_pos, fun i => ?_⟩⟩
    · by_cases hc : x ∈ closure Ω
      · exact (hfr x ⟨hc, by rwa [hΩo.interior_eq]⟩).le
      · exact (hneg x hc).le
    · have h1 := (hgr x hx).1
      have : ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 = ‖gradient ρ x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [fderiv_single_eq_gradient]
      rw [this, h1]
      norm_num
    · rw [one_mul, hn x hx, fderiv_single_eq_gradient]

section Cutoff

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **The cut-off limit.** If `∫_Ω χ_k f = −∫_Ω G X · ∇χ_k` for the cut-offs
`χ_k = bdryCutoff ρ (1/(k+1))`, with `X · ∇ρ = 0` on `∂Ω`, then `∫_Ω f = 0`. -/
theorem integral_eq_zero_of_cutoff_identity (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x) (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    {f G : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IntegrableOn f Ω)
    {X : Fin N → EuclideanSpace ℝ (Fin N) → ℝ} (hX : ∀ i, ContinuousOn (X i) (closure Ω))
    (hG : ContinuousOn G (closure Ω))
    (hflux : ∀ x ∈ frontier Ω, ∑ i, X i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0)
    (heq : ∀ k : ℕ, ∫ x in Ω, bdryCutoff ρ (1 / ((k : ℝ) + 1)) x * f x =
      -∫ x in Ω, G x * ∑ i, X i x *
        fderiv ℝ (bdryCutoff ρ (1 / ((k : ℝ) + 1))) x (EuclideanSpace.single i 1)) :
    ∫ x in Ω, f x = 0 := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hR := (tendsto_flux_integral hΩ hΩb hρ hin hout hX hG hflux hgrad).neg
  rw [neg_zero] at hR
  have hL : Tendsto (fun k : ℕ => ∫ x in Ω, bdryCutoff ρ (1 / ((k : ℝ) + 1)) x * f x) atTop
      (𝓝 (∫ x in Ω, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => ((contDiff_bdryCutoff hρ1).continuous.aestronglyMeasurable).mul
        hf.aestronglyMeasurable) hf.norm (fun k => Eventually.of_forall fun x => ?_)
      ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg bdryCutoff_nonneg]
      exact bdryCutoff_le_one
    · have hρx := hin x hx
      have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ρ x / 2 :=
        (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 _ (half_pos hρx)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
      change f x = bdryCutoff ρ (1 / ((k : ℝ) + 1)) x * f x
      rw [bdryCutoff_eq_one (hεpos k) (by linarith), one_mul]
  exact tendsto_nhds_unique hL (hR.congr fun k => (heq k).symm)

/-- **Green's second identity with vanishing flux**: for `u, g` of the strong class with
`(g ∇u − u ∇g) · ∇ρ = 0` on `∂Ω`, `∫_Ω (g Δu − u Δg) = 0`. -/
theorem integral_sym_eq_zero_of_definingFunction (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x)
    (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ} {Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2u D2g : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : HasW2pWeakDerivs Ω 2 u Du D2u) (huc : ContinuousOn u (closure Ω))
    (hDuc : ∀ i, ContinuousOn (Du i) (closure Ω))
    (hg : HasW2pWeakDerivs Ω 2 g Dg D2g) (hgc : ContinuousOn g (closure Ω))
    (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω))
    (hflux : ∀ x ∈ frontier Ω, ∑ i, (g x * Du i x - u x * Dg i x) *
      fderiv ℝ ρ x (EuclideanSpace.single i 1) = 0) :
    ∫ x in Ω, (g x * ∑ i, D2u i i x - u x * ∑ i, D2g i i x) = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have lap : ∀ (w : EuclideanSpace ℝ (Fin N) → ℝ) (Dw : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (D2w : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ) (F : EuclideanSpace ℝ (Fin N) → ℝ),
      HasW2pWeakDerivs Ω 2 w Dw D2w → ContinuousOn F (closure Ω) →
      IntegrableOn (fun x => F x * ∑ i, D2w i i x) Ω := fun w Dw D2w F hw hF => by
    have hm : MemLp (fun x => ∑ i, D2w i i x) 2 (volume.restrict Ω) :=
      memLp_finsetSum _ fun i _ => hw.2.2.2.1 i i
    exact (PrincipalEigen.memLp_mul_of_continuousOn hΩ hΩb hm hF).integrable (by norm_num)
  have cross : ContinuousOn (fun x => ∑ i, Dg i x * Du i x) (closure Ω) :=
    continuousOn_finsetSum _ fun i _ => (hDgc i).mul (hDuc i)
  have hf : IntegrableOn (fun x => g x * ∑ i, D2u i i x - u x * ∑ i, D2g i i x) Ω :=
    (lap _ _ _ _ hu hgc).sub (lap _ _ _ _ hg huc)
  refine integral_eq_zero_of_cutoff_identity hΩ hΩb hρ hin hout hgrad hf
    (X := fun i x => g x * Du i x - u x * Dg i x) (G := fun _ => 1)
    (fun i => (hgc.mul (hDuc i)).sub (huc.mul (hDgc i))) continuousOn_const hflux fun k => ?_
  set χ := bdryCutoff ρ (1 / ((k : ℝ) + 1))
  have hχ : ContDiff ℝ 1 χ := contDiff_bdryCutoff hρ1
  have hχc := hasCompactSupport_bdryCutoff hΩb hρ.continuous hout (hεpos k)
  have hχs := tsupport_bdryCutoff_subset_domain hρ.continuous hout (hεpos k)
  have hχΩ : ContinuousOn χ (closure Ω) := hχ.continuous.continuousOn
  have hdχ : ∀ i : Fin N, Continuous fun x => fderiv ℝ χ x (EuclideanSpace.single i 1) :=
    fun i => (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have A1 := setIntegral_mul_flux_eq hΩ hΩb hu hDuc hg hgc hDgc hχ hχc hχs
  have A2 := setIntegral_mul_flux_eq hΩ hΩb hg hDgc hu huc hDuc hχ hχc hχs
  have i1 : IntegrableOn (fun x => χ x * (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x)) Ω := by
    have := (lap _ _ _ _ hu (hχΩ.mul hgc)).add
      (integrableOn_of_continuousOn_closure hΩb (hχΩ.mul cross))
    refine this.congr_fun (fun x _ => ?_) hΩ.measurableSet
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have i2 : IntegrableOn (fun x => χ x * (u x * ∑ i, D2g i i x + ∑ i, Du i x * Dg i x)) Ω := by
    have cross2 : ContinuousOn (fun x => ∑ i, Du i x * Dg i x) (closure Ω) :=
      continuousOn_finsetSum _ fun i _ => (hDuc i).mul (hDgc i)
    have := (lap _ _ _ _ hg (hχΩ.mul huc)).add
      (integrableOn_of_continuousOn_closure hΩb (hχΩ.mul cross2))
    refine this.congr_fun (fun x _ => ?_) hΩ.measurableSet
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have j1 : IntegrableOn (fun x => g x * ∑ i, Du i x * fderiv ℝ χ x
      (EuclideanSpace.single i 1)) Ω :=
    integrableOn_of_continuousOn_closure hΩb
      (hgc.mul (continuousOn_finsetSum _ fun i _ => (hDuc i).mul (hdχ i).continuousOn))
  have j2 : IntegrableOn (fun x => u x * ∑ i, Dg i x * fderiv ℝ χ x
      (EuclideanSpace.single i 1)) Ω :=
    integrableOn_of_continuousOn_closure hΩb
      (huc.mul (continuousOn_finsetSum _ fun i _ => (hDgc i).mul (hdχ i).continuousOn))
  have eL : ∫ x in Ω, χ x * (g x * ∑ i, D2u i i x - u x * ∑ i, D2g i i x) =
      (∫ x in Ω, χ x * (g x * ∑ i, D2u i i x + ∑ i, Dg i x * Du i x)) -
        ∫ x in Ω, χ x * (u x * ∑ i, D2g i i x + ∑ i, Du i x * Dg i x) := by
    rw [← integral_sub i1 i2]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
    have : ∑ i, Dg i x * Du i x = ∑ i, Du i x * Dg i x :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [this]
    ring
  have eR : ∫ x in Ω, (fun _ => (1 : ℝ)) x * ∑ i, (g x * Du i x - u x * Dg i x) *
      fderiv ℝ χ x (EuclideanSpace.single i 1) =
      (∫ x in Ω, g x * ∑ i, Du i x * fderiv ℝ χ x (EuclideanSpace.single i 1)) -
        ∫ x in Ω, u x * ∑ i, Dg i x * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    rw [← integral_sub j1 j2]
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
    simp only [one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eL, eR, A1, A2]
  ring

end Cutoff

/-- **Green's second identity for the Robin condition** `n · ∇w + p⁰ w = 0` (written with the
inward normal: `n_in · ∇w = p⁰ w`) on `Ω`, for the strong class. -/
@[expose] def RobinGreen (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (p0 : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ (u g : EuclideanSpace ℝ (Fin N) → ℝ) (Du Dg : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u D2g : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
    HasW2pWeakDerivs Ω 2 u Du D2u → ContinuousOn u (closure Ω) →
    (∀ i, ContinuousOn (Du i) (closure Ω)) →
    (∀ x ∈ frontier Ω, ∑ i, TauCeti.PDE.inwardUnitNormal Ω x i * Du i x = p0 x * u x) →
    HasW2pWeakDerivs Ω 2 g Dg D2g → ContinuousOn g (closure Ω) →
    (∀ i, ContinuousOn (Dg i) (closure Ω)) →
    (∀ x ∈ frontier Ω, ∑ i, TauCeti.PDE.inwardUnitNormal Ω x i * Dg i x = p0 x * g x) →
    ∫ x in Ω, (g x * ∑ i, D2u i i x - u x * ∑ i, D2g i i x) = 0

/-- `RobinGreen Ω p⁰` on every bounded smooth connected domain, for every `p⁰`. -/
theorem robinGreen_of_isSmoothConnectedDomain {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) (p0 : EuclideanSpace ℝ (Fin N) → ℝ) :
    RobinGreen Ω p0 := by
  obtain ⟨hΩs, -⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.1 hΩ
  obtain ⟨ρ, hρ, hin, hout, hgrad, hnormal⟩ := hasDefiningFunction_of_isSmoothConnectedDomain hΩ
  intro u g Du Dg D2u D2g hu huc hDuc huB hg hgc hDgc hgB
  refine integral_sym_eq_zero_of_definingFunction hΩs.isOpen hΩs.isBounded hρ hin hout hgrad
    hu huc hDuc hg hgc hDgc fun x hx => ?_
  obtain ⟨k, -, hk⟩ := hnormal x hx
  simp only [hk]
  have h1 := huB x hx
  have h2 := hgB x hx
  calc ∑ i, (g x * Du i x - u x * Dg i x) * (k * TauCeti.PDE.inwardUnitNormal Ω x i)
      = k * (g x * ∑ i, TauCeti.PDE.inwardUnitNormal Ω x i * Du i x -
          u x * ∑ i, TauCeti.PDE.inwardUnitNormal Ω x i * Dg i x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by
        rw [h1, h2]
        ring

section Sign

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {ρ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **The one-sided cut-off limit.** If `∫_Ω χ_k f = −∫_Ω X · ∇χ_k` for the cut-offs and
`X · ∇ρ ≥ 0` on `∂Ω` (outward flux `≤ 0`), then `∫_Ω f ≤ 0`. -/
theorem integral_nonpos_of_cutoff_identity (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hρ : ContDiff ℝ 2 ρ) (hin : ∀ x ∈ Ω, 0 < ρ x) (hout : ∀ x ∉ Ω, ρ x ≤ 0)
    (hgrad : ∀ x ∈ frontier Ω, 0 < ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IntegrableOn f Ω)
    {X : Fin N → EuclideanSpace ℝ (Fin N) → ℝ} (hX : ∀ i, ContinuousOn (X i) (closure Ω))
    (hflux : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, X i x * fderiv ℝ ρ x (EuclideanSpace.single i 1))
    (heq : ∀ k : ℕ, ∫ x in Ω, bdryCutoff ρ (1 / ((k : ℝ) + 1)) x * f x =
      -∫ x in Ω, ∑ i, X i x *
        fderiv ℝ (bdryCutoff ρ (1 / ((k : ℝ) + 1))) x (EuclideanSpace.single i 1)) :
    ∫ x in Ω, f x ≤ 0 := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hρd : Differentiable ℝ ρ := hρ1.differentiable one_ne_zero
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hgc : ∀ i : Fin N, Continuous fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1) :=
    fun i => (hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set F : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    ∑ i, X i x * fderiv ℝ ρ x (EuclideanSpace.single i 1) with hFdef
  set P : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    ∑ i, (fderiv ℝ ρ x (EuclideanSpace.single i 1)) ^ 2 with hPdef
  have hFc : ContinuousOn F (closure Ω) :=
    continuousOn_finsetSum _ fun i _ => (hX i).mul (hgc i).continuousOn
  have hPcont : Continuous P := continuous_finsetSum _ fun i _ => (hgc i).pow 2
  have hP0 : ∀ x, 0 ≤ P x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  set A := ∑ i : Fin N, ∫ x in Ω, |fderiv ℝ (fun y => fderiv ℝ ρ y
    (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)|
  have hA : 0 ≤ A := by
    have := integral_bdryWeight_mul_le hΩ hΩb hρ hout (ε := 1) one_pos
    refine le_trans ?_ this
    exact setIntegral_nonneg hΩ.measurableSet fun x _ =>
      mul_nonneg (bdryWeight_nonneg one_pos) (hP0 x)
  have hL : Tendsto (fun k : ℕ => ∫ x in Ω, bdryCutoff ρ (1 / ((k : ℝ) + 1)) x * f x) atTop
      (𝓝 (∫ x in Ω, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => ((contDiff_bdryCutoff hρ1).continuous.aestronglyMeasurable).mul
        hf.aestronglyMeasurable) hf.norm (fun k => Eventually.of_forall fun x => ?_)
      ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx => ?_))
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg bdryCutoff_nonneg]
      exact bdryCutoff_le_one
    · have hρx := hin x hx
      have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ρ x / 2 :=
        (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 _ (half_pos hρx)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
      change f x = bdryCutoff ρ (1 / ((k : ℝ) + 1)) x * f x
      rw [bdryCutoff_eq_one (hεpos k) (by linarith), one_mul]
  -- for every `η > 0` the integrals are eventually `≤ η A`
  have hbound : ∀ η > 0, ∫ x in Ω, f x ≤ η * A := by
    intro η hη
    obtain ⟨δ, hδ, hδF⟩ := exists_abs_le_mul_of_frontier hΩ hΩb hρ.continuous hin
      (F := fun x => min (F x) 0) (hFc.inf continuousOn_const) hPcont.continuousOn
      (fun x hx => min_eq_right (hflux x hx)) hgrad hη
    obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (half_pos hδ)
    refine le_of_tendsto hL (Filter.eventually_atTop.2 ⟨k0, fun k hk => ?_⟩)
    rw [heq k]
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := hεpos k
    have hεδ : 2 * ε ≤ δ := by
      have : ε ≤ 1 / ((k0 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      linarith
    have hpt : ∀ x, ∑ i, X i x * fderiv ℝ (bdryCutoff ρ ε) x (EuclideanSpace.single i 1) =
        bdryWeight ρ ε x * F x := by
      intro x
      simp only [hFdef, fderiv_bdryCutoff hρd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hpt]
    have hint : IntegrableOn (fun x => η * (bdryWeight ρ ε x * P x)) Ω :=
      integrableOn_of_continuousOn_closure hΩb
        ((continuous_const.mul ((continuous_bdryWeight hρ.continuous).mul hPcont)).continuousOn)
    have hint2 : IntegrableOn (fun x => -(bdryWeight ρ ε x * F x)) Ω :=
      integrableOn_of_continuousOn_closure hΩb
        (((continuous_bdryWeight hρ.continuous).continuousOn.mul hFc).neg)
    rw [← integral_neg]
    calc ∫ x in Ω, -(bdryWeight ρ ε x * F x) ≤ ∫ x in Ω, η * (bdryWeight ρ ε x * P x) := by
          refine setIntegral_mono_on hint2 hint hΩ.measurableSet fun x hx => ?_
          have hw := bdryWeight_nonneg (ρ := ρ) (x := x) hε
          by_cases hw0 : bdryWeight ρ ε x = 0
          · rw [hw0]
            simp
          · have h1 := hδF x hx ((bdryWeight_ne_zero hε hw0).2.trans hεδ)
            have h2 : -(η * P x) ≤ F x := by
              have := neg_abs_le (min (F x) 0)
              have := min_le_left (F x) 0
              linarith
            nlinarith
      _ = η * ∫ x in Ω, bdryWeight ρ ε x * P x := integral_const_mul _ _
      _ ≤ η * A := mul_le_mul_of_nonneg_left (integral_bdryWeight_mul_le hΩ hΩb hρ hout hε)
          hη.le
  by_contra hcon
  have hpos : 0 < ∫ x in Ω, f x := not_le.1 hcon
  have := hbound ((∫ x in Ω, f x) / (2 * (A + 1))) (by positivity)
  have h2 : (∫ x in Ω, f x) / (2 * (A + 1)) * A < ∫ x in Ω, f x := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The energy inequality for the Robin condition with `p⁰ ≥ 0`**: if `n_in · ∇φ = p⁰ φ` on
`∂Ω` (that is, `n · ∇φ + p⁰ φ = 0`) and `p⁰ ≥ 0`, then `∫_Ω (φ Δφ + |∇φ|²) ≤ 0`
(`= −∫_{∂Ω} p⁰ φ²`). -/
theorem integral_mul_laplacian_add_sq_nonpos {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {p0 : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    {D2φ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
    (hW : HasW2pWeakDerivs Ω 2 φ Dφ D2φ) (hφc : ContinuousOn φ (closure Ω))
    (hDc : ∀ i, ContinuousOn (Dφ i) (closure Ω))
    (hB : ∀ x ∈ frontier Ω, ∑ i, TauCeti.PDE.inwardUnitNormal Ω x i * Dφ i x = p0 x * φ x) :
    ∫ x in Ω, (φ x * ∑ i, D2φ i i x + ∑ i, Dφ i x * Dφ i x) ≤ 0 := by
  obtain ⟨hΩs, -⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  obtain ⟨ρ, hρ, hin, hout, hgrad, hnormal⟩ := hasDefiningFunction_of_isSmoothConnectedDomain hΩ
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hεpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hm : MemLp (fun x => ∑ i, D2φ i i x) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ fun i _ => hW.2.2.2.1 i i
  have hf : IntegrableOn (fun x => φ x * ∑ i, D2φ i i x + ∑ i, Dφ i x * Dφ i x) Ω :=
    ((PrincipalEigen.memLp_mul_of_continuousOn hΩo hΩb hm hφc).integrable (by norm_num)).add
      (integrableOn_of_continuousOn_closure hΩb
        (continuousOn_finsetSum _ fun i _ => (hDc i).mul (hDc i)))
  refine integral_nonpos_of_cutoff_identity hΩo hΩb hρ hin hout hgrad hf
    (X := fun i x => φ x * Dφ i x) (fun i => hφc.mul (hDc i)) (fun x hx => ?_) fun k => ?_
  · obtain ⟨k, hk, hkn⟩ := hnormal x hx
    simp only [hkn]
    have h1 := hB x hx
    have e : ∑ i, φ x * Dφ i x * (k * TauCeti.PDE.inwardUnitNormal Ω x i) =
        k * φ x * ∑ i, TauCeti.PDE.inwardUnitNormal Ω x i * Dφ i x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1]
    have : 0 ≤ p0 x * (φ x * φ x) := mul_nonneg (hp0 x hx) (mul_self_nonneg _)
    nlinarith
  · have A := setIntegral_mul_flux_eq hΩo hΩb hW hDc hW hφc hDc (contDiff_bdryCutoff hρ1)
      (hasCompactSupport_bdryCutoff hΩb hρ.continuous hout (hεpos k))
      (tsupport_bdryCutoff_subset_domain hρ.continuous hout (hεpos k))
    rw [A]
    congr 1
    refine setIntegral_congr_fun hΩo.measurableSet fun x _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end Sign

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
