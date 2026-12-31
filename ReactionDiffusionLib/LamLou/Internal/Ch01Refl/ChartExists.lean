/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Chart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Existence of Neumann charts (internal)

`exists_isNeumannChart`: every boundary point of a smooth bounded connected domain has a Neumann
chart (`IsNeumannChart`), constructed as described in
`ReactionDiffusionLib.LamLou.Internal.Ch01Refl.Chart`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.exists_isNeumannChart`

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, §6.2, §14.6.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open Set Metric Filter TauCeti.PDE
open scoped NNReal Topology ContDiff RealInnerProductSpace Gradient

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem fderiv_apply_eq_inner_gradient {ψ : 𝔼 → ℝ} (x v : 𝔼) :
    fderiv ℝ ψ x v = ⟪gradient ψ x, v⟫ := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- **Neumann charts exist.** -/
theorem exists_isNeumannChart (hn : 0 < n) {Ω : Set 𝔼} (hΩ : IsSmoothConnectedDomain Ω)
    {x₀ : 𝔼} (hx₀ : x₀ ∈ frontier Ω) : ∃ ρ F, IsNeumannChart hn Ω x₀ ρ F := by
  have hΩo : IsOpen Ω := hΩ.isSmoothBoundedDomain.isOpen
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦm, hΨm, hl, hr, hΦc, hΨc, hmem⟩ :=
    ((EllipticPDE.isC2Domain_iff hn Ω).1 (isC2Domain_of_isSmoothConnectedDomain hn hΩ)).2.2.2
      x₀ hx₀
  obtain ⟨U₁, ψ, hU₁, hx₀U₁, hψ, hmem₁, hfr₁, hg₁⟩ :=
    exists_localDefining3 hΩ.isSmoothBoundedDomain hx₀
  set i0 : Fin n := ⟨0, hn⟩ with hi0
  set e₀ : 𝔼 := e0 hn with he₀
  set P : 𝔼 →L[ℝ] 𝔼 := proj0 hn with hP
  set c : 𝔼 := Φ x₀ with hc
  have hcV : c ∈ V := hΦm hx₀U
  have hΨc0 : Ψ c = x₀ := hl hx₀U
  have hc0 : c i0 = 0 := by
    rcases lt_trichotomy (c i0) 0 with h | h | h
    · exfalso
      have hcl := (hΩo.frontier_eq ▸ hx₀).1
      have hO : IsOpen (U ∩ Φ ⁻¹' {y : 𝔼 | y i0 < 0}) := hΦc.continuousOn.isOpen_inter_preimage
        hU (isOpen_lt (EuclideanSpace.proj i0).continuous continuous_const)
      obtain ⟨y, ⟨hyU, hy⟩, hyΩ⟩ := mem_closure_iff.1 hcl _ hO ⟨hx₀U, h⟩
      have := (hmem y hyU).1 hyΩ
      simp only [mem_preimage, mem_ofPred_eq] at hy
      linarith
    · exact h
    · exact absurd ((hmem x₀ hx₀U).2 h) (hΩo.frontier_eq ▸ hx₀).2
  have hc0' : c ⟨0, hn⟩ = 0 := hc0
  have hΨcont : ContinuousOn Ψ V := hΨc.continuousOn
  have hfrontier : ∀ y ∈ V, y i0 = 0 → Ψ y ∈ frontier Ω := fun y hy hy0 =>
    mem_frontier_of_chart hn hΩo hV hΨm hr hΨcont hmem hy hy0
  -- the maps
  set Γ : 𝔼 → 𝔼 := fun z => Ψ (c + P z) with hΓ
  set Ng : 𝔼 → 𝔼 := gradient ψ with hNg
  set F : 𝔼 → 𝔼 := fun z => Γ z + z i0 • Ng (Γ z) with hF
  set D : Set 𝔼 := {z | c + P z ∈ V} with hD
  have hDo : IsOpen D := hV.preimage (by fun_prop)
  have h0D : (0 : 𝔼) ∈ D := by simpa [hD] using hcV
  have hΓc : ContDiffOn ℝ 2 Γ D := hΨc.comp (by fun_prop : ContDiff ℝ 2 fun z => c + P z).contDiffOn
    fun z hz => hz
  have hNgc : ContDiff ℝ 2 Ng := by
    have h1 : ContDiff ℝ 2 (fderiv ℝ ψ) := hψ.fderiv_right (m := 2) (by norm_num)
    exact (InnerProductSpace.toDual ℝ 𝔼).symm.toContinuousLinearEquiv.contDiff.comp h1
  have hFc : ContDiffOn ℝ 2 F D :=
    hΓc.add (((EuclideanSpace.proj i0 : 𝔼 →L[ℝ] ℝ).contDiff.contDiffOn).smul
      (hNgc.comp_contDiffOn hΓc))
  have hFd : ∀ z ∈ D, DifferentiableAt ℝ F z := fun z hz =>
    (hFc.differentiableOn (by norm_num) z hz).differentiableAt (hDo.mem_nhds hz)
  have hΓd : ∀ z ∈ D, HasFDerivAt Γ ((fderiv ℝ Ψ (c + P z)).comp P) z := fun z hz => by
    have hΨd : DifferentiableAt ℝ Ψ (c + P z) :=
      (hΨc.differentiableOn (by norm_num) _ hz).differentiableAt (hV.mem_nhds hz)
    have hA : HasFDerivAt (fun z => c + P z) P z := P.hasFDerivAt.const_add c
    exact hΨd.hasFDerivAt.comp z hA
  have hNgd : ∀ x, DifferentiableAt ℝ Ng x := fun x => hNgc.differentiable (by norm_num) x
  have hFder : ∀ z ∈ D, HasFDerivAt F ((fderiv ℝ Ψ (c + P z)).comp P +
      (z i0 • (fderiv ℝ Ng (Γ z)).comp ((fderiv ℝ Ψ (c + P z)).comp P) +
        (EuclideanSpace.proj i0 : 𝔼 →L[ℝ] ℝ).smulRight (Ng (Γ z)))) z := fun z hz => by
    have h1 := (EuclideanSpace.proj i0 : 𝔼 →L[ℝ] ℝ).hasFDerivAt (x := z)
    have h2 := (hNgd (Γ z)).hasFDerivAt.comp z (hΓd z hz)
    exact (hΓd z hz).add (h1.smul h2)
  have hFe0 : ∀ z ∈ D, z i0 = 0 → fderiv ℝ F z e₀ = Ng (F z) := fun z hz hz0 => by
    have hFz : F z = Γ z := by simp only [hF, hz0, zero_smul, add_zero]
    rw [(hFder z hz).fderiv, hFz]
    simp [he₀, hP, proj0_e0, hz0, hi0]
  have hF0 : F 0 = x₀ := by simp [hF, hΓ, hΨc0]
  -- the derivative at `0`
  set L : 𝔼 →L[ℝ] 𝔼 := (fderiv ℝ Ψ c).comp P +
    (EuclideanSpace.proj i0 : 𝔼 →L[ℝ] ℝ).smulRight (Ng x₀) with hL
  have hFL : HasFDerivAt F L 0 := by
    convert hFder 0 h0D using 1
    ext v : 1
    simp [hL, hΓ, hΨc0]
  -- `DΨ(c)` is injective
  have hΨinj : ∀ v, fderiv ℝ Ψ c v = 0 → v = 0 := by
    intro v hv
    have hΦd : DifferentiableAt ℝ Φ x₀ :=
      (hΦc.differentiableOn (by norm_num) _ hx₀U).differentiableAt (hU.mem_nhds hx₀U)
    have hΨd : DifferentiableAt ℝ Ψ c :=
      (hΨc.differentiableOn (by norm_num) _ hcV).differentiableAt (hV.mem_nhds hcV)
    have hcomp : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℝ Φ x₀).comp (fderiv ℝ Ψ c)) c := by
      have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ x₀) (Ψ c) := by rw [hΨc0]; exact hΦd.hasFDerivAt
      exact hΦd'.comp c hΨd.hasFDerivAt
    have hid : HasFDerivAt (Φ ∘ Ψ) (ContinuousLinearMap.id ℝ 𝔼) c :=
      (hasFDerivAt_id c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hV.mem_nhds hcV) fun y hy => hr hy)
    have := congrArg (fun T : 𝔼 →L[ℝ] 𝔼 => T v) (hcomp.unique hid)
    simpa [hv] using this.symm
  -- `Dψ(x₀) DΨ(c) P w = 0`
  have htan : ∀ w, fderiv ℝ ψ x₀ (fderiv ℝ Ψ c (P w)) = 0 := by
    intro w
    set γ : ℝ → ℝ := fun s => ψ (Ψ (c + s • P w)) with hγ
    have hΨd : DifferentiableAt ℝ Ψ c :=
      (hΨc.differentiableOn (by norm_num) _ hcV).differentiableAt (hV.mem_nhds hcV)
    have hline : HasDerivAt (fun s : ℝ => c + s • P w) (P w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (P w)).const_add c
    have hγd : HasDerivAt γ (fderiv ℝ ψ x₀ (fderiv ℝ Ψ c (P w))) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => Ψ (c + s • P w)) (fderiv ℝ Ψ c (P w)) 0 := by
        have := hΨd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
        simpa [Function.comp_def] using this
      have h2 := (hψ.differentiable (by norm_num) (Ψ (c + (0 : ℝ) • P w))).hasFDerivAt
      have := h2.comp_hasDerivAt (0 : ℝ) h1
      simpa [hγ, hΨc0, Function.comp_def] using this
    have hev : γ =ᶠ[𝓝 0] fun _ => 0 := by
      have hc1 : Continuous fun s : ℝ => c + s • P w := by fun_prop
      have hV' : ∀ᶠ s in 𝓝 (0 : ℝ), c + s • P w ∈ V :=
        hc1.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hcV)
      have hU' : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ (c + s • P w) ∈ U₁ := by
        have hcont : ContinuousAt (fun s : ℝ => Ψ (c + s • P w)) 0 :=
          (hΨcont.continuousAt (by simpa using hV.mem_nhds hcV)).comp hc1.continuousAt
        exact hcont.preimage_mem_nhds (by simpa [hΨc0] using hU₁.mem_nhds hx₀U₁)
      filter_upwards [hV', hU'] with s hs1 hs2
      have h0 : (c + s • P w) i0 = 0 := by
        simp [hc0', hP, proj0_apply, hi0]
      exact (hfr₁ _ hs2).1 (hfrontier _ hs1 h0)
    have := hγd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    exact this
  have hgrad0 : 0 < ‖Ng x₀‖ := norm_pos_iff.2 (hg₁ x₀ hx₀U₁)
  have hLinj : Function.Injective L := by
    intro w w' hww
    have hw : L (w - w') = 0 := by rw [map_sub, hww, sub_self]
    set v := w - w'
    have h1 : fderiv ℝ ψ x₀ (L v) = v i0 * ‖Ng x₀‖ ^ 2 := by
      simp only [hL, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, htan, zero_add,
        EuclideanSpace.coe_proj, smul_eq_mul, fderiv_apply_eq_inner_gradient, hNg,
        real_inner_self_eq_norm_sq]
    rw [hw, map_zero] at h1
    have hv0 : v i0 = 0 := by
      have := h1.symm
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    have hPv : P v = v := by
      ext k; rw [hP, proj0_apply]; split_ifs with h
      · rw [h, ← hi0, hv0]
      · rfl
    have : fderiv ℝ Ψ c v = 0 := by
      have := hw
      simp only [hL, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, hv0, zero_smul,
        add_zero, hPv] at this
      exact this
    exact sub_eq_zero.1 (hΨinj v this)
  set Le : 𝔼 ≃L[ℝ] 𝔼 := (LinearEquiv.ofInjectiveEndo (L : 𝔼 →ₗ[ℝ] 𝔼) hLinj).toContinuousLinearEquiv
    with hLe
  have hLeL : (Le : 𝔼 →L[ℝ] 𝔼) = L := by ext v; rfl
  have hFat : ContDiffAt ℝ 2 F 0 := hFc.contDiffAt (hDo.mem_nhds h0D)
  set e := hFat.toOpenPartialHomeomorph F (f' := Le) (hLeL ▸ hFL) (by norm_num) with he
  have he0 : (0 : 𝔼) ∈ e.source := hFat.mem_toOpenPartialHomeomorph_source _ _
  have heF : (e : 𝔼 → 𝔼) = F := rfl
  -- the open neighbourhood
  have hdetc : ContinuousOn (fun z => (fderiv ℝ F z).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hFc.continuousOn_fderiv_of_isOpen hDo (by norm_num))
  have hdet0 : (fderiv ℝ F 0).det ≠ 0 := by
    rw [hFL.fderiv, ← hLeL]
    exact (LinearEquiv.isUnit_det' Le.toLinearEquiv).ne_zero
  set sg : 𝔼 → ℝ := fun z => fderiv ℝ ψ (F z) (fderiv ℝ F z e₀) with hsg
  have hsgc : ContinuousOn sg D := by
    have h1 : ContinuousOn (fun z => fderiv ℝ F z) D :=
      hFc.continuousOn_fderiv_of_isOpen hDo (by norm_num)
    have h2 : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
    exact ((h2.comp_continuousOn hFc.continuousOn).clm_apply (h1.clm_apply continuousOn_const))
  have hsg0 : 0 < sg 0 := by
    simp only [hsg, hFe0 0 h0D (by simp), hF0, fderiv_apply_eq_inner_gradient, hNg,
      real_inner_self_eq_norm_sq]
    positivity
  have hW : D ∩ (e.source ∩ ((fun z => (fderiv ℝ F z).det) ⁻¹' {0}ᶜ ∩
      (sg ⁻¹' Ioi 0 ∩ F ⁻¹' (U₁ ∩ U)))) ∈ 𝓝 (0 : 𝔼) := by
    refine inter_mem (hDo.mem_nhds h0D) (inter_mem (e.open_source.mem_nhds he0)
      (inter_mem ?_ (inter_mem ?_ ?_)))
    · exact (hdetc.continuousAt (hDo.mem_nhds h0D)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hdet0)
    · exact (hsgc.continuousAt (hDo.mem_nhds h0D)).preimage_mem_nhds (Ioi_mem_nhds hsg0)
    · exact (hFc.continuousOn.continuousAt (hDo.mem_nhds h0D)).preimage_mem_nhds
        ((hU₁.inter hU).mem_nhds (by rw [hF0]; exact ⟨hx₀U₁, hx₀U⟩))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW
  have hbD : ∀ z ∈ ball (0 : 𝔼) ρ, z ∈ D := fun z hz => (hball hz).1
  have hbS : ∀ z ∈ ball (0 : 𝔼) ρ, z ∈ e.source := fun z hz => (hball hz).2.1
  have hbdet : ∀ z ∈ ball (0 : 𝔼) ρ, (fderiv ℝ F z).det ≠ 0 := fun z hz => (hball hz).2.2.1
  have hbsg : ∀ z ∈ ball (0 : 𝔼) ρ, 0 < sg z := fun z hz => (hball hz).2.2.2.1
  have hbU : ∀ z ∈ ball (0 : 𝔼) ρ, F z ∈ U₁ := fun z hz => (hball hz).2.2.2.2.1
  have hfz : ∀ z ∈ ball (0 : 𝔼) ρ, z i0 = 0 → F z ∈ frontier Ω := fun z hz hz0 => by
    have : F z = Ψ (c + P z) := by simp [hF, hΓ, hz0]
    rw [this]
    refine hfrontier _ (hbD z hz) ?_
    simp [hc0', hP, proj0_apply, hi0]
  -- the sign of `ψ ∘ F` along `e₀`
  have hside : ∀ z ∈ ball (0 : 𝔼) ρ, z i0 ≠ 0 → (0 < z i0 ↔ 0 < ψ (F z)) := by
    intro z hz hz0
    set p : ℝ → 𝔼 := fun s => P z + s • e₀ with hp
    have hpb : ∀ s, |s| ≤ |z i0| → p s ∈ ball (0 : 𝔼) ρ := fun s hs => by
      rw [mem_ball, dist_zero_right]
      exact (norm_proj0_add_le hn z hs).trans_lt (by simpa using hz)
    have hpz : p (z i0) = z := by
      ext k; simp only [hp, PiLp.add_apply, PiLp.smul_apply, hP, proj0_apply, he₀,
        PiLp.single_apply, smul_eq_mul]
      split_ifs with h <;> simp [h, hi0]
    have hp0 : (p 0) i0 = 0 := by simp [hp, hP, proj0_apply, hi0]
    set g : ℝ → ℝ := fun s => ψ (F (p s)) with hg
    have hgd : ∀ s, |s| ≤ |z i0| → HasDerivAt g (sg (p s)) s := fun s hs => by
      have h1 : HasDerivAt p e₀ s := by
        have := ((hasDerivAt_id s).smul_const e₀).const_add (P z)
        simpa [hp] using this
      have h2 := (hFd _ (hbD _ (hpb s hs))).hasFDerivAt.comp_hasDerivAt s h1
      have h3 := (hψ.differentiable (by norm_num) (F (p s))).hasFDerivAt.comp_hasDerivAt s h2
      simpa [hg, hsg, hp, Function.comp_def] using h3
    have hg0 : g 0 = 0 := (hfr₁ _ (hbU _ (hpb 0 (by simp)))).1 (hfz _ (hpb 0 (by simp)) hp0)
    have hgz : g (z i0) = ψ (F z) := by simp [hg, hpz]
    have hcont : ∀ a b, (∀ s ∈ Icc a b, |s| ≤ |z i0|) → ContinuousOn g (Icc a b) :=
      fun a b hab s hs => (hgd s (hab s hs)).continuousAt.continuousWithinAt
    have hbet : ∀ s, (z i0 ≤ s ∧ s ≤ 0) ∨ (0 ≤ s ∧ s ≤ z i0) → |s| ≤ |z i0| := by
      rintro s (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    rcases lt_or_gt_of_ne hz0 with hneg | hpos
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g (fun s => sg (p s)) hneg
        (hcont _ _ fun s hs => hbet s (Or.inl ⟨hs.1, hs.2⟩))
        (fun s hs => hgd s (hbet s (Or.inl ⟨hs.1.le, hs.2.le⟩)))
      have hpos' : 0 < sg (p ξ) := hbsg _ (hpb ξ (hbet ξ (Or.inl ⟨hξ.1.le, hξ.2.le⟩)))
      rw [hg0, hgz, eq_div_iff (by linarith)] at hξeq
      constructor
      · intro h; linarith
      · intro h; nlinarith
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g (fun s => sg (p s)) hpos
        (hcont _ _ fun s hs => hbet s (Or.inr ⟨hs.1, hs.2⟩))
        (fun s hs => hgd s (hbet s (Or.inr ⟨hs.1.le, hs.2.le⟩)))
      have hpos' : 0 < sg (p ξ) := hbsg _ (hpb ξ (hbet ξ (Or.inr ⟨hξ.1.le, hξ.2.le⟩)))
      rw [hg0, hgz, eq_div_iff (by linarith)] at hξeq
      constructor
      · intro _; nlinarith
      · intro _; exact hpos
  refine ⟨ρ, F, ⟨hρ, hF0, hFc.mono fun z hz => hbD z hz, e.injOn.mono fun z hz => hbS z hz,
    hbdet, fun z hz hz0 => ?_, fun z hz hz0 => ?_, hfz, fun z hz hz0 => ?_,
    fun r hr => ?_⟩⟩
  · exact (hmem₁ _ (hbU z hz)).2 ((hside z hz hz0.ne').1 hz0)
  · intro hFΩ
    have := (hside z hz hz0.ne).2 ((hmem₁ _ (hbU z hz)).1 hFΩ)
    linarith
  · refine ⟨‖Ng (F z)‖, ?_⟩
    rw [hFe0 z (hbD z hz) hz0]
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hU₁ _ (hbU z hz)
    have hψ0 : ψ (F z) = 0 := (hfr₁ _ (hbU z hz)).1 (hfz z hz hz0)
    rw [inwardUnitNormal_eq_of_localDefining hr₀ (hψ.of_le (by norm_num)).contDiffOn hψ0
      (hg₁ _ (hbU z hz)) ?_ ?_, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2
        (hg₁ _ (hbU z hz))), one_smul]
    · ext x; exact ⟨fun h => ⟨h.2, (hmem₁ x (hr₀U h.2)).1 h.1⟩,
        fun h => ⟨(hmem₁ x (hr₀U h.1)).2 h.2, h.1⟩⟩
    · ext x; exact ⟨fun h => ⟨h.2, (hfr₁ x (hr₀U h.2)).1 h.1⟩,
        fun h => ⟨(hfr₁ x (hr₀U h.1)).2 h.2, h.1⟩⟩
  · rw [← heF]
    exact e.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball hr).trans fun z hz => hbS z hz)

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
