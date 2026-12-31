/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Phi
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Moduli
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.C21Mul

/-!
# Slice Harnack inequality for the Floquet bundle `φ` (Lam–Lou, Theorem 4.2.2(1), internal)

`phi_harnack`: for `(φ, H)` as in (4.18) with coefficients in `X_coeff`, there is `C` with
`φ(x, t) ≤ C φ(y, t)` for all `t ∈ ℝ`, `x, y ∈ Ω` (route via `e^{−kρ} φ`, see `Phi.lean`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `e_i`, the `i`-th standard basis vector. -/
local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

/-- The derivative field of a `C^{1+β,(1+β)/2}` function is bounded in `Ω × ℝ`. -/
theorem isBddOn_deriv_field {β : ℝ} {Ω : Set E} {f : E × ℝ → ℝ}
    (h : IsParabolicHolderOnePlus β Ω univ f) {Df : E × ℝ → E →L[ℝ] ℝ}
    (hDf : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), HasFDerivAt (fun y => f (y, X.2)) (Df X) X.1) (v : E) :
    IsBddOn (Ω ×ˢ univ) (fun X => Df X v) := by
  obtain ⟨-, L, -, -, -, -, -, hL, -⟩ := IsParabolicHolderOnePlus.exists_bounds h
  refine ⟨L * ‖v‖, fun X hX => ?_⟩
  change ‖Df X v‖ ≤ L * ‖v‖
  rw [← (hDf X hX).fderiv]
  exact ((fderiv ℝ _ _).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hL X hX).2 (norm_nonneg v))

/-- **Slice Harnack inequality for `φ`** (Lam–Lou, Theorem 4.2.2(1), first half). -/
theorem phi_harnack {Ω : Set E} {β : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 : E × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0) {φ : E × ℝ → ℝ} {H : ℝ → ℝ}
    (hH : ∃ M : ℝ, ∀ t, |H t| ≤ M) (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω, φ (x, t) ≤ C * φ (y, t) := by
  obtain ⟨ha, hb, hc, ⟨P, hP, hPeq⟩, hp0, hsymm, Λ, hΛ, hell⟩ := hA
  obtain ⟨hφC, hHc, hdiv, ⟨Dφ, hDφc, hDφ, hbc⟩, hφpos, -⟩ := h418
  obtain ⟨MH, hMH⟩ := hH
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hγ0 : 0 < (1 + β) / 2 := by linarith [hβ.1]
  have hQQc : Ω ×ˢ (univ : Set ℝ) ⊆ closure Ω ×ˢ univ := prod_mono subset_closure subset_rfl
  have hFQc : frontier Ω ×ˢ (univ : Set ℝ) ⊆ closure Ω ×ˢ univ :=
    prod_mono frontier_subset_closure subset_rfl
  have hΛ0 : 0 < 1 / Λ := one_div_pos.2 (zero_lt_one.trans hΛ)
  -- derivative fields of the coefficients
  have hDa' : ∀ i j, ∃ Df : E × ℝ → E →L[ℝ] ℝ, ContinuousOn Df (closure Ω ×ˢ univ) ∧
      ∀ X ∈ Ω ×ˢ (univ : Set ℝ), HasFDerivAt (fun y => a (y, X.2) i j) (Df X) X.1 :=
    fun i j => by
      obtain ⟨-, Df, h1, h2, -⟩ := ha i j
      exact ⟨Df, h1, h2⟩
  choose Da hDac hDa using hDa'
  have hDb' : ∀ i, ∃ Df : E × ℝ → E →L[ℝ] ℝ, ContinuousOn Df (closure Ω ×ˢ univ) ∧
      ∀ X ∈ Ω ×ˢ (univ : Set ℝ), HasFDerivAt (fun y => b (y, X.2) i) (Df X) X.1 :=
    fun i => by
      obtain ⟨-, Df, h1, h2, -⟩ := hb i
      exact ⟨Df, h1, h2⟩
  choose Db hDbc hDb using hDb'
  have hca : ∀ i j, ContinuousOn (fun X => a X i j) (closure Ω ×ˢ univ) := fun i j => (ha i j).1
  have hcb : ∀ i, ContinuousOn (fun X => b X i) (closure Ω ×ˢ univ) := fun i => (hb i).1
  have hab : ∀ i j, IsBddOn (closure Ω ×ˢ univ) (fun X => a X i j) := fun i j =>
    IsParabolicHolderOnePlus.isBddOn (ha i j)
  have hbb : ∀ i, IsBddOn (closure Ω ×ˢ univ) (fun X => b X i) := fun i =>
    IsParabolicHolderOnePlus.isBddOn (hb i)
  have ham : ∀ i j, HasModOn ((1 + β) / 2) (closure Ω ×ˢ univ) (fun X => a X i j) :=
    fun i j => IsParabolicHolderOnePlus.hasModOn hΩ (ha i j)
  have hbm : ∀ i, HasModOn ((1 + β) / 2) (closure Ω ×ˢ univ) (fun X => b X i) :=
    fun i => IsParabolicHolderOnePlus.hasModOn hΩ (hb i)
  -- the weight
  obtain ⟨ρ, hρ, s₀, hs₀, hρs⟩ := exists_rho hΩ
  obtain ⟨Mb, hMb0, hMb⟩ := exists_bound_fintype hbb
  set k : ℝ := (N : ℝ) * Mb / (s₀ * (1 / Λ)) with hk
  have hk0 : 0 ≤ k := by positivity
  have hkk : (N : ℝ) * Mb ≤ k * (s₀ * (1 / Λ)) := by
    rw [hk, div_mul_cancel₀ _ (by positivity)]
  set w : E → ℝ := fun x => Real.exp (k * ρ x) with hw
  set ζ : E → ℝ := fun x => Real.exp (-(k * ρ x)) with hζ
  have hwC : ContDiff ℝ 2 w := (contDiff_const.mul hρ).exp
  have hζC : ContDiff ℝ 2 ζ := (contDiff_const.mul hρ).neg.exp
  have hwc : Continuous w := hwC.continuous
  have hwinv : Continuous fun x => (w x)⁻¹ :=
    hwc.inv₀ fun x => (Real.exp_pos _).ne'
  have hDw : Continuous (fderiv ℝ w) := hwC.continuous_fderiv (by norm_num)
  have hD2w : Continuous (fderiv ℝ (fderiv ℝ w)) :=
    (hwC.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  -- coefficient bookkeeping
  have hdeq : driftF Da b = fun X => ∑ j, (∑ i, Da i j X (𝐞 i) - b X j) • (𝐞 j) := rfl
  have hdc : ContinuousOn (driftF Da b) (closure Ω ×ˢ univ) := by
    rw [hdeq]
    exact continuousOn_finsetSum _ fun j _ => ((continuousOn_finsetSum _ fun i _ =>
      (hDac i j).clm_apply continuousOn_const).sub (hcb j)).smul continuousOn_const
  have hdb : IsBddOn (Ω ×ˢ univ) (driftF Da b) := by
    rw [hdeq]
    exact IsBddOn.sum _ fun j _ => ((IsBddOn.sum _ fun i _ =>
      isBddOn_deriv_field (ha i j) (hDa i j) (𝐞 i)).sub ((hbb j).mono hQQc)).smul
        (IsBddOn.const _)
  have hBeq : wDrift a (driftF Da b) w = fun X => driftF Da b X + (w X.1)⁻¹ •
      ∑ j, (∑ i, (a X i j + a X j i) * fderiv ℝ w X.1 (𝐞 i)) • (𝐞 j) := rfl
  have hzeq : zerothF Db c H = fun X => -∑ i, Db i X (𝐞 i) + c X + H X.2 := rfl
  have hCeq : wZeroth a (driftF Da b) (zerothF Db c H) w = fun X => zerothF Db c H X +
      (w X.1)⁻¹ * (∑ i, ∑ j, a X i j * fderiv ℝ (fderiv ℝ w) X.1 (𝐞 i) (𝐞 j) +
        fderiv ℝ w X.1 (driftF Da b X)) := rfl
  have hBc : ContinuousOn (wDrift a (driftF Da b) w) (closure Ω ×ˢ univ) := by
    rw [hBeq]
    refine hdc.add (((hwinv.comp continuous_fst).continuousOn).smul ?_)
    exact continuousOn_finsetSum _ fun j _ => (continuousOn_finsetSum _ fun i _ =>
      ((hca i j).add (hca j i)).mul ((hDw.comp continuous_fst).clm_apply
        continuous_const).continuousOn).smul continuousOn_const
  have hzc : ContinuousOn (zerothF Db c H) (closure Ω ×ˢ univ) := by
    rw [hzeq]
    exact ((continuousOn_finsetSum _ fun i _ => (hDbc i).clm_apply continuousOn_const).neg.add
      (continuousOn_of_holderNorm hβ.1 hc)).add (hHc.comp continuous_snd).continuousOn
  have hCc : ContinuousOn (wZeroth a (driftF Da b) (zerothF Db c H) w)
      (closure Ω ×ˢ univ) := by
    rw [hCeq]
    refine hzc.add (((hwinv.comp continuous_fst).continuousOn).mul ?_)
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hca i j).mul (((hD2w.comp continuous_fst).clm_apply continuous_const).clm_apply
        continuous_const).continuousOn).add
      ((hDw.comp continuous_fst).continuousOn.clm_apply hdc)
  have hwib : IsBddOn (closure Ω ×ˢ univ) (fun X => (w X.1)⁻¹) :=
    isBddOn_of_continuousOn hΩb (g := fun x => (w x)⁻¹) hwinv.continuousOn
  have hDwb : IsBddOn (closure Ω ×ˢ univ) (fun X => fderiv ℝ w X.1) :=
    isBddOn_of_continuousOn hΩb hDw.continuousOn
  have hDwib : ∀ i, IsBddOn (closure Ω ×ˢ univ) (fun X => fderiv ℝ w X.1 (𝐞 i)) := fun i =>
    isBddOn_of_continuousOn hΩb (g := fun x => fderiv ℝ w x (𝐞 i))
      (hDw.clm_apply continuous_const).continuousOn
  have hD2wb : ∀ i j, IsBddOn (closure Ω ×ˢ univ)
      (fun X => fderiv ℝ (fderiv ℝ w) X.1 (𝐞 i) (𝐞 j)) := fun i j =>
    isBddOn_of_continuousOn hΩb (g := fun x => fderiv ℝ (fderiv ℝ w) x (𝐞 i) (𝐞 j))
      ((hD2w.clm_apply continuous_const).clm_apply continuous_const).continuousOn
  have hBb : IsBddOn (Ω ×ˢ univ) (wDrift a (driftF Da b) w) := by
    rw [hBeq]
    exact hdb.add ((hwib.mono hQQc).smul (IsBddOn.sum _ fun j _ => (IsBddOn.sum _ fun i _ =>
      (((hab i j).add (hab j i)).mul (hDwib i)).mono hQQc).smul (IsBddOn.const _)))
  have hzb : IsBddOn (Ω ×ˢ univ) (zerothF Db c H) := by
    rw [hzeq]
    refine ((IsBddOn.sum _ fun i _ => isBddOn_deriv_field (hb i) (hDb i) (𝐞 i)).neg.add
      ((isBddOn_of_holderNorm hc).mono hQQc)).add ⟨MH, fun X _ => ?_⟩
    rw [Real.norm_eq_abs]
    exact hMH X.2
  have hCb : IsBddOn (Ω ×ˢ univ) (wZeroth a (driftF Da b) (zerothF Db c H) w) := by
    rw [hCeq]
    exact hzb.add ((hwib.mono hQQc).mul ((IsBddOn.sum _ fun i _ => IsBddOn.sum _ fun j _ =>
      ((hab i j).mul (hD2wb i j)).mono hQQc).add ((hDwb.mono hQQc).clm_apply hdb)))
  -- boundary data
  have hg := fun i => hasModOn_fderiv_apply hΩb hρ ((1 + β) / 2) (𝐞 i)
  have hn := hasModOn_fderiv_apply hΩb hρ ((1 + β) / 2) 0
  have hqeq : conormal ρ a = fun X => ∑ j, (∑ i, fderiv ℝ ρ X.1 (𝐞 i) * a X i j) • (𝐞 j) :=
    rfl
  have hinb : ∀ j, IsBddOn (closure Ω ×ˢ univ)
      (fun X => ∑ i, fderiv ℝ ρ X.1 (𝐞 i) * a X i j) := fun j =>
    IsBddOn.sum _ fun i _ => (hg i).2.1.mul (hab i j)
  have hinm : ∀ j, HasModOn ((1 + β) / 2) (closure Ω ×ˢ univ)
      (fun X => ∑ i, fderiv ℝ ρ X.1 (𝐞 i) * a X i j) := fun j =>
    HasModOn.sum _ fun i _ => (hg i).1.mul (ham i j) (hg i).2.1 (hab i j)
  have hqb : IsBddOn (closure Ω ×ˢ univ) (conormal ρ a) := by
    rw [hqeq]
    exact IsBddOn.sum _ fun j _ => (hinb j).smul (IsBddOn.const _)
  have hqm : HasModOn ((1 + β) / 2) (closure Ω ×ˢ univ) (conormal ρ a) := by
    rw [hqeq]
    exact HasModOn.sum _ fun j _ => (hinm j).smul_const _
  have hPb := IsParabolicHolderOnePlus.isBddOn hP
  have hPm := IsParabolicHolderOnePlus.hasModOn hΩ hP
  have hq0eq : q0F ρ a b P k = fun X => ‖fderiv ℝ ρ X.1‖ * P X -
      ∑ i, fderiv ℝ ρ X.1 (𝐞 i) * b X i +
        k * ∑ j, (∑ i, fderiv ℝ ρ X.1 (𝐞 i) * a X i j) * fderiv ℝ ρ X.1 (𝐞 j) := by
    funext X
    rw [q0F, fderiv_conormal]
  have hq0b : IsBddOn (closure Ω ×ˢ univ) (q0F ρ a b P k) := by
    rw [hq0eq]
    exact ((hn.2.2.2.mul hPb).sub (IsBddOn.sum _ fun i _ => (hg i).2.1.mul (hbb i))).add
      ((IsBddOn.const k).mul (IsBddOn.sum _ fun j _ => (hinb j).mul (hg j).2.1))
  have hq0m : HasModOn ((1 + β) / 2) (closure Ω ×ˢ univ) (q0F ρ a b P k) := by
    rw [hq0eq]
    exact ((hn.2.2.1.mul hPm hn.2.2.2 hPb).sub (HasModOn.sum _ fun i _ =>
      (hg i).1.mul (hbm i) (hg i).2.1 (hbb i))).add ((HasModOn.sum _ fun j _ =>
        (hinm j).mul (hg j).1 (hinb j) (hg j).2.1).const_mul k)
  have hellc : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), ∀ ξ : E,
      1 / Λ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j := fun X hX ξ =>
    ellip_closure hca (fun Y hY ξ => (hell Y hY ξ).1) hX ξ
  -- the function `v = e^{−kρ} φ`
  have hu : IsC21On (Ω ×ˢ univ) (fun Y => ζ Y.1 * φ Y) := Ch01Lim.IsC21On.space_mul hφC.1 hζC
  have hζc : Continuous fun X : E × ℝ => ζ X.1 := hζC.continuous.comp continuous_fst
  have hDζ : Continuous fun X : E × ℝ => fderiv ℝ ζ X.1 :=
    (hζC.continuous_fderiv (by norm_num)).comp continuous_fst
  obtain ⟨C0, hC0, hHar⟩ := slice_harnack' hΩ (A := a) (B := wDrift a (driftF Da b) w)
    (C := wZeroth a (driftF Da b) (zerothF Db c H) w) (p := conormal ρ a)
    (p0 := q0F ρ a b P k) (u := fun Y => ζ Y.1 * φ Y)
    (Du := fun X => ζ X.1 • Dφ X + φ X • fderiv ℝ ζ X.1) hΛ0 (mul_pos hs₀ hΛ0) hγ0
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hca i j) hBc hCc
    (fun X hX ξ => (hell X hX ξ).1) (fun X hX i j => hsymm X (hQQc hX) i j)
    (fun i j => (hab i j).mono hQQc) hBb hCb
    (fun X hX => by
      obtain ⟨s, hs, hv⟩ := hρs X.1 hX.1
      exact le_inner_conormal hΩ hX.1 hs hs₀.le hΛ0.le hv (hellc X (hFQc hX)))
    (fun X hX => by
      obtain ⟨s, hs, hv⟩ := hρs X.1 hX.1
      exact q0_nonneg hΩ hX.1 hs hs₀ hΛ0 hv (hPeq X hX) (hp0 X hX)
        (fun i => by simpa [Real.norm_eq_abs] using hMb i X (hFQc hX))
        (hellc X (hFQc hX)) hkk hk0)
    (hqb.mono hFQc) (hq0b.mono hFQc) (hqm.mono hFQc) (hq0m.mono hFQc) hu
    (hζc.continuousOn.mul hφC.2.1)
    ((hζc.continuousOn.smul hDφc).add (hφC.2.1.smul hDζ.continuousOn))
    (fun X hX => ((hζC.differentiable (by norm_num)) X.1).hasFDerivAt.mul (hDφ X hX))
    (fun X hX => phi_eq hΩo hρ k hφC.1 hX (fun i j => hDa i j X hX) (fun i => hDb i X hX)
      (hdiv X hX))
    (fun X hX => by
      obtain ⟨s, hs, hv⟩ := hρs X.1 hX.1
      exact phi_bc hΩ hρ k hX.1 (hs₀.le.trans hs) hv (hPeq X hX) (hbc X hX))
    (fun X hX => (mul_pos (Real.exp_pos _) (hφpos X (hQQc hX))).le)
  -- back to `φ`
  obtain ⟨Mw, hMw⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hwc.continuousOn
  obtain ⟨Mζ, hMζ⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
    hζC.continuous.continuousOn
  refine ⟨max Mw 1 * C0 * max Mζ 1, by positivity, fun t x hx y hy => ?_⟩
  have hwζ : ∀ z, w z * ζ z = 1 := fun z => by
    simp only [hw, hζ, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hxw : w x ≤ max Mw 1 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMw x (subset_closure hx)).trans
      (le_max_left _ _))
  have hyζ : ζ y ≤ max Mζ 1 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMζ y (subset_closure hy)).trans
      (le_max_left _ _))
  have hvx : 0 ≤ ζ x * φ (x, t) :=
    (mul_pos (Real.exp_pos _) (hφpos _ ⟨subset_closure hx, mem_univ t⟩)).le
  have hφy : 0 < φ (y, t) := hφpos _ ⟨subset_closure hy, mem_univ t⟩
  have h1 := hHar t x hx y hy
  calc φ (x, t) = w x * (ζ x * φ (x, t)) := by rw [← mul_assoc, hwζ, one_mul]
    _ ≤ max Mw 1 * (C0 * (ζ y * φ (y, t))) :=
        mul_le_mul hxw h1 hvx (by positivity)
    _ ≤ max Mw 1 * (C0 * (max Mζ 1 * φ (y, t))) := by
        gcongr
    _ = max Mw 1 * C0 * max Mζ 1 * φ (y, t) := by ring

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
