/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.PhiMain
public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.SliceFrom
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Moduli
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.C21Mul
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21

/-!
# Uniform Harnack inequality for solutions of (4.23) on half-cylinders (internal)

`sol_harnack`: for coefficients in `X_coeff` and `H` bounded and continuous there is **one**
constant `C` such that every nonnegative `C^{2,1}` solution `v` of `v_t + L v = c v + H(t) v` in
`Ω × (s₀, ∞)` (divergence form (4.15), conormal condition (4.16), `D v` continuous up to `∂Ω`)
satisfies `v(x, t) ≤ C v(y, t)` for `t > s₀ + 2`, `x, y ∈ Ω`, whatever `s₀` and `v`.

Same route as `Ch04Harnack.phi_harnack` (`e^{−kρ} v` solves a non-divergence problem
with a nonnegative boundary coefficient), with `slice_harnack_from'` in place of `slice_harnack'`;
`phi_eq'` is `Ch04Harnack.phi_eq` on `Ω × J` for any time set `J`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch04Harnack
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `e_i`, the `i`-th standard basis vector. -/
local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

/-- **The equation of `e^{−kρ} φ`** on `Ω × J` (`Ch04Harnack.phi_eq` for any time set `J`). -/
theorem phi_eq' {Ω : Set E} (hΩo : IsOpen Ω) {J : Set ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c φ : E × ℝ → ℝ} {H : ℝ → ℝ}
    {Da : Fin N → Fin N → E × ℝ → E →L[ℝ] ℝ} {Db : Fin N → E × ℝ → E →L[ℝ] ℝ}
    {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) (k : ℝ) (hφ : IsC21On (Ω ×ˢ J) φ)
    {X : E × ℝ} (hX : X ∈ Ω ×ˢ J)
    (hDa : ∀ i j, HasFDerivAt (fun y => a (y, X.2) i j) (Da i j X) X.1)
    (hDb : ∀ i, HasFDerivAt (fun y => b (y, X.2) i) (Db i X) X.1)
    (hdiv : divParabolicOp a b φ X = c X * φ X + H X.2 * φ X) :
    parabolicOp a (wDrift a (driftF Da b) (fun x => Real.exp (k * ρ x)))
      (wZeroth a (driftF Da b) (zerothF Db c H) (fun x => Real.exp (k * ρ x)))
      (fun Y => Real.exp (-(k * ρ Y.1)) * φ Y) X = 0 := by
  set w : E → ℝ := fun x => Real.exp (k * ρ x) with hw
  set v : E × ℝ → ℝ := fun Y => Real.exp (-(k * ρ Y.1)) * φ Y with hv
  have hwC : ContDiff ℝ 2 w := (contDiff_const.mul hρ).exp
  have hζC : ContDiff ℝ 2 fun x => Real.exp (-(k * ρ x)) := (contDiff_const.mul hρ).neg.exp
  have hvC : IsC21On (Ω ×ˢ J) v := Ch01Lim.IsC21On.space_mul hφ hζC
  have hφeq : φ = fun Y => w Y.1 * v Y := by
    funext Y
    simp only [hw, hv, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h1 := divParabolicOp_eq (a := a) (b := b) (φ := φ) (X := X)
    (fun i j => (hDa i j).differentiableAt) (fun i => (hDb i).differentiableAt)
    (Ch01Gen.IsC21On.differentiableAt_slice hφ hX)
    (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hφ hX)
  have hd1 : divDrift a b X = driftF Da b X := by
    simp only [divDrift, driftF, fun i j => (hDa i j).fderiv]
  have hd2 : divZeroth b X = -∑ i, Db i X (𝐞 i) := by
    simp only [divZeroth, fun i => (hDb i).fderiv]
  have h2 : parabolicOp a (divDrift a b) (divZeroth b) φ X =
      parabolicOp a (driftF Da b) (zerothF Db c H) φ X + (c X + H X.2) * φ X := by
    rw [parabolicOp_apply_eq, parabolicOp_apply_eq, hd1, hd2, zerothF]
    ring
  have h3 : parabolicOp a (driftF Da b) (zerothF Db c H) φ X = 0 := by linarith
  have hw0 : w X.1 ≠ 0 := (Real.exp_pos _).ne'
  have hvd : ∀ᶠ y in 𝓝 X.1, DifferentiableAt ℝ (fun z => v (z, X.2)) y := by
    filter_upwards [hΩo.mem_nhds hX.1] with y hy
    exact Ch01Gen.IsC21On.differentiableAt_slice hvC (X := (y, X.2)) ⟨hy, hX.2⟩
  have h4 := parabolicOp_mul (a := a) (b := driftF Da b) (c := zerothF Db c H) (w := w)
    (v := v) (X := X) hw0
    (Eventually.of_forall fun y => (hwC.differentiable (by norm_num)) y) hvd
    ((hwC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) X.1)
    (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hvC hX)
  rw [← hφeq, h3] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left hw0

/-- **Uniform Harnack inequality on half-cylinders** for nonnegative solutions of (4.23). -/
theorem sol_harnack {Ω : Set E} {β : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 : E × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0) {H : ℝ → ℝ} (hHc : Continuous H)
    (hH : ∃ M : ℝ, ∀ t, |H t| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ s₀ : ℝ, ∀ v : E × ℝ → ℝ, ∀ Dv : E × ℝ → E →L[ℝ] ℝ,
      IsC21On (Ω ×ˢ Ioi s₀) v → ContinuousOn v (closure Ω ×ˢ Ioi s₀) →
      ContinuousOn Dv (closure Ω ×ˢ Ioi s₀) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, divParabolicOp a b v X = c X * v X + H X.2 * v X) →
      (∀ X ∈ frontier Ω ×ˢ Ioi s₀,
        ∑ i, (-inwardUnitNormal Ω X.1) i *
            (∑ j, a X i j * Dv X (EuclideanSpace.single j 1) - b X i * v X) +
          p0 X * v X = 0) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, 0 ≤ v X) →
      ∀ t : ℝ, s₀ + 2 < t → ∀ x ∈ Ω, ∀ y ∈ Ω, v (x, t) ≤ C * v (y, t) := by
  obtain ⟨ha, hb, hc, ⟨P, hP, hPeq⟩, hp0, hsymm, Λ, hΛ, hell⟩ := hA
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
  -- the weighted problem
  have hζc : Continuous fun X : E × ℝ => ζ X.1 := hζC.continuous.comp continuous_fst
  have hDζ : Continuous fun X : E × ℝ => fderiv ℝ ζ X.1 :=
    (hζC.continuous_fderiv (by norm_num)).comp continuous_fst
  obtain ⟨C0, hC0, hHar⟩ := slice_harnack_from' hΩ (A := a) (B := wDrift a (driftF Da b) w)
    (C := wZeroth a (driftF Da b) (zerothF Db c H) w) (p := conormal ρ a)
    (p0 := q0F ρ a b P k) hΛ0 (mul_pos hs₀ hΛ0) hγ0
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
    (hqb.mono hFQc) (hq0b.mono hFQc) (hqm.mono hFQc) (hq0m.mono hFQc)
  -- back to `v`
  obtain ⟨Mw, hMw⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hwc.continuousOn
  obtain ⟨Mζ, hMζ⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn
    hζC.continuous.continuousOn
  refine ⟨max Mw 1 * C0 * max Mζ 1, by positivity,
    fun s₀ v Dv hv hvc hDvc hDv hdiv hbc hpos t ht x hx y hy => ?_⟩
  have hQs : Ω ×ˢ Ioi s₀ ⊆ Ω ×ˢ (univ : Set ℝ) := prod_mono subset_rfl (subset_univ _)
  have hFs : frontier Ω ×ˢ Ioi s₀ ⊆ frontier Ω ×ˢ (univ : Set ℝ) :=
    prod_mono subset_rfl (subset_univ _)
  have h1 := hHar s₀ (fun Y => ζ Y.1 * v Y) (fun X => ζ X.1 • Dv X + v X • fderiv ℝ ζ X.1)
    (Ch01Lim.IsC21On.space_mul hv hζC) (hζc.continuousOn.mul hvc)
    ((hζc.continuousOn.smul hDvc).add (hvc.smul hDζ.continuousOn))
    (fun X hX => ((hζC.differentiable (by norm_num)) X.1).hasFDerivAt.mul (hDv X hX))
    (fun X hX => phi_eq' hΩo hρ k hv hX (fun i j => hDa i j X (hQs hX))
      (fun i => hDb i X (hQs hX)) (hdiv X hX))
    (fun X hX => by
      obtain ⟨s, hs, hv'⟩ := hρs X.1 hX.1
      exact phi_bc hΩ hρ k hX.1 (hs₀.le.trans hs) hv' (hPeq X (hFs hX)) (hbc X hX))
    (fun X hX => mul_nonneg (Real.exp_pos _).le (hpos X hX)) t ht x hx y hy
  have hwζ : ∀ z, w z * ζ z = 1 := fun z => by
    simp only [hw, hζ, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hxw : w x ≤ max Mw 1 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMw x (subset_closure hx)).trans
      (le_max_left _ _))
  have hyζ : ζ y ≤ max Mζ 1 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMζ y (subset_closure hy)).trans
      (le_max_left _ _))
  have hts : t ∈ Ioi s₀ := show s₀ < t by linarith
  have hvx : 0 ≤ ζ x * v (x, t) := mul_nonneg (Real.exp_pos _).le (hpos _ ⟨hx, hts⟩)
  have hvy : 0 ≤ v (y, t) := hpos _ ⟨hy, hts⟩
  calc v (x, t) = w x * (ζ x * v (x, t)) := by rw [← mul_assoc, hwζ, one_mul]
    _ ≤ max Mw 1 * (C0 * (ζ y * v (y, t))) :=
        mul_le_mul hxw h1 hvx (by positivity)
    _ ≤ max Mw 1 * (C0 * (max Mζ 1 * v (y, t))) := by
        gcongr
    _ = max Mw 1 * C0 * max Mζ 1 * v (y, t) := by ring

end ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

end
