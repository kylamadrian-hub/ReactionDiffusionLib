/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Coeff
public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Expand
public import ReactionDiffusionLib.LamLou.Ch04.IsDivAdjointBundle
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Moduli
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.PhiMain
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21

/-!
# Slice Harnack inequality for the adjoint bundle `ψ` (Lam–Lou, Theorem 4.2.2(1), internal)

The time reversal `ψ̂(x, τ) = ψ(x, −τ)` solves
`ψ̂_τ − a^{ij} D_{ij} ψ̂ − b̂^i D_i ψ̂ − (c + H) ψ̂ = 0` (`b̂^i = Σ_j ∂_j a^{ij} + b^i` from the
derivative fields, `psi_eq`; symmetry of `a`) and `D ψ̂(q) + |Dρ| p⁰ ψ̂ = 0` on `∂Ω × ℝ`
(`psi_bc`; `p⁰ ≥ 0`, no weight needed). Then `slice_harnack'` applies (`psi_harnack`).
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

/-- The drift `b̂^i = Σ_j ∂_j a^{ij} + b^i` of (4.19), from the derivative fields `Da`. -/
@[expose] noncomputable def adjF (Da : Fin N → Fin N → E × ℝ → E →L[ℝ] ℝ) (b : E × ℝ → E)
    (X : E × ℝ) : E :=
  ∑ i, (∑ j, Da i j X (𝐞 j) + b X i) • (𝐞 i)

/-- The time reversal of a `C^{2,1}` function on `Ω × ℝ`. -/
theorem isC21On_timeReverse {Ω : Set E} {θ : E × ℝ → ℝ} (hθ : IsC21On (Ω ×ˢ univ) θ) :
    IsC21On (Ω ×ˢ univ) (fun X => θ (X.1, -X.2)) := by
  obtain ⟨hV, h1, h2, h3⟩ := hθ
  have hs : Continuous fun X : E × ℝ => ((X.1, -X.2) : E × ℝ) := by fun_prop
  have hs' : ContDiff ℝ 1 fun X : E × ℝ => ((X.1, -X.2) : E × ℝ) := by fun_prop
  have hmap : MapsTo (fun X : E × ℝ => ((X.1, -X.2) : E × ℝ)) (Ω ×ˢ univ) (Ω ×ˢ univ) :=
    fun X hX => ⟨hX.1, mem_univ _⟩
  exact ⟨hV, h1.comp hs'.contDiffOn hmap, fun X hX => h2 _ (hmap hX),
    h3.comp hs.continuousOn hmap⟩

/-- **The equation of the time-reversed adjoint bundle.** -/
theorem psi_eq {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {c ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {Da : Fin N → Fin N → E × ℝ → E →L[ℝ] ℝ}
    (hψ : IsC21On (Ω ×ˢ univ) ψ) {X : E × ℝ} (hX : X ∈ Ω ×ˢ (univ : Set ℝ))
    (hsymm : ∀ i j, a (X.1, -X.2) i j = a (X.1, -X.2) j i)
    (hDa : ∀ i j, HasFDerivAt (fun y => a (y, -X.2) i j) (Da i j (X.1, -X.2)) X.1)
    (hadj : adjointDivParabolicOp a b ψ (X.1, -X.2) =
      c (X.1, -X.2) * ψ (X.1, -X.2) + H (-X.2) * ψ (X.1, -X.2)) :
    parabolicOp (fun Y => a (Y.1, -Y.2)) (fun Y => adjF Da b (Y.1, -Y.2))
      (fun Y => c (Y.1, -Y.2) + H (-Y.2)) (fun Y => ψ (Y.1, -Y.2)) X = 0 := by
  have hX' : ((X.1, -X.2) : E × ℝ) ∈ Ω ×ˢ (univ : Set ℝ) := ⟨hX.1, mem_univ _⟩
  have h1 := adjointDivParabolicOp_eq (a := a) (b := b) (ψ := ψ) (X := (X.1, -X.2))
    (fun i j => (hDa i j).differentiableAt)
    (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hψ hX')
  have hd : adjDrift a b (X.1, -X.2) = adjF Da b (X.1, -X.2) := by
    simp only [adjDrift, adjF, fun i j => (hDa i j).fderiv]
  rw [h1, nonDivergenceOp_apply, hd, clm_apply_eq_sum] at hadj
  simp only [Matrix.transpose_apply, zero_mul, add_zero] at hadj
  have hs : ∑ i, ∑ j, a (X.1, -X.2) j i *
      fderiv ℝ (fderiv ℝ (fun y => ψ (y, -X.2))) X.1 (𝐞 i) (𝐞 j) =
      ∑ i, ∑ j, a (X.1, -X.2) i j *
        fderiv ℝ (fderiv ℝ (fun y => ψ (y, -X.2))) X.1 (𝐞 i) (𝐞 j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]
  have hdt : deriv (fun s => ψ (X.1, -s)) X.2 = -deriv (fun s => ψ (X.1, s)) (-X.2) :=
    deriv_comp_neg (f := fun s => ψ (X.1, s)) (x := X.2)
  rw [hs] at hadj
  rw [parabolicOp_apply_eq]
  simp only [hdt]
  have he : adjF Da b (X.1, -X.2) = ∑ i, (adjF Da b (X.1, -X.2)) i • (𝐞 i) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (adjF Da b (X.1, -X.2))]
    simp
  linarith

/-- **The boundary condition of `ψ`** in terms of the rescaled conormal. -/
theorem psi_bc {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {p0 P ψ : E × ℝ → ℝ}
    {Dψ : E × ℝ → E →L[ℝ] ℝ} {ρ : E → ℝ} {X : E × ℝ} (hX : X.1 ∈ frontier Ω) {s : ℝ}
    (hs : 0 ≤ s) (hv : ∀ v, fderiv ℝ ρ X.1 v = s * ⟪v, -inwardUnitNormal Ω X.1⟫)
    (hP : P X = p0 X) (hsymm : ∀ i j, a X i j = a X j i)
    (hbc : ∑ j, (-inwardUnitNormal Ω X.1) j *
        ∑ i, a X i j * Dψ X (EuclideanSpace.single i 1) + p0 X * ψ X = 0) :
    Dψ X (conormal ρ a X) + ‖fderiv ℝ ρ X.1‖ * P X * ψ X = 0 := by
  set n := -inwardUnitNormal Ω X.1 with hn
  rw [fderiv_conormal, norm_fderiv_eq hΩ hX hs hv, hP]
  simp only [fderiv_single_eq hv]
  have h : ∑ j, (∑ i, s * n i * a X i j) * Dψ X (𝐞 j) =
      s * ∑ j, n j * ∑ i, a X i j * Dψ X (𝐞 i) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsymm i j]; ring
  rw [h]
  have : s * (∑ j, n j * ∑ i, a X i j * Dψ X (𝐞 i) + p0 X * ψ X) = 0 := by
    rw [hbc, mul_zero]
  linarith

/-- **Slice Harnack inequality for `ψ`** (Lam–Lou, Theorem 4.2.2(1), second half). -/
theorem psi_harnack {Ω : Set E} {β : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 : E × ℝ → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (hβ : 0 < β ∧ β < 1) (hA : IsCoeffX β Ω a b c p0) {φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ}
    (hH : ∃ M : ℝ, ∀ t, |H t| ≤ M) (hHc : Continuous H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω, ψ (x, t) ≤ C * ψ (y, t) := by
  obtain ⟨ha, hb, hc, ⟨P, hP, hPeq⟩, hp0, hsymm, Λ, hΛ, hell⟩ := hA
  obtain ⟨hψC, hadj, ⟨Dψ, hDψc, hDψ, hbc⟩, -, hψpos⟩ := h419
  obtain ⟨MH, hMH⟩ := hH
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hγ0 : 0 < (1 + β) / 2 := by linarith [hβ.1]
  have hQQc : Ω ×ˢ (univ : Set ℝ) ⊆ closure Ω ×ˢ univ := prod_mono subset_closure subset_rfl
  have hFQc : frontier Ω ×ˢ (univ : Set ℝ) ⊆ closure Ω ×ˢ univ :=
    prod_mono frontier_subset_closure subset_rfl
  have hΛ0 : 0 < 1 / Λ := one_div_pos.2 (zero_lt_one.trans hΛ)
  have hDa' : ∀ i j, ∃ Df : E × ℝ → E →L[ℝ] ℝ, ContinuousOn Df (closure Ω ×ˢ univ) ∧
      ∀ X ∈ Ω ×ˢ (univ : Set ℝ), HasFDerivAt (fun y => a (y, X.2) i j) (Df X) X.1 :=
    fun i j => by
      obtain ⟨-, Df, h1, h2, -⟩ := ha i j
      exact ⟨Df, h1, h2⟩
  choose Da hDac hDa using hDa'
  have hca : ∀ i j, ContinuousOn (fun X => a X i j) (closure Ω ×ˢ univ) := fun i j => (ha i j).1
  have hcb : ∀ i, ContinuousOn (fun X => b X i) (closure Ω ×ˢ univ) := fun i => (hb i).1
  have hab : ∀ i j, IsBddOn (closure Ω ×ˢ univ) (fun X => a X i j) := fun i j =>
    IsParabolicHolderOnePlus.isBddOn (ha i j)
  have ham : ∀ i j, HasModOn ((1 + β) / 2) (closure Ω ×ˢ univ) (fun X => a X i j) :=
    fun i j => IsParabolicHolderOnePlus.hasModOn hΩ (ha i j)
  obtain ⟨ρ, hρ, s₀, hs₀, hρs⟩ := exists_rho hΩ
  have hrev : Continuous fun X : E × ℝ => ((X.1, -X.2) : E × ℝ) := by fun_prop
  have hmapc : MapsTo (fun X : E × ℝ => ((X.1, -X.2) : E × ℝ)) (closure Ω ×ˢ univ)
      (closure Ω ×ˢ univ) := fun X hX => ⟨hX.1, mem_univ _⟩
  have hmapo : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ((X.1, -X.2) : E × ℝ) ∈ Ω ×ˢ (univ : Set ℝ) :=
    fun X hX => ⟨hX.1, mem_univ _⟩
  have hmapf : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      ((X.1, -X.2) : E × ℝ) ∈ frontier Ω ×ˢ (univ : Set ℝ) := fun X hX => ⟨hX.1, mem_univ _⟩
  have hmapfc : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      ((X.1, -X.2) : E × ℝ) ∈ closure Ω ×ˢ (univ : Set ℝ) := fun X hX => hFQc (hmapf X hX)
  -- coefficients
  have hAeq : adjF Da b = fun X => ∑ i, (∑ j, Da i j X (𝐞 j) + b X i) • (𝐞 i) := rfl
  have hBc : ContinuousOn (adjF Da b) (closure Ω ×ˢ univ) := by
    rw [hAeq]
    exact continuousOn_finsetSum _ fun i _ => ((continuousOn_finsetSum _ fun j _ =>
      (hDac i j).clm_apply continuousOn_const).add (hcb i)).smul continuousOn_const
  have hBb : IsBddOn (Ω ×ˢ univ) (adjF Da b) := by
    rw [hAeq]
    exact IsBddOn.sum _ fun i _ => ((IsBddOn.sum _ fun j _ =>
      isBddOn_deriv_field (ha i j) (hDa i j) (𝐞 j)).add
        ((IsParabolicHolderOnePlus.isBddOn (hb i)).mono hQQc)).smul (IsBddOn.const _)
  have hCc : ContinuousOn (fun X => c X + H X.2) (closure Ω ×ˢ univ) :=
    (continuousOn_of_holderNorm hβ.1 hc).add (hHc.comp continuous_snd).continuousOn
  have hCb : IsBddOn (Ω ×ˢ univ) (fun X => c X + H X.2) :=
    ((isBddOn_of_holderNorm hc).mono hQQc).add ⟨MH, fun X _ => by
      rw [Real.norm_eq_abs]; exact hMH X.2⟩
  -- boundary data
  have hg := fun i => hasModOn_fderiv_apply hΩb hρ ((1 + β) / 2) (𝐞 i)
  have hn := hasModOn_fderiv_apply hΩb hρ ((1 + β) / 2) 0
  have hqeq : conormal ρ a = fun X => ∑ j, (∑ i, fderiv ℝ ρ X.1 (𝐞 i) * a X i j) • (𝐞 j) :=
    rfl
  have hqb : IsBddOn (closure Ω ×ˢ univ) (conormal ρ a) := by
    rw [hqeq]
    exact IsBddOn.sum _ fun j _ => (IsBddOn.sum _ fun i _ => (hg i).2.1.mul (hab i j)).smul
      (IsBddOn.const _)
  have hqm : HasModOn ((1 + β) / 2) (closure Ω ×ˢ univ) (conormal ρ a) := by
    rw [hqeq]
    exact HasModOn.sum _ fun j _ => (HasModOn.sum _ fun i _ =>
      (hg i).1.mul (ham i j) (hg i).2.1 (hab i j)).smul_const _
  have hPb := IsParabolicHolderOnePlus.isBddOn hP
  have hPm := IsParabolicHolderOnePlus.hasModOn hΩ hP
  have hellc : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), ∀ ξ : E,
      1 / Λ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j := fun X hX ξ =>
    ellip_closure hca (fun Y hY ξ => (hell Y hY ξ).1) hX ξ
  obtain ⟨C0, hC0, hHar⟩ := slice_harnack' hΩ (A := fun Y => a (Y.1, -Y.2))
    (B := fun Y => adjF Da b (Y.1, -Y.2)) (C := fun Y => c (Y.1, -Y.2) + H (-Y.2))
    (p := fun Y => conormal ρ a (Y.1, -Y.2))
    (p0 := fun Y => ‖fderiv ℝ ρ Y.1‖ * P (Y.1, -Y.2)) (u := fun Y => ψ (Y.1, -Y.2))
    (Du := fun Y => Dψ (Y.1, -Y.2)) hΛ0 (mul_pos hs₀ hΛ0) hγ0
    ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hca i j).comp hrev.continuousOn
      hmapc) (hBc.comp hrev.continuousOn hmapc) (hCc.comp hrev.continuousOn hmapc)
    (fun X hX ξ => (hell _ (hmapo X hX) ξ).1) (fun X hX i j => hsymm _ (hQQc (hmapo X hX)) i j)
    (fun i j => ((hab i j).mono hQQc).timeReverse hmapo) (hBb.timeReverse hmapo)
    (hCb.timeReverse hmapo)
    (fun X hX => by
      obtain ⟨s, hs, hv⟩ := hρs X.1 hX.1
      exact le_inner_conormal hΩ (X := (X.1, -X.2)) hX.1 hs hs₀.le hΛ0.le hv
        (hellc _ (hmapfc X hX)))
    (fun X hX => by
      obtain ⟨s, hs, hv⟩ := hρs X.1 hX.1
      have := hp0 _ (hmapf X hX)
      rw [← hPeq _ (hmapf X hX)] at this
      exact mul_nonneg (norm_nonneg _) this)
    (hqb.timeReverse hmapfc) ((hn.2.2.2.mul hPb).timeReverse hmapfc)
    (hqm.timeReverse hmapfc) ((hn.2.2.1.mul hPm hn.2.2.2 hPb).timeReverse hmapfc)
    (isC21On_timeReverse hψC.1) (hψC.2.1.comp hrev.continuousOn hmapc)
    (hDψc.comp hrev.continuousOn hmapc) (fun X hX => hDψ _ (hmapo X hX))
    (fun X hX => psi_eq hψC.1 hX (fun i j => hsymm _ (hQQc (hmapo X hX)) i j)
      (fun i j => hDa i j _ (hmapo X hX)) (hadj _ (hmapo X hX)))
    (fun X hX => by
      obtain ⟨s, hs, hv⟩ := hρs X.1 hX.1
      exact psi_bc hΩ (X := (X.1, -X.2)) hX.1 (hs₀.le.trans hs) hv (hPeq _ (hmapf X hX))
        (hsymm _ (hmapfc X hX)) (hbc _ (hmapf X hX)))
    (fun X hX => (hψpos _ (hQQc (hmapo X hX))).le)
  refine ⟨C0, hC0, fun t x hx y hy => ?_⟩
  have h := hHar (-t) x hx y hy
  simpa only [neg_neg] using h

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
