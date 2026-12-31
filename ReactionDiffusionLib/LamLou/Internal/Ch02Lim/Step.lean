/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Lim.Average
public import ReactionDiffusionLib.LamLou.Internal.Ch02Lim.Ground
public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.Adjoint
import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.Rem2215Le

/-!
# Remark 2.2.15, first part: the estimate for a fixed frequency (internal)

Lam–Lou, Remark 2.2.15 (p. 50), `lim_{τ→∞} λ(τ) = μ₁`. For a fixed `τ` let `ψ > 0` be the
adjoint eigenfunction of the rescaled problem (period `1`, diffusion `τ⁻¹`, potential `τ⁻¹ c`,
eigenvalue `τ⁻¹ λ(τ)`) and `M = ∫∫ ψ²`. With `S = ∫∫ |∇ψ|²`, `S₁ = ∫∫ ∇ψ₁ · ∇(ψ² / ψ₁)`:

* `S = ∫∫ c ψ² + λ M` (`energy_adj`), `S₁ = ∫∫ (ĉ + μ₁) ψ²` (`ground_identity`);
* `D = S − S₁ ≥ 0` and `S ≤ 2 D + 2 K M` (`ground_pointwise`);
* hence `(μ₁ − λ) M = ∫∫ (c − ĉ) ψ² − D`;
* for a smooth `g` with `|c − g| ≤ δ` on `Ω̄ × [0, 1]` and the corrector `G` of `g`,
  `∫∫ (c − ĉ) ψ² ≤ ∫∫ G_t ψ² + 2 δ M` and `|∫∫ G_t ψ²| ≤ τ⁻¹ (A₁ S + A₂ M)`
  (`abs_integral_tder_sq_le`).

For `τ` large (`2 τ⁻¹ A₁ ≤ 1`, `τ⁻¹ (2 A₁ K + A₂) ≤ δ`) this gives `μ₁ − λ(τ) ≤ 3 δ`
(`sub_le_of_large`); the abstract inequality is `alg_ineq`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Lim

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **The final inequality**, in abstract form. -/
theorem alg_ineq {M S S₁ P P₁ T lam mu d A₁ A₂ K δ : ℝ} (hM : 0 < M) (hS : S = P + lam * M)
    (hS₁ : S₁ = P₁ + mu * M) (hD : 0 ≤ S - S₁) (hSle : S ≤ 2 * (S - S₁) + 2 * K * M)
    (hPT : P - P₁ ≤ T + 2 * δ * M) (hT : |T| ≤ d * (A₁ * S + A₂ * M)) (hA₁ : 0 ≤ A₁)
    (hd : 0 ≤ d) (h1 : 2 * (d * A₁) ≤ 1) (h2 : d * (2 * A₁ * K + A₂) ≤ δ) :
    mu - lam ≤ 3 * δ := by
  have hdA : 0 ≤ d * A₁ := mul_nonneg hd hA₁
  have e1 : d * A₁ * S ≤ d * A₁ * (2 * (S - S₁) + 2 * K * M) := mul_le_mul_of_nonneg_left hSle hdA
  have e2 : 2 * (d * A₁) * (S - S₁) ≤ 1 * (S - S₁) := mul_le_mul_of_nonneg_right h1 hD
  have e3 : d * (2 * A₁ * K + A₂) * M ≤ δ * M := mul_le_mul_of_nonneg_right h2 hM.le
  have hT' : T ≤ d * (A₁ * S + A₂ * M) := (le_abs_self T).trans hT
  have key : (mu - lam) * M ≤ 3 * δ * M := by nlinarith
  exact le_of_mul_le_mul_right key hM

/-- `|∫_0^1 f(x, s) ds| ≤ C` if `|f(x, ·)| ≤ C` on `[0, 1]`. -/
theorem abs_tint_le {f : E × ℝ → ℝ} {x : E} {C : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, |f (x, s)| ≤ C) :
    |∫ s in (0 : ℝ)..1, f (x, s)| ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun s => f (x, s)) (C := C) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      exact h s (Ioc_subset_Icc_self hs)
  simpa using this

/-- **The estimate for a fixed large frequency**: `μ₁ − λ(τ) ≤ 3 δ`. -/
theorem sub_le_of_large {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) {mu1 : ℝ}
    (hle : ∀ τ : ℝ, 0 < τ → lam τ ≤ mu1)
    {ψ₁ : E → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ} {uxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut : E × ℝ → ℝ} (huD : PerData Ω (cyl Ω hΩ.isOpen) (fun X => ψ₁ X.1) Du uxx ut)
    (hupos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ₁ X.1)
    (hulap : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ∑ i, uxx i i X = -((∫ s in (0 : ℝ)..1, c (X.1, s)) + mu1) * ψ₁ X.1)
    {K : ℝ} (hK : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1,
      ∑ i, Du X (EuclideanSpace.single i 1) ^ 2 ≤ K * ψ₁ X.1 ^ 2)
    {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {δ : ℝ}
    (hcg : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |c X - g X| ≤ δ)
    {B₀ B₁ Bc : ℝ} (hB₀ : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |corr g X| ≤ B₀)
    (hB₁ : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, ∀ i,
      |dx (corr g) X (EuclideanSpace.single i 1)| ≤ B₁)
    (hBc : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |c X| ≤ Bc) (hA : 0 ≤ 2 * B₀ + B₁)
    {τ : ℝ} (hτ : 0 < τ) (h1 : 2 * (τ⁻¹ * (2 * B₀ + B₁)) ≤ 1)
    (h2 : τ⁻¹ * (2 * (2 * B₀ + B₁) * K + (N * B₁ + 2 * B₀ * (3 * Bc + |mu1|))) ≤ δ) :
    mu1 - lam τ ≤ 3 * δ := by
  have hΩo := hΩ.isOpen
  have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
  set Q : Set (E × ℝ) := Ω ×ˢ Ioo (0 : ℝ) 1 with hQ
  have hQm : MeasurableSet Q := hΩo.measurableSet.prod measurableSet_Ioo
  have hQK : ∀ X ∈ Q, X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
    fun X hX => ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  set ĉ : E → ℝ := fun x => ∫ s in (0 : ℝ)..1, c (x, s) with hĉ
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  have hĉc : ContinuousOn ĉ (closure Ω) :=
    continuousOn_timeInt hΩ.isBounded.isCompact_closure hcc
  have hĉc' : ContinuousOn (fun X : E × ℝ => ĉ X.1) (closure Ω ×ˢ Icc 0 1) :=
    hĉc.comp continuousOn_fst fun X hX => hX.1
  -- the adjoint eigenfunction
  have hP := Ch02Freq.principal_freq_rescale hΩo hτ (hlam τ hτ)
  have hc' : ContinuousOn (fun X => τ⁻¹ * c X) (closure Ω ×ˢ univ) := continuousOn_const.mul hc
  have hcper' : ∀ x ∈ closure Ω, ∀ t : ℝ, τ⁻¹ * c (x, t + 1) = τ⁻¹ * c (x, t) :=
    fun x hx t => by rw [hcper x hx t]
  obtain ⟨-, ψ, Dψ, ψxx, ψt, hψD, hψpos, hψeq⟩ := exists_adjoint hΩ hc' hcper' hτi hP
  -- the integrals
  set M := ∫ X in Q, ψ X ^ 2 with hMdef
  set S := ∫ X in Q,
    ∑ i, Dψ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) with hSdef
  set S₁ := ∫ X in Q, ∑ i, Du X (EuclideanSpace.single i 1) *
    ((2 * ψ X / ψ₁ X.1) * Dψ X (EuclideanSpace.single i 1) -
      (ψ X ^ 2 / ψ₁ X.1 ^ 2) * Du X (EuclideanSpace.single i 1)) with hS₁def
  set P := ∫ X in Q, c X * ψ X ^ 2 with hPdef
  set P₁ := ∫ X in Q, ĉ X.1 * ψ X ^ 2 with hP₁def
  set T := ∫ X in Q, fderiv ℝ (corr g) X ((0 : E), (1 : ℝ)) * ψ X ^ 2 with hTdef
  have hM : 0 < M := integral_pos_of_pos hΩ (hψD.cont.pow 2) fun X hX => pow_pos (hψpos X hX) 2
  have IM : IntegrableOn (fun X => ψ X ^ 2) Q :=
    integrableOn_cyl_of_continuousOn hψD.bdd (hψD.cont.pow 2)
  have IP : IntegrableOn (fun X => c X * ψ X ^ 2) Q :=
    integrableOn_cyl_of_continuousOn hψD.bdd (hcc.mul (hψD.cont.pow 2))
  have IP₁ : IntegrableOn (fun X => ĉ X.1 * ψ X ^ 2) Q :=
    integrableOn_cyl_of_continuousOn hψD.bdd (hĉc'.mul (hψD.cont.pow 2))
  have IS : IntegrableOn (fun X =>
      ∑ i, Dψ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) Q :=
    integrableOn_cyl_of_continuousOn hψD.bdd
      (continuousOn_finsetSum _ fun i _ => (hψD.contDi i).mul (hψD.contDi i))
  have hune : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, ψ₁ X.1 ≠ 0 := fun X hX => (hupos X hX).ne'
  have IS₁ : IntegrableOn (fun X => ∑ i, Du X (EuclideanSpace.single i 1) *
      ((2 * ψ X / ψ₁ X.1) * Dψ X (EuclideanSpace.single i 1) -
        (ψ X ^ 2 / ψ₁ X.1 ^ 2) * Du X (EuclideanSpace.single i 1))) Q :=
    integrableOn_cyl_of_continuousOn hψD.bdd
      (continuousOn_finsetSum _ fun i _ => (huD.contDi i).mul
        ((((continuousOn_const.mul hψD.cont).div huD.cont hune).mul (hψD.contDi i)).sub
          (((hψD.cont.pow 2).div (huD.cont.pow 2) fun X hX => pow_ne_zero 2 (hune X hX)).mul
            (huD.contDi i))))
  -- (A) the energy identity
  have hE := energy_adj hΩ hψD (q := fun X => τ⁻¹ * c X) (ℓ := τ⁻¹ * lam τ)
    (continuousOn_const.mul hcc) hψeq
  have eq1 : ∫ X in Q, τ⁻¹ * c X * ψ X ^ 2 = τ⁻¹ * P := by
    rw [hPdef, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => by ring)
  rw [eq1] at hE
  have hSeq : S = P + lam τ * M := by
    have : τ⁻¹ * S = τ⁻¹ * (P + lam τ * M) := by rw [hE]; ring
    exact mul_left_cancel₀ hτi.ne' this
  -- (B) the ground state identity
  have hGr := ground_identity hΩ huD hupos (w := fun X => ĉ X.1 + mu1) hulap hψD.cont hψD.contD
    hψD.hasFDeriv
  have hS₁eq : S₁ = P₁ + mu1 * M := by
    rw [hS₁def, hGr]
    have e : ∫ X in Q, (ĉ X.1 + mu1) * ψ X ^ 2 =
        ∫ X in Q, (ĉ X.1 * ψ X ^ 2 + mu1 * ψ X ^ 2) :=
      integral_congr_ae (ae_of_all _ fun X => by ring)
    rw [e, integral_add IP₁ (IM.const_mul mu1), integral_const_mul]
  -- (C) the pointwise ground state inequality
  have hpt : ∀ X ∈ Q, 0 ≤ (∑ i, Dψ X (EuclideanSpace.single i 1) *
        Dψ X (EuclideanSpace.single i 1)) - ∑ i, Du X (EuclideanSpace.single i 1) *
        ((2 * ψ X / ψ₁ X.1) * Dψ X (EuclideanSpace.single i 1) -
          (ψ X ^ 2 / ψ₁ X.1 ^ 2) * Du X (EuclideanSpace.single i 1)) ∧
      ∑ i, Dψ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) ≤
        2 * ((∑ i, Dψ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) -
          ∑ i, Du X (EuclideanSpace.single i 1) *
          ((2 * ψ X / ψ₁ X.1) * Dψ X (EuclideanSpace.single i 1) -
            (ψ X ^ 2 / ψ₁ X.1 ^ 2) * Du X (EuclideanSpace.single i 1))) + 2 * K * ψ X ^ 2 :=
    fun X hX => ground_pointwise (fun i => Dψ X (EuclideanSpace.single i 1))
      (fun i => Du X (EuclideanSpace.single i 1)) (hupos X (hQK X hX)) (hK X (hQK X hX))
  have hD : 0 ≤ S - S₁ := by
    rw [hSdef, hS₁def, ← integral_sub IS IS₁]
    exact setIntegral_nonneg hQm fun X hX => (hpt X hX).1
  have ISS : IntegrableOn (fun X => (∑ i, Dψ X (EuclideanSpace.single i 1) *
        Dψ X (EuclideanSpace.single i 1)) - ∑ i, Du X (EuclideanSpace.single i 1) *
        ((2 * ψ X / ψ₁ X.1) * Dψ X (EuclideanSpace.single i 1) -
          (ψ X ^ 2 / ψ₁ X.1 ^ 2) * Du X (EuclideanSpace.single i 1))) Q := IS.sub IS₁
  have hSle : S ≤ 2 * (S - S₁) + 2 * K * M := by
    have h := setIntegral_mono_on IS ((ISS.const_mul 2).add (IM.const_mul (2 * K))) hQm
      fun X hX => (hpt X hX).2
    simp only [Pi.add_apply] at h
    rw [integral_add (ISS.const_mul 2) (IM.const_mul (2 * K)), integral_const_mul,
      integral_const_mul, integral_sub IS IS₁] at h
    exact h
  -- the bound `|c + λ| ≤ 3 Bc + |μ₁|`
  have hĉB : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |ĉ X.1| ≤ Bc := fun X hX =>
    abs_tint_le fun s hs => hBc (X.1, s) ⟨hX.1, hs⟩
  have hPP : P - P₁ ≤ 2 * Bc * M := by
    rw [hPdef, hP₁def, ← integral_sub IP IP₁, hMdef, ← integral_const_mul]
    refine setIntegral_mono_on (IP.sub IP₁) (IM.const_mul _) hQm fun X hX => ?_
    have h1 := hBc X (hQK X hX)
    have h2 := hĉB X (hQK X hX)
    have h3 : c X - ĉ X.1 ≤ 2 * Bc := by
      linarith [le_abs_self (c X), neg_abs_le (ĉ X.1)]
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (ψ X))
    linarith
  have hlamlo : mu1 - lam τ ≤ 2 * Bc := by
    have key : (mu1 - lam τ) * M ≤ 2 * Bc * M := by nlinarith
    exact le_of_mul_le_mul_right key hM
  have hB : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |c X + lam τ| ≤ 3 * Bc + |mu1| := by
    intro X hX
    have h1 := hBc X hX
    have h2 := hle τ hτ
    refine (abs_add_le _ _).trans ?_
    have h3 : |lam τ| ≤ 2 * Bc + |mu1| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le mu1]
      · linarith [le_abs_self mu1, (abs_nonneg (c X)).trans h1]
    linarith
  -- (D) the averaging estimate
  have hT := abs_integral_tder_sq_le hΩ hψD (d := τ⁻¹) (lam := lam τ) hτi.le hcc hψeq
    (contDiff_corr hg) (fun x _ => by rw [corr_zero, corr_one]) hB₀ hB₁ hB
  -- (E) from `c` to `g`
  have hTeq : T = ∫ X in Q, (g X - tavg g X.1) * ψ X ^ 2 := by
    rw [hTdef]
    exact integral_congr_ae (ae_of_all _ fun X => by beta_reduce; rw [corr_fderiv_t hg])
  have hgc : ContinuousOn (fun X => (g X - tavg g X.1) * ψ X ^ 2) (closure Ω ×ˢ Icc 0 1) :=
    ((hg.continuous.continuousOn).sub
      ((contDiff_tavg hg).continuous.comp continuous_fst).continuousOn).mul (hψD.cont.pow 2)
  have IT := integrableOn_cyl_of_continuousOn hψD.bdd hgc
  have hPT : P - P₁ ≤ T + 2 * δ * M := by
    rw [hPdef, hP₁def, ← integral_sub IP IP₁, hTeq, hMdef, ← integral_const_mul,
      ← integral_add IT (IM.const_mul _)]
    refine setIntegral_mono_on (IP.sub IP₁) (IT.add (IM.const_mul _)) hQm fun X hX => ?_
    have hXK := hQK X hX
    have h1 : |c X - g X| ≤ δ := hcg X hXK
    have h2 : |ĉ X.1 - tavg g X.1| ≤ δ := by
      have e : ĉ X.1 - tavg g X.1 = ∫ s in (0 : ℝ)..1, (c (X.1, s) - g (X.1, s)) := by
        rw [intervalIntegral.integral_sub]
        · rfl
        · exact (hcc.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs => ⟨hXK.1, hs⟩).intervalIntegrable_of_Icc zero_le_one
        · exact (hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
            _ _
      rw [e]
      exact abs_tint_le (f := fun Y => c Y - g Y) fun s hs => hcg (X.1, s) ⟨hXK.1, hs⟩
    have h3 : c X - ĉ X.1 ≤ (g X - tavg g X.1) + 2 * δ := by
      linarith [le_abs_self (c X - g X), neg_abs_le (ĉ X.1 - tavg g X.1)]
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (ψ X))
    linarith
  exact alg_ineq hM hSeq hS₁eq hD hSle hPT hT hA hτi.le h1 h2

end ReactionDiffusionLib.LamLou.Internal.Ch02Lim

end
