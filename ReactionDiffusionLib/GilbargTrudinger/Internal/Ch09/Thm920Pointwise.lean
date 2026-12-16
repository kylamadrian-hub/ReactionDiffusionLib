/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Normalize
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.StrongLMP
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
import TauCeti.Analysis.Sobolev.Wkp.PreciseRepresentative

/-!
# Gilbarg–Trudinger Theorem 9.20: the pointwise form

Under the setting (9.47) (`ReactionDiffusionLib.GilbargTrudinger.Condition947`), a function
`u ∈ W^{2,n}(Ω)` with `Lu ≥ f`, `f ∈ Lⁿ(Ω)`, has a continuous representative `ū` with

`ū(x) ≤ C (R^(-n/p) ‖ū⁺‖_{Lᵖ(B_R(x))} + (R/λ) ‖f⁻‖_{Lⁿ(B_R(x))})` for `x ∈ B_R(y)`,

whenever `B_{2R}(y) ⊂ Ω` and `νR² ≤ K`, with `C = C(n, γ, K, p)`. The coefficients are normalised
pointwise (`ReactionDiffusionLib.GilbargTrudinger.exists_normalizer_of_condition947`), `u` is
represented in Tau Ceti's `W^{2,n}`
(`ReactionDiffusionLib.GilbargTrudinger.exists_wkp_of_hasW2pWeakDerivs`), and the strong local
maximum principle with lower-order terms
(`ReactionDiffusionLib.GilbargTrudinger.exists_le_mul_rpow_mul_eLpNorm_posPart_add_lot_of_wkp`)
is applied on `B_R(x) ⊂ B_{2R}(y)` at its centre.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.thm920_pointwise`
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger

open MeasureTheory Metric TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal

variable {n : ℕ}

/-- `Lu / l` in normalised form: with the symmetric part of `a` (the weak Hessian being
symmetric), `(a / l)ˢʸᵐ : D²u + (b / l)·Du + (c / l) u = Lu / l`. -/
theorem strongOp_div_eq {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {l : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hsym : ∀ i j, D2u i j z = D2u j i z) :
    ∑ i, ∑ j, ((l z)⁻¹ • coefficientSymmetricPart (a z)) i j * D2u i j z +
        ∑ i, ((l z)⁻¹ • b z) i * Du i z + c z / l z * u z =
      (l z)⁻¹ * strongOp a b c u Du D2u z := by
  have hS : ∑ i, ∑ j, a z j i * D2u i j z = ∑ i, ∑ j, a z i j * D2u i j z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym]
  have e1 : ∀ i j, ((l z)⁻¹ • coefficientSymmetricPart (a z)) i j * D2u i j z =
      (l z)⁻¹ / 2 * (a z i j * D2u i j z) + (l z)⁻¹ / 2 * (a z j i * D2u i j z) := by
    intro i j
    rw [Matrix.smul_apply, coefficientSymmetricPart_apply, smul_eq_mul]
    ring
  have e2 : ∀ i, ((l z)⁻¹ • b z) i * Du i z = (l z)⁻¹ * (b z i * Du i z) := by
    intro i
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hS, strongOp]
  ring

/-- **Theorem 9.20, pointwise form.** -/
theorem thm920_pointwise (hn : 0 < n) (γ K p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), f x ≤ strongOp a b c u Du D2u x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → ν * R ^ 2 ≤ K → 0 < R →
        ∃ ū : EuclideanSpace ℝ (Fin n) → ℝ, ū =ᵐ[volume.restrict Ω] u ∧ ContinuousOn ū Ω ∧
          ∀ x ∈ ball y R, ū x ≤ C * (R ^ (-(n : ℝ) / p) *
            (eLpNorm (fun z ↦ (ū z)⁺) (ENNReal.ofReal p) (volume.restrict (ball x R))).toReal +
            R / lam * (eLpNorm (fun z ↦ (f z)⁻) n (volume.restrict (ball x R))).toReal) := by
  have : Fact (1 ≤ ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞)) :=
    ⟨by rw [Fintype.card_fin]; exact_mod_cast hn⟩
  set κ : ℝ := (1 + (n : ℝ) ^ 2 * max γ 0) + √(max K 0) + max K 0
  obtain ⟨C, hC, H⟩ :=
    exists_le_mul_rpow_mul_eLpNorm_posPart_add_lot_of_wkp (ι := Fin n) (κ := κ) hp
  refine ⟨C, hC, ?_⟩
  intro Ω a b c u f Du D2u lam ν R y hΩ hcond hu hLu hf hB hK hR
  obtain ⟨l, hl⟩ := exists_normalizer_of_condition947 hn hcond
  have hlam : 0 < lam := hcond.1
  set Ω' : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  have hu' : HasW2pWeakDerivs (Ω' : Set (EuclideanSpace ℝ (Fin n)))
      ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞) u Du D2u := by
    rw [Fintype.card_fin]
    exact hu
  obtain ⟨W, hWu, hWG, hWH⟩ := exists_wkp_of_hasW2pWeakDerivs hu'
  set ū := MeasureTheory.preciseRepresentative volume (Wkp.value 2 W)
  have hūc : ContinuousOn ū Ω' :=
    Wkp.continuousOn_preciseRepresentative (by simp) W
  have hū : (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω'] ū :=
    Wkp.ae_eq_preciseRepresentative 2 W
  have hūu : ū =ᵐ[volume.restrict Ω] u := hū.symm.trans hWu
  refine ⟨ū, hūu, hūc, fun x hx ↦ ?_⟩
  -- The ball `B_R(x)` and its closure lie in `B_{2R}(y) ⊂ Ω`.
  have hsub : closedBall x R ⊆ Ω' := fun z hz ↦ hB (by
    rw [mem_ball]
    have h1 := mem_closedBall.1 hz
    have h2 := mem_ball.1 hx
    linarith [dist_triangle z x y])
  have hball : ball x R ⊆ Ω := ball_subset_closedBall.trans hsub
  have hxΩ : x ∈ Ω := hball (mem_ball_self hR)
  -- Constants.
  have hγ1 : 1 ≤ γ := by
    obtain ⟨-, hlow, hup, -, -⟩ := hl x hxΩ
    have hl0 : 0 < l x := hlam.trans_le (hl x hxΩ).1
    have e : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ ^ 2 = 1 := by simp
    have h1 := (hlow _).trans (hup (EuclideanSpace.single ⟨0, hn⟩ 1))
    rw [e, mul_one, mul_one] at h1
    nlinarith
  have hν : 0 ≤ ν := by
    obtain ⟨hlx, -, -, -, hc⟩ := hl x hxΩ
    have hl0 : 0 < l x := hlam.trans_le hlx
    by_contra h
    nlinarith [abs_nonneg (c x)]
  -- The normalised coefficients on `Ω`.
  set a' : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun z ↦ (l z)⁻¹ • coefficientSymmetricPart (a z)
  set b' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ (l z)⁻¹ • b z
  set c' : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ c z / l z
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ -((f z)⁻ / lam)
  have hlpos : ∀ z ∈ Ω, 0 < l z := fun z hz ↦ hlam.trans_le (hl z hz).1
  have ha : UniformlyEllipticOn (ball x R) a' 1 (1 + (n : ℝ) ^ 2 * γ) :=
    uniformlyEllipticOn_normalized (by linarith) (fun z hz ↦ hlpos z (hball hz))
      (fun z hz ↦ (hl z (hball hz)).2.1) (fun z hz ↦ (hl z (hball hz)).2.2.1)
  have hb : ∀ z ∈ ball x R, ‖b' z‖ ≤ √ν := by
    intro z hz
    have h := (hl z (hball hz)).2.2.2.1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hlpos z (hball hz)).le),
      inv_mul_le_iff₀ (hlpos z (hball hz)), mul_comm]
    exact h
  have hc : ∀ z ∈ ball x R, |c' z| ≤ ν := by
    intro z hz
    have h := (hl z (hball hz)).2.2.2.2
    rw [abs_div, abs_of_pos (hlpos z (hball hz)), div_le_iff₀ (hlpos z (hball hz))]
    exact h
  have hκ : 1 + (n : ℝ) ^ 2 * γ + √ν * R + ν * R ^ 2 ≤ κ * 1 := by
    have h1 : √ν * R ≤ √(max K 0) := by
      have : √ν * R = √(ν * R ^ 2) := by
        rw [Real.sqrt_mul hν, Real.sqrt_sq hR.le]
      rw [this]
      exact Real.sqrt_le_sqrt (hK.trans (le_max_left _ _))
    have h2 : ν * R ^ 2 ≤ max K 0 := hK.trans (le_max_left _ _)
    simp only [κ, mul_one, max_eq_left (by linarith : (0 : ℝ) ≤ γ)]
    linarith
  -- The subsolution inequality in normalised form.
  have hsym := fun i j ↦ ae_D2u_symm_of_hasW2pWeakDerivs hu' i j
  have heq : ∀ᵐ z ∂volume.restrict (ball x R), F z ≤
      ∑ i, ∑ j, a' z i j * Wkp.iteratedGradient 1 W z (EuclideanSpace.single j 1) i +
        ∑ i, b' z i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) z i + c' z * ū z := by
    have hall : ∀ᵐ z ∂volume.restrict Ω, z ∈ Ω ∧
        f z ≤ strongOp a b c u Du D2u z ∧
        (∀ i j, Wkp.iteratedGradient 1 W z (EuclideanSpace.single j 1) i = D2u i j z) ∧
        (∀ i, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) z i = Du i z) ∧ ū z = u z ∧
        ∀ i j, D2u i j z = D2u j i z := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet, hLu,
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hWH i j, ae_all_iff.2 hWG, hūu,
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hsym i j] with z h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball hall] with z hz
    obtain ⟨hzΩ, hfz, hH, hG, hūz, hs⟩ := hz
    simp only [hH, hG, hūz, a', b', c']
    rw [strongOp_div_eq hs]
    have hl0 := hlpos z hzΩ
    have hlz := (hl z hzΩ).1
    have h1 : -((f z)⁻ / lam) ≤ -((f z)⁻ / l z) :=
      neg_le_neg (div_le_div_of_nonneg_left (negPart_nonneg _) hlam hlz)
    have hneg : -(f z)⁻ ≤ f z := by
      linarith [posPart_sub_negPart (f z), posPart_nonneg (f z)]
    have h2 : -((f z)⁻ / l z) ≤ f z / l z := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hneg hl0.le
    have h3 : f z / l z ≤ (l z)⁻¹ * strongOp a b c u Du D2u z := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hfz (inv_nonneg.2 hl0.le)
    exact h1.trans (h2.trans h3)
  -- The right-hand side `F⁻ = f⁻ / λ`.
  have hFneg : (fun z ↦ (F z)⁻) = lam⁻¹ • fun z ↦ (f z)⁻ := by
    funext z
    simp only [F, Pi.smul_apply, smul_eq_mul]
    have h0 : -((f z)⁻ / lam) ≤ 0 := neg_nonpos.2 (div_nonneg (negPart_nonneg _) hlam.le)
    rw [negPart_eq_neg.2 h0, neg_neg, div_eq_inv_mul]
  have hfneg : MemLp (fun z ↦ (f z)⁻) n (volume.restrict Ω) := by
    simpa [negPart_def] using hf.neg_part
  have hFm : MemLp (fun z ↦ (F z)⁻) (Fintype.card (Fin n)) (volume.restrict (ball x R)) := by
    rw [hFneg, Fintype.card_fin]
    exact (hfneg.mono_measure (Measure.restrict_mono hball le_rfl)).const_smul _
  have hmain := H W hsub ha hb hc hκ hūc hū heq hFm x (mem_ball_self (half_pos hR))
  have hFn : (eLpNorm (fun z ↦ (F z)⁻) (Fintype.card (Fin n))
      (volume.restrict (ball x R))).toReal =
      lam⁻¹ * (eLpNorm (fun z ↦ (f z)⁻) n (volume.restrict (ball x R))).toReal := by
    rw [hFneg, Fintype.card_fin, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
  rw [hFn, Fintype.card_fin] at hmain
  refine hmain.trans_eq ?_
  ring

end ReactionDiffusionLib.GilbargTrudinger

end
