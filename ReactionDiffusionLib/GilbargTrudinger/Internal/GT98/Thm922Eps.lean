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
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.WHNormalized
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.NormSetup
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Normalize
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Cor921
import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
import TauCeti.Analysis.Sobolev.Wkp.PreciseRepresentative
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gilbarg–Trudinger Theorem 9.22 with an additive `ε`

The weak Harnack inequality (9.52) with `(R/λ)‖f‖ₙ` replaced by `A₀ (R/λ)‖f⁺‖ₙ + ε`, for every
`ε > 0`: normalisation of (9.47) (`exists_normalizer_of_condition947`), the Sobolev function `W`
representing `−u` (`exists_wkp_of_hasW2pWeakDerivs`) with its continuous representative, and
`ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.weak_harnack_normalized`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.weak_harnack_eps`
-/

public section

noncomputable section

open MeasureTheory Metric TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

variable {n : ℕ}

/-- **Theorem 9.22 up to an additive `ε`.** -/
theorem weak_harnack_eps {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ p D A₀ : ℝ, 0 < p ∧ 0 ≤ D ∧ 0 ≤ A₀ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x) →
        MemLp f n (volume.restrict Ω) →
        ball y (2 * R) ⊆ Ω → (∀ᵐ x ∂(volume.restrict (ball y (2 * R))), 0 ≤ u x) →
        ν * R ^ 2 ≤ K → 0 < R → ∀ ε : ℝ, 0 < ε →
        ∀ᵐ x' ∂(volume.restrict (ball y R)),
          ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p) ^ p⁻¹ ≤
            ENNReal.ofReal D * (ENNReal.ofReal (u x') + ENNReal.ofReal (A₀ * (R / lam) *
              (eLpNorm (fun x ↦ (f x)⁺) n (volume.restrict (ball y (2 * R)))).toReal + ε)) := by
  have : Fact (1 ≤ ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞)) :=
    ⟨by rw [Fintype.card_fin]; exact_mod_cast hn⟩
  set κ : ℝ := 1 + (n : ℝ) ^ 2 * max γ 0
  obtain ⟨p, C', ε', hp, hC', hε', H⟩ := weak_harnack_normalized hn (κ := κ) (K := max K 0)
    (by positivity) (le_max_right _ _)
  refine ⟨p, (2 * C') ^ p⁻¹, 1 / ε', hp, by positivity, by positivity, ?_⟩
  intro Ω a b c u f Du D2u lam ν R y hΩ hcond hu hLu hf hB hu0 hK hR ε hε
  obtain ⟨l, hl⟩ := exists_normalizer_of_condition947 hn hcond
  have hlam : 0 < lam := hcond.1
  set Ω' : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  have hun : HasW2pWeakDerivs (Ω' : Set (EuclideanSpace ℝ (Fin n)))
      ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞) u Du D2u := by
    rw [Fintype.card_fin]; exact hu
  obtain ⟨W, hWu, hWG, hWH⟩ := exists_wkp_of_hasW2pWeakDerivs hun.neg
  set ūW := MeasureTheory.preciseRepresentative volume (Wkp.value 2 W)
  have hūWc : ContinuousOn ūW Ω' := Wkp.continuousOn_preciseRepresentative (by simp) W
  have hūW : (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω'] ūW :=
    Wkp.ae_eq_preciseRepresentative 2 W
  set ū : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -ūW x
  have hcont : ContinuousOn ū Ω' := hūWc.neg
  have hval : (Wkp.value 2 W : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω']
      fun x ↦ -ū x := hūW.trans (ae_of_all _ fun x ↦ by simp [ū])
  have hūu : ū =ᵐ[volume.restrict Ω] u := by
    filter_upwards [hūW, hWu] with x h1 h2
    simp only [ū]
    have : ūW x = -u x := h1.symm.trans h2
    linarith
  have hyΩ : y ∈ Ω := hB (mem_ball_self (by linarith))
  have hγ0 : 0 ≤ γ := by
    obtain ⟨-, hlow, hup, -, -⟩ := hl y hyΩ
    have hl0 : 0 < l y := hlam.trans_le (hl y hyΩ).1
    have e : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ ^ 2 = 1 := by simp
    have h1 := (hlow _).trans (hup (EuclideanSpace.single ⟨0, hn⟩ 1))
    rw [e, mul_one, mul_one] at h1
    nlinarith
  have hν : 0 ≤ ν := by
    obtain ⟨hly, -, -, -, hc⟩ := hl y hyΩ
    have hl0 : 0 < l y := hlam.trans_le hly
    nlinarith [abs_nonneg (c y)]
  have hlpos : ∀ z ∈ Ω, 0 < l z := fun z hz ↦ hlam.trans_le (hl z hz).1
  -- The normalised data on `B_{2R}(y)`.
  have ha := uniformlyEllipticOn_normalized (s := ball y (2 * R)) (a := a) (l := l) hγ0
    (fun z hz ↦ hlpos z (hB hz)) (fun z hz ↦ (hl z (hB hz)).2.1) (fun z hz ↦ (hl z (hB hz)).2.2.1)
  have hLam : 1 + (n : ℝ) ^ 2 * γ ≤ κ := by simp only [κ, max_eq_left hγ0, le_refl]
  have hsymm : ∀ x ∈ ball y (2 * R),
      ((l x)⁻¹ • coefficientSymmetricPart (a x)).IsSymm := fun x _ ↦
    (coefficientSymmetricPart_isSymm _).smul _
  have hent : ∀ x ∈ ball y (2 * R), ∀ i j,
      |((l x)⁻¹ • coefficientSymmetricPart (a x)) i j| ≤ γ := by
    intro x hx i j
    have hl0 := hlpos x (hB hx)
    obtain ⟨-, hlow, hup, -, -⟩ := hl x (hB hx)
    have h := abs_symm_entry_le (A := a x) (L := γ * l x)
      (fun ξ ↦ (mul_nonneg hl0.le (sq_nonneg _)).trans (hlow ξ)) hup i j
    rw [Matrix.smul_apply, coefficientSymmetricPart_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hl0), inv_mul_le_iff₀ hl0, mul_comm]
    exact h
  have hb : ∀ x ∈ ball y (2 * R), ‖(l x)⁻¹ • b x‖ ≤ √ν := by
    intro x hx
    have h := (hl x (hB hx)).2.2.2.1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hlpos x (hB hx)).le),
      inv_mul_le_iff₀ (hlpos x (hB hx)), mul_comm]
    exact h
  have hc : ∀ x ∈ ball y (2 * R), |c x / l x| ≤ ν := by
    intro x hx
    have h := (hl x (hB hx)).2.2.2.2
    rw [abs_div, abs_of_pos (hlpos x (hB hx)), div_le_iff₀ (hlpos x (hB hx))]
    exact h
  have hβR : √ν * R ≤ √(max K 0) := by
    have : √ν * R = √(ν * R ^ 2) := by rw [Real.sqrt_mul hν, Real.sqrt_sq hR.le]
    rw [this]; exact Real.sqrt_le_sqrt (hK.trans (le_max_left _ _))
  have hγR : ν * R ^ 2 ≤ max K 0 := hK.trans (le_max_left _ _)
  have hnn : ∀ x ∈ ball y (2 * R), 0 ≤ ū x := by
    refine nonneg_of_ae_nonneg isOpen_ball (hcont.mono hB) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB hūu, hu0] with x h1 h2
    rw [h1]; exact h2
  have hsub := ae_neg_le_normalized (Ω := Ω') hlam (fun x hx ↦ (hl x hx).1) hun hLu W hWG hWH hūu
  -- The level `s₀` and the `Lⁿ` condition.
  set F : ℝ := (eLpNorm (fun x ↦ (f x)⁺) n (volume.restrict (ball y (2 * R)))).toReal
  have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
  have hFfin : eLpNorm (fun x ↦ (f x)⁺) n (volume.restrict (ball y (2 * R))) ≠ ∞ := by
    have h1 : MemLp (fun x ↦ (f x)⁺) n (volume.restrict Ω) := by
      simpa [posPart_def] using hf.pos_part
    exact ((h1.mono_measure (Measure.restrict_mono hB le_rfl))).eLpNorm_ne_top
  set s₀ : ℝ := 1 / ε' * (R / lam) * F + ε
  have hs₀ : 0 < s₀ := by positivity
  have hfc : ENNReal.ofReal R * eLpNorm (fun x ↦ ((fun z ↦ (f z)⁺ / lam) x)⁺) n
      (volume.restrict (ball y (2 * R))) ≤ ENNReal.ofReal (ε' * s₀) := by
    have e : (fun x ↦ ((fun z ↦ (f z)⁺ / lam) x)⁺) = lam⁻¹ • fun x ↦ (f x)⁺ := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [posPart_eq_self.2 (div_nonneg (posPart_nonneg _) hlam.le), div_eq_inv_mul]
    rw [e, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hlam.le),
      ← ENNReal.ofReal_toReal hFfin, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hR.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ε' * s₀ = R / lam * F + ε' * ε := by simp only [s₀]; field_simp
    rw [this]
    have : R * (lam⁻¹ * F) = R / lam * F := by ring
    rw [this]
    nlinarith
  have hmain := H (Lam := 1 + (n : ℝ) ^ 2 * γ) (Λ' := γ) (β := √ν) (γ₀ := ν) (R := R) (s₀ := s₀)
    (y := y) (a := fun x ↦ (l x)⁻¹ • coefficientSymmetricPart (a x))
    (b := fun x ↦ (l x)⁻¹ • b x) (c₀ := fun x ↦ c x / l x) (ū := ū)
    (f := fun z ↦ (f z)⁺ / lam) (Ω := Ω') W hR hB hs₀ ha hLam hsymm hent hb hc hβR hγR
    (Real.sqrt_nonneg _) hν hcont hval hnn (ae_restrict_of_ae_restrict_of_subset hB hsub) hfc
  have hūuR : ∀ᵐ x ∂(volume.restrict (ball y R)), ū x = u x :=
    ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball (by linarith)).trans hB) hūu
  have hRB : ball y R ⊆ ball y (2 * R) := ball_subset_ball (by linarith)
  filter_upwards [hmain, hūuR, ae_restrict_mem measurableSet_ball] with x' hx' hx'u hx'b
  have hint : ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p =
      ∫⁻ z in ball y R, ENNReal.ofReal (ū z) ^ p :=
    lintegral_congr_ae (by filter_upwards [hūuR] with z hz; rw [hz])
  have hV0 : volume (ball y R) ≠ 0 := (measure_ball_pos volume y hR).ne'
  have hVt : volume (ball y R) ≠ ∞ := measure_ball_lt_top.ne
  have hū0 : 0 ≤ ū x' := hnn x' (hRB hx'b)
  set Y := ENNReal.ofReal (ū x' + s₀)
  have hX : ENNReal.ofReal (ū x') ^ p + ENNReal.ofReal s₀ ^ p ≤ 2 * Y ^ p := by
    have h1 : ENNReal.ofReal (ū x') ^ p ≤ Y ^ p :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hp.le
    have h2 : ENNReal.ofReal s₀ ^ p ≤ Y ^ p :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hp.le
    rw [two_mul]; exact add_le_add h1 h2
  have havg : (volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p ≤
      ENNReal.ofReal (2 * C') * Y ^ p := by
    rw [hint]
    calc (volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (ū z) ^ p
        ≤ (volume (ball y R))⁻¹ * (ENNReal.ofReal C' * volume (ball y R) *
          (ENNReal.ofReal (ū x') ^ p + ENNReal.ofReal s₀ ^ p)) := by gcongr
      _ = ENNReal.ofReal C' * (ENNReal.ofReal (ū x') ^ p + ENNReal.ofReal s₀ ^ p) := by
          rw [mul_comm (ENNReal.ofReal C'), mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt,
            one_mul]
      _ ≤ ENNReal.ofReal C' * (2 * Y ^ p) := by gcongr
      _ = ENNReal.ofReal (2 * C') * Y ^ p := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  calc ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (u z) ^ p) ^ p⁻¹
      ≤ (ENNReal.ofReal (2 * C') * Y ^ p) ^ p⁻¹ := by gcongr
    _ = ENNReal.ofReal ((2 * C') ^ p⁻¹) * Y := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv hp.ne',
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    _ = ENNReal.ofReal ((2 * C') ^ p⁻¹) * (ENNReal.ofReal (u x') + ENNReal.ofReal s₀) := by
        rw [← hx'u, ← ENNReal.ofReal_add hū0 hs₀.le]

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
