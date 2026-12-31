/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ReactionDiffusionLib.LamLou.AppB.IsTotalCone
public import ReactionDiffusionLib.LamLou.Internal.AppC.Dichotomy
import ReactionDiffusionLib.LamLou.AppB.ThmB_3_1

/-!
# Lam–Lou, Corollary C.1.4 (proof)

If `S : C → C` is compact and has a derivative `L` within `C` at `0` (hypothesis (S5)), then
`f = L` satisfies (S4): `λ⁻¹ S(λx) → Lx` for `x ∈ C`, `L(C) ⊆ C`, and `L` is a compact map on
`C` (Remark C.1.1, restricted to `C`). Moreover `r̃_C(L) ≤ r(L)`, and if `C` is a total cone and
`L` is compact with `r(L) > 0`, the Krein–Rutman theorem (Lam–Lou, Theorem B.3.1) gives an
eigenvector in `C \ {0}`, whence `r̃_C(L) ≥ r(L)`. Theorem C.1.3 then gives Corollary C.1.4.

## Main results

* `ReactionDiffusionLib.LamLou.AppC.tendsto_inv_smul_of_hasFDerivWithinAt`
* `ReactionDiffusionLib.LamLou.AppC.isCompactMapOn_of_hasFDerivWithinAt`
* `ReactionDiffusionLib.LamLou.AppC.bonsallConeSpectralRadius_le_gelfandRadius`
* `ReactionDiffusionLib.LamLou.AppC.cor_C_1_4`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix B, Theorem B.3.1, and Appendix C, Remark C.1.1 and Corollary C.1.4.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X} {S : X → X}
  {L : X →L[ℝ] X}

/-- The derivative within `C` at `0` in `ε`–`δ` form (with `S(0) = 0`). -/
theorem exists_norm_sub_le_of_hasFDerivWithinAt (hS0 : S 0 = 0)
    (hL : HasFDerivWithinAt S L C 0) {c : ℝ} (hc : 0 < c) :
    ∃ η > 0, ∀ y ∈ C, ‖y‖ < η → ‖S y - L y‖ ≤ c * ‖y‖ := by
  have h := hL.isLittleO.def hc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨η, hη, h⟩ := h
  refine ⟨η, hη, fun y hy hyη => ?_⟩
  have := h (by simpa [dist_eq_norm] using hyη) hy
  simpa [hS0] using this

theorem inv_smul_sub_eq {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    lam⁻¹ • S (lam • x) - L x = lam⁻¹ • (S (lam • x) - L (lam • x)) := by
  rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul]

/-- (S5) ⇒ (S4) with `f = L`: `λ⁻¹ S(λx) → Lx` for `x ∈ C`. -/
theorem tendsto_inv_smul_of_hasFDerivWithinAt (hS0 : S 0 = 0)
    (hL : HasFDerivWithinAt S L C 0) {x : X} (hx : x ∈ C) (hC : IsCone C) :
    Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (L x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hδ⟩ := exists_norm_sub_le_of_hasFDerivWithinAt hS0 hL
    (by positivity : 0 < ε / (2 * (‖x‖ + 1)))
  have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam < η / (‖x‖ + 1) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hev] with lam hlam hlamη
  have hlam0 : (0 : ℝ) < lam := hlam
  rw [dist_eq_norm, inv_smul_sub_eq hlam0.ne', norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le)]
  have hnorm : ‖lam • x‖ = lam * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hlam0.le]
  have hsmall : ‖lam • x‖ < η := by
    rw [hnorm]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖x‖ + 1)).mp hlamη
    nlinarith [norm_nonneg x]
  have h1 := hδ _ (smul_mem hC hlam0.le hx) hsmall
  rw [hnorm] at h1
  rw [inv_mul_lt_iff₀ hlam0]
  have h2 : ε / (2 * (‖x‖ + 1)) * (lam * ‖x‖) < lam * ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg x, mul_pos hlam0 hε]
  linarith

/-- (S5) ⇒ `L(C) ⊆ C`. -/
theorem mapsTo_of_hasFDerivWithinAt (hC : IsCone C) (hSC : MapsTo S C C) (hS0 : S 0 = 0)
    (hL : HasFDerivWithinAt S L C 0) : MapsTo L C C := by
  intro x hx
  refine (isClosed hC).mem_of_tendsto (tendsto_inv_smul_of_hasFDerivWithinAt hS0 hL hx hC) ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact smul_mem hC (inv_nonneg.mpr (le_of_lt hlam)) (hSC (smul_mem hC (le_of_lt hlam) hx))

/-- Remark C.1.1 on `C`: if `S` is compact on `C` and differentiable within `C` at `0`, then
`L` is a compact map on `C`. -/
theorem isCompactMapOn_of_hasFDerivWithinAt [CompleteSpace X] (hC : IsCone C) (hS0 : S 0 = 0)
    (hS5 : IsCompactMapOn C S) (hL : HasFDerivWithinAt S L C 0) : IsCompactMapOn C L := by
  intro B hBC hB
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hB
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨η, hη, hδ⟩ := exists_norm_sub_le_of_hasFDerivWithinAt hS0 hL
    (by positivity : 0 < ε / (2 * R'))
  set lam := η / (2 * R')
  have hlam : 0 < lam := by positivity
  set B' := (fun x => lam • x) '' B
  have hB'C : B' ⊆ C := by rintro _ ⟨x, hx, rfl⟩; exact smul_mem hC hlam.le (hBC hx)
  have hB'b : Bornology.IsBounded B' := by
    refine isBounded_iff_forall_norm_le.mpr ⟨lam * R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left (hR x hx) hlam.le
  have htb : TotallyBounded ((lam⁻¹ • ContinuousLinearMap.id ℝ X) '' (S '' B')) :=
    ((hS5 B' hB'C hB'b).totallyBounded.subset subset_closure).image
      (lam⁻¹ • ContinuousLinearMap.id ℝ X).uniformContinuous
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (by positivity)
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hp : lam⁻¹ • S (lam • x) ∈ (lam⁻¹ • ContinuousLinearMap.id ℝ X) '' (S '' B') :=
    ⟨S (lam • x), ⟨lam • x, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩
  obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.mp (hcover hp)
  refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  have hdist : dist (L x) (lam⁻¹ • S (lam • x)) ≤ ε / 2 := by
    rw [dist_comm, dist_eq_norm, inv_smul_sub_eq hlam.ne', norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
    have hxR : ‖x‖ ≤ R' := (hR x hx).trans (le_max_left _ _)
    have hnorm : ‖lam • x‖ = lam * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
    have hsmall : ‖lam • x‖ < η := by
      rw [hnorm]
      have : lam * ‖x‖ ≤ lam * R' := mul_le_mul_of_nonneg_left hxR hlam.le
      have h2 : lam * R' = η / 2 := by simp only [lam]; field_simp
      linarith
    have h1 := hδ _ (smul_mem hC hlam.le (hBC hx)) hsmall
    rw [hnorm] at h1
    rw [inv_mul_le_iff₀ hlam]
    calc ‖S (lam • x) - L (lam • x)‖ ≤ ε / (2 * R') * (lam * ‖x‖) := h1
      _ ≤ ε / (2 * R') * (lam * R') := by gcongr
      _ = lam * (ε / 2) := by field_simp
  rw [mem_ball] at hpy ⊢
  calc dist (L x) y ≤ dist (L x) (lam⁻¹ • S (lam • x)) + dist (lam⁻¹ • S (lam • x)) y :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

theorem iterate_eq_pow_apply (L : X →L[ℝ] X) (n : ℕ) (x : X) : (⇑L)^[n] x = (L ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, pow_succ]; rfl

/-- `r̃_C(L) ≤ r(L)`. -/
theorem bonsallConeSpectralRadius_le_gelfandRadius [CompleteSpace X] (C : Set X)
    (L : X →L[ℝ] X) : bonsallConeSpectralRadius C L ≤ ENNReal.ofReal (gelfandRadius L) := by
  unfold bonsallConeSpectralRadius
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (‖L ^ n‖ ^ (n : ℝ)⁻¹)) atTop
      (𝓝 (ENNReal.ofReal (gelfandRadius L))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_gelfandRadius L)
  refine (limsup_le_limsup (Eventually.of_forall fun n => ?_)).trans htend.limsup_eq.le
  have hsup : (⨆ x ∈ C, ⨆ (_ : ‖x‖ ≤ 1), ‖(⇑L)^[n] x‖ₑ) ≤ ENNReal.ofReal ‖L ^ n‖ := by
    refine iSup₂_le fun x _ => iSup_le fun hx1 => ?_
    rw [← ofReal_norm, iterate_eq_pow_apply]
    refine ENNReal.ofReal_le_ofReal ((L ^ n).le_opNorm x |>.trans ?_)
    exact mul_le_of_le_one_right (norm_nonneg _) hx1
  refine (ENNReal.rpow_le_rpow hsup (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]

/-- An eigenvector `Lx = rx`, `x ∈ C \ {0}`, `r ≥ 0`, gives `r ≤ r̃_C(L)`. -/
theorem ofReal_le_bonsallConeSpectralRadius (hC : IsCone C) {x : X} (hx : x ∈ C) (hx0 : x ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (heig : L x = r • x) :
    ENNReal.ofReal r ≤ bonsallConeSpectralRadius C L := by
  unfold bonsallConeSpectralRadius
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set y := ‖x‖⁻¹ • x
  have hyC : y ∈ C := smul_mem hC (inv_nonneg.mpr hn.le) hx
  have hy1 : ‖y‖ = 1 := by
    simp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hiter : ∀ n : ℕ, (⇑L)^[n] y = r ^ n • y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul]
      simp only [y]
      rw [map_smul, heig]
      simp only [smul_smul]
      congr 1
      ring
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : n ≠ 0 := by omega
  have hsup : ENNReal.ofReal (r ^ n) ≤ (⨆ x ∈ C, ⨆ (_ : ‖x‖ ≤ 1), ‖(⇑L)^[n] x‖ₑ) := by
    refine le_iSup₂_of_le y hyC (le_iSup_of_le hy1.le ?_)
    rw [← ofReal_norm, hiter n, norm_smul, hy1, mul_one, Real.norm_of_nonneg (pow_nonneg hr n)]
  refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow hsup (by positivity))
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hr n) (by positivity),
    Real.pow_rpow_inv_natCast hr hn0]

/-- **Lam–Lou, Corollary C.1.4** (statement of `lamlou_cor_C_1_4`). -/
theorem cor_C_1_4 [CompleteSpace X]
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {S : X → X} (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    (hS5 : IsCompactMapOn C S) {L : X →L[ℝ] X} (hL : HasFDerivWithinAt S L C 0) :
    (gelfandRadius L ≤ 1 → ∀ x ∈ C, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 0)) ∧
    (IsTotalCone C → IsCompactOperator L → 1 < gelfandRadius L →
      ∃ xs ∈ C ∩ interior K, S xs = xs ∧ (∀ y ∈ C ∩ interior K, S y = y → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 xs)) := by
  have hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (L x)) :=
    fun x hx => tendsto_inv_smul_of_hasFDerivWithinAt hS1.1 hL hx hC
  have h13 := thm_C_1_3 hK hC hCK hSC hScont hS1 hS2 hS3
    (mapsTo_of_hasFDerivWithinAt hC hSC hS1.1 hL)
    (isCompactMapOn_of_hasFDerivWithinAt hC hS1.1 hS5 hL) L.continuous.continuousOn hS4
  refine ⟨fun hg => h13.2.1 ?_, fun htot hcomp hg => h13.2.2 ?_⟩
  · exact (bonsallConeSpectralRadius_le_gelfandRadius C L).trans
      (ENNReal.ofReal_le_one.mpr hg)
  · obtain ⟨x₀, hx₀, -, -, heig, -⟩ := lamlou_thm_B_3_1 hcomp
      (mapsTo_of_hasFDerivWithinAt hC hSC hS1.1 hL).image_subset (by linarith) htot
    exact (ENNReal.one_lt_ofReal.mpr hg).trans_le
      (ofReal_le_bonsallConeSpectralRadius hC hx₀.1 hx₀.2 (gelfandRadius_nonneg L) heig)

end ReactionDiffusionLib.LamLou.AppC

end
