/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppB.BonsallConeSpectralRadius
public import ReactionDiffusionLib.LamLou.Internal.AppC.Eigen
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Bonsall cone spectral radius at an interior eigenvector

Let `C ⊆ K` be cones (Lam–Lou, Definition B.2.1(1)) and `f : C → C` compact, positively
homogeneous of degree one and monotone with respect to `K`. If `f(x̃) = μ x̃` with
`x̃ ∈ C ∩ Int K`, `x̃ ≠ 0` and `μ > 0`, then the Bonsall cone spectral radius (B.3) is
`r̃_C(f) = μ`.

The lower bound is immediate. For the upper bound, every `y ∈ C` with `‖y‖ ≤ 1` satisfies
`y ≤_K T x̃`; the normalized orbit `μ⁻ⁿ fⁿ(y)` stays in the order interval below `T x̃`, on which
compactness of `f` gives `‖f(z)‖ ≤ MR + (μ/2)‖z‖`. Hence `‖fⁿ(y)‖ ≤ B μⁿ` uniformly. No
normality of `K` is needed.

## Main results

* `ReactionDiffusionLib.LamLou.AppC.bonsallConeSpectralRadius_eq_of_eigenvector`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix B, Definition B.2.5 and (B.3), and Appendix C, Lemma C.1.2(5).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K C : Set X} {f : X → X}

/-- The uniform orbit bound `‖fⁿ(y)‖ ≤ B μⁿ` for `y ∈ C`, `‖y‖ ≤ 1`. -/
theorem exists_iterate_norm_le (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f)
    (hhom : ∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K)
    {xt : X} (hxt : xt ∈ C ∩ interior K) {μ : ℝ} (hμ : 0 < μ) (heig : f xt = μ • xt) :
    ∃ Bd : ℝ, 0 < Bd ∧ ∀ n : ℕ, ∀ y ∈ C, ‖y‖ ≤ 1 → ‖f^[n] y‖ ≤ Bd * μ ^ n := by
  obtain ⟨T, hT0, hT⟩ := exists_smul_sub_mem_of_norm_le_one hK hxt.2
  set w := T • xt with hw
  have hwC : w ∈ C := smul_mem hC hT0.le hxt.1
  have hfw : ∀ c : ℝ, 0 ≤ c → f (c • w) = (c * μ) • w := by
    intro c hc
    rw [hhom w hwC c hc, hw, hhom xt hxt.1 T hT0.le, heig]
    simp only [smul_smul]
    congr 1
    ring
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_isCompactMapOn hC hfc hhom
  set B := C ∩ closedBall (0 : X) 1
  have hcpt : IsCompact (closure (f '' B)) :=
    hfc B inter_subset_left (isBounded_closedBall.subset inter_subset_right)
  have hcl : closure (f '' B) ⊆ C :=
    closure_minimal (image_subset_iff.mpr fun x hx => hfC hx.1) (isClosed hC)
  -- sublinear growth of `f` on the order interval below `w`
  have hR : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ C, w - z ∈ K → R ≤ ‖z‖ → ‖f z‖ ≤ μ / 2 * ‖z‖ := by
    by_contra hR
    have hk : ∀ k : ℕ, ∃ z ∈ C, w - z ∈ K ∧ (k : ℝ) + 1 ≤ ‖z‖ ∧ μ / 2 * ‖z‖ < ‖f z‖ := by
      intro k
      by_contra hk
      refine hR ⟨(k : ℝ) + 1, by positivity, fun z hz hwz hRz => ?_⟩
      by_contra hlt
      exact hk ⟨z, hz, hwz, hRz, lt_of_not_ge hlt⟩
    choose z hzC hwz hzR hzf using hk
    have hzpos : ∀ k, 0 < ‖z k‖ := fun k => by
      have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith [hzR k]
    set v : ℕ → X := fun k => ‖z k‖⁻¹ • z k
    have hvB : ∀ k, v k ∈ B := fun k => by
      refine ⟨smul_mem hC (inv_nonneg.mpr (hzpos k).le) (hzC k), ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hzpos k).le), inv_mul_cancel₀ (hzpos k).ne']
    have hfv : ∀ k, f (v k) = ‖z k‖⁻¹ • f (z k) := fun k =>
      hhom _ (hzC k) _ (inv_nonneg.mpr (hzpos k).le)
    have hfvn : ∀ k, μ / 2 < ‖f (v k)‖ := fun k => by
      rw [hfv k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hzpos k).le),
        lt_inv_mul_iff₀ (hzpos k)]
      linarith [hzf k]
    obtain ⟨a, haC, φ, hφ, hlim⟩ :=
      hcpt.tendsto_subseq fun k => subset_closure ⟨v k, hvB k, rfl⟩
    have hanorm : μ / 2 ≤ ‖a‖ :=
      ge_of_tendsto' ((continuous_norm.tendsto a).comp hlim) fun k => (hfvn (φ k)).le
    have hord : ∀ k, (‖z k‖⁻¹ * μ) • w - f (v k) ∈ K := fun k => by
      have h1 : ‖z k‖⁻¹ • w - v k ∈ K := sub_smul_mem hK (inv_nonneg.mpr (hzpos k).le) (hwz k)
      have h2 := hmono _ (hvB k).1 _ (smul_mem hC (inv_nonneg.mpr (hzpos k).le) hwC) h1
      rwa [hfw _ (inv_nonneg.mpr (hzpos k).le)] at h2
    have hcoef : Tendsto (fun k => ‖z (φ k)‖⁻¹ * μ) atTop (𝓝 (0 * μ)) := by
      refine Tendsto.mul_const μ (tendsto_inv_atTop_zero.comp ?_)
      refine tendsto_atTop_mono (fun k => hzR (φ k)) ?_
      exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp
        hφ.tendsto_atTop
    have hlim2 := (hcoef.smul_const w).sub hlim
    rw [zero_mul, zero_smul, zero_sub] at hlim2
    have hna : -a ∈ K := (isClosed hK).mem_of_tendsto hlim2
      (Eventually.of_forall fun k => hord (φ k))
    have ha0 : a = 0 := eq_zero_of_neg_mem hK (hCK (hcl haC)) hna
    rw [ha0, norm_zero] at hanorm
    linarith
  obtain ⟨R, hR0, hRle⟩ := hR
  have hbound : ∀ z ∈ C, w - z ∈ K → ‖f z‖ ≤ M * R + μ / 2 * ‖z‖ := by
    intro z hz hwz
    by_cases hzR : R ≤ ‖z‖
    · have := hRle z hz hwz hzR
      nlinarith [mul_nonneg hM0 hR0.le]
    · push Not at hzR
      have := hM z hz
      nlinarith [mul_le_mul_of_nonneg_left hzR.le hM0, norm_nonneg z, norm_nonneg (f z)]
  set Bd : ℝ := max 1 (2 * M * R / μ)
  have hBd1 : 1 ≤ Bd := le_max_left _ _
  have hBd2 : 2 * M * R / μ ≤ Bd := le_max_right _ _
  refine ⟨Bd, by linarith, fun n y hy hy1 => ?_⟩
  set z : ℕ → X := fun n => (μ ^ n)⁻¹ • f^[n] y with hzdef
  have hfz : ∀ n, f^[n] y = μ ^ n • z n := fun n => by
    simp only [z]; rw [smul_smul, mul_inv_cancel₀ (pow_pos hμ n).ne', one_smul]
  have hzrec : ∀ n, z (n + 1) = μ⁻¹ • f (z n) := fun n => by
    have hzC : z n ∈ C := smul_mem hC (inv_nonneg.mpr (pow_pos hμ n).le) (hfC.iterate n hy)
    have h1 : f^[n + 1] y = μ ^ n • f (z n) := by
      rw [Function.iterate_succ_apply', hfz n, hhom _ hzC _ (pow_pos hμ n).le]
    calc z (n + 1) = (μ ^ (n + 1))⁻¹ • f^[n + 1] y := rfl
      _ = μ⁻¹ • f (z n) := by
        rw [h1, smul_smul, pow_succ]
        congr 1
        field_simp
  have hind : ∀ n, z n ∈ C ∧ w - z n ∈ K ∧ ‖z n‖ ≤ Bd := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa [z] using hy, by simpa [z] using hT y hy1, by simp [z]; linarith⟩
    | succ n ih =>
      obtain ⟨hzC, hwz, hzn⟩ := ih
      rw [hzrec n]
      have hfzC : f (z n) ∈ C := hfC hzC
      refine ⟨smul_mem hC (inv_nonneg.mpr hμ.le) hfzC, ?_, ?_⟩
      · have h1 := hmono _ hzC _ hwC hwz
        have h2 : f w = μ • w := by simpa using hfw 1 zero_le_one
        rw [h2] at h1
        have := smul_mem hK (inv_nonneg.mpr hμ.le) h1
        rwa [smul_sub, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at this
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
        have h1 := hbound _ hzC hwz
        rw [inv_mul_le_iff₀ hμ]
        have h3 : M * R ≤ μ * Bd / 2 := by
          have := (div_le_iff₀ hμ).mp hBd2
          linarith
        nlinarith
  rw [hfz n, norm_smul, Real.norm_of_nonneg (pow_pos hμ n).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hind n).2.2 (pow_pos hμ n).le

/-- **The Bonsall cone spectral radius at an interior eigenvector**: `r̃_C(f) = μ`. -/
theorem bonsallConeSpectralRadius_eq_of_eigenvector (hK : IsCone K) (hC : IsCone C)
    (hCK : C ⊆ K) (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f)
    (hhom : ∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K)
    {xt : X} (hxt : xt ∈ C ∩ interior K) (hxt0 : xt ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (heig : f xt = μ • xt) :
    bonsallConeSpectralRadius C f = ENNReal.ofReal μ := by
  obtain ⟨Bd, hBd0, hBd⟩ := exists_iterate_norm_le hK hC hCK hfC hfc hhom hmono hxt hμ heig
  unfold bonsallConeSpectralRadius
  apply le_antisymm
  · -- upper bound
    have hev : ∀ᶠ n : ℕ in atTop,
        (⨆ x ∈ C, ⨆ (_ : ‖x‖ ≤ 1), ‖f^[n] x‖ₑ) ^ ((n : ℝ)⁻¹) ≤
          ENNReal.ofReal (Bd ^ ((n : ℝ)⁻¹) * μ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      have hsup : (⨆ x ∈ C, ⨆ (_ : ‖x‖ ≤ 1), ‖f^[n] x‖ₑ) ≤ ENNReal.ofReal (Bd * μ ^ n) := by
        refine iSup₂_le fun x hx => iSup_le fun hx1 => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hBd n x hx hx1)
      refine (ENNReal.rpow_le_rpow hsup (by positivity)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        Real.mul_rpow hBd0.le (by positivity), Real.pow_rpow_inv_natCast hμ.le hn0]
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Bd ^ ((n : ℝ)⁻¹) * μ)) atTop
        (𝓝 (ENNReal.ofReal μ)) := by
      have h1 : Tendsto (fun n : ℕ => Bd ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
        have hc : ContinuousAt (fun t : ℝ => Bd ^ t) 0 :=
          Real.continuousAt_const_rpow hBd0.ne'
        have := hc.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa [Function.comp_def] using this
      have h2 := (h1.mul_const μ)
      rw [one_mul] at h2
      exact (ENNReal.continuous_ofReal.tendsto μ).comp h2
    exact (limsup_le_limsup hev).trans htend.limsup_eq.le
  · -- lower bound
    have hn : 0 < ‖xt‖ := norm_pos_iff.mpr hxt0
    set y := ‖xt‖⁻¹ • xt
    have hyC : y ∈ C := smul_mem hC (inv_nonneg.mpr hn.le) hxt.1
    have hy1 : ‖y‖ = 1 := by
      simp only [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hiter : ∀ n : ℕ, f^[n] y = μ ^ n • y := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hhom y hyC _ (pow_pos hμ n).le]
        simp only [y]
        rw [hhom xt hxt.1 _ (inv_nonneg.mpr hn.le), heig]
        simp only [smul_smul]
        congr 1
        ring
    refine le_limsup_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : n ≠ 0 := by omega
    have hsup : ENNReal.ofReal (μ ^ n) ≤ (⨆ x ∈ C, ⨆ (_ : ‖x‖ ≤ 1), ‖f^[n] x‖ₑ) := by
      refine le_iSup₂_of_le y hyC (le_iSup_of_le hy1.le ?_)
      rw [← ofReal_norm, hiter n, norm_smul, hy1, mul_one,
        Real.norm_of_nonneg (pow_pos hμ n).le]
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow hsup (by positivity))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast hμ.le hn0]

end ReactionDiffusionLib.LamLou.AppC

end
