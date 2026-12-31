/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppC.BonsallRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The inhomogeneous equation `λx − f(x) = h` below the Bonsall radius (Lam–Lou, Lemma B.4.8)

Lam–Lou, Lemma B.4.8: under the assumption of Corollary B.4.5, if `0 ≤ λ ≤ r̃_K(f)` and
`h ∈ K \ {0}`, then (B.12) `λx − f(x) = h` has no solution in `K`.

This file proves the case `λ < r̃_K(f)`, which is the case used in the proof of Lemma E.1.5
(there `λ = 1 < r̃_{C_i}(f_i)`). The route differs from the book's: instead of comparing with
the principal eigenvector of Corollary B.4.5, a nonzero `x ∈ K` with `λx − f(x) ∈ K` is shown to
lie in `Int K`, and an interior subeigenvector bounds the orbits, `‖fⁿ(y)‖ ≤ B λⁿ` on the unit
ball of `K`, whence `r̃_K(f) ≤ λ` (the argument of `AppC.exists_iterate_norm_le`, with the
eigenvalue equation weakened to an inequality). Neither continuity of `f` nor completeness of the
space is used. The case `λ = r̃_K(f)` is not treated here.

## Main results

* `ReactionDiffusionLib.LamLou.IndexE15.bonsallConeSpectralRadius_le_of_sub_mem`: an interior
  `x̃` with `f(x̃) ≤_K μ x̃` gives `r̃_C(f) ≤ μ`.
* `ReactionDiffusionLib.LamLou.IndexE15.bonsallConeSpectralRadius_le_of_smul_sub_mem`: for a
  strongly monotone `f`, a nonzero `x ∈ C` with `λx − f(x) ∈ C` gives `r̃_C(f) ≤ λ`.
* `ReactionDiffusionLib.LamLou.IndexE15.smul_sub_map_ne_of_lt`: Lemma B.4.8 for `λ < r̃_C(f)`.
* `ReactionDiffusionLib.LamLou.IndexE15.exists_mem_ne_zero_of_one_lt`: `r̃_C(f) > 1` forces
  `C ≠ {0}`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix B, Definition B.2.5, Corollary B.4.5 and Lemma B.4.8.
-/

public section

namespace ReactionDiffusionLib.LamLou.IndexE15

open Set Filter Topology Metric
open ReactionDiffusionLib.LamLou.AppC

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K C : Set X} {f : X → X}

/-- The uniform orbit bound `‖fⁿ(y)‖ ≤ B μⁿ` for `y ∈ C`, `‖y‖ ≤ 1`, from an interior
subeigenvector `f(x̃) ≤_K μ x̃`. -/
theorem exists_iterate_norm_le_of_sub_mem (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f)
    (hhom : ∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K)
    {xt : X} (hxt : xt ∈ C ∩ interior K) {μ : ℝ} (hμ : 0 < μ) (hsub : μ • xt - f xt ∈ K) :
    ∃ Bd : ℝ, 0 < Bd ∧ ∀ n : ℕ, ∀ y ∈ C, ‖y‖ ≤ 1 → ‖f^[n] y‖ ≤ Bd * μ ^ n := by
  obtain ⟨T, hT0, hT⟩ := exists_smul_sub_mem_of_norm_le_one hK hxt.2
  set w := T • xt with hw
  have hwC : w ∈ C := smul_mem hC hT0.le hxt.1
  have hfw : ∀ c : ℝ, 0 ≤ c → (c * μ) • w - f (c • w) ∈ K := by
    intro c hc
    have h1 : (c * μ) • w - f (c • w) = (c * T) • (μ • xt - f xt) := by
      rw [hhom w hwC c hc, hw, hhom xt hxt.1 T hT0.le, smul_sub, smul_smul, smul_smul,
        smul_smul]
      congr 2
      ring
    rw [h1]
    exact smul_mem hK (by positivity) hsub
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
      have h3 := add_mem hK (hfw _ (inv_nonneg.mpr (hzpos k).le)) h2
      rwa [sub_add_sub_cancel] at h3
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
  have hfw1 : μ • w - f w ∈ K := by simpa using hfw 1 zero_le_one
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
      · have h1 := add_mem hK hfw1 (hmono _ hzC _ hwC hwz)
        rw [sub_add_sub_cancel] at h1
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

/-- An interior subeigenvector bounds the Bonsall cone spectral radius: if `x̃ ∈ C ∩ Int K`,
`μ > 0` and `f(x̃) ≤_K μ x̃`, then `r̃_C(f) ≤ μ`. -/
theorem bonsallConeSpectralRadius_le_of_sub_mem (hK : IsCone K) (hC : IsCone C)
    (hCK : C ⊆ K) (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f)
    (hhom : ∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x)
    (hmono : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K)
    {xt : X} (hxt : xt ∈ C ∩ interior K) {μ : ℝ} (hμ : 0 < μ) (hsub : μ • xt - f xt ∈ K) :
    bonsallConeSpectralRadius C f ≤ ENNReal.ofReal μ := by
  obtain ⟨Bd, hBd0, hBd⟩ :=
    exists_iterate_norm_le_of_sub_mem hK hC hCK hfC hfc hhom hmono hxt hμ hsub
  unfold bonsallConeSpectralRadius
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

/-- A strongly monotone map is monotone. -/
theorem sub_mem_of_strongMono (hC : IsCone C)
    (hsm : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ C \ {0} → f y - f x ∈ interior C) :
    ∀ x ∈ C, ∀ y ∈ C, y - x ∈ C → f y - f x ∈ C := by
  intro x hx y hy hxy
  by_cases h : y - x = 0
  · rw [sub_eq_zero.1 h, sub_self]
    exact zero_mem hC
  · exact interior_subset (hsm x hx y hy ⟨hxy, h⟩)

/-- A compact, positively homogeneous, strongly monotone `f` with a nonzero `x ∈ C` such that
`f(x) ≤_C λ x` (`λ ≥ 0`) has `r̃_C(f) ≤ λ`. (Such an `x` lies in `Int C`, and `λ > 0`.) -/
theorem bonsallConeSpectralRadius_le_of_smul_sub_mem (hC : IsCone C) (hfC : MapsTo f C C)
    (hfc : IsCompactMapOn C f) (hhom : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → f (t • x) = t • f x)
    (hsm : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ C \ {0} → f y - f x ∈ interior C)
    {lam : ℝ} (hlam : 0 ≤ lam) {x : X} (hx : x ∈ C) (hx0 : x ≠ 0) (hsub : lam • x - f x ∈ C) :
    bonsallConeSpectralRadius C f ≤ ENNReal.ofReal lam := by
  have hf0 : f 0 = 0 := by simpa using hhom 0 (zero_mem hC) 0 le_rfl
  have hfx : f x ∈ interior C := by
    simpa [hf0] using hsm 0 (zero_mem hC) x hx ⟨by simpa using hx, by simpa using hx0⟩
  have hlx : lam • x ∈ interior C := by
    simpa using add_mem_interior hC hsub hfx
  have hlam0 : 0 < lam := by
    refine lt_of_le_of_ne hlam fun h => ?_
    rw [← h, zero_smul] at hlx
    exact zero_notMem_interior hC hx0 hlx
  have hxint : x ∈ interior C := by
    have := smul_mem_interior hC (inv_pos.2 hlam0) hlx
    rwa [smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul] at this
  exact bonsallConeSpectralRadius_le_of_sub_mem hC hC subset_rfl hfC hfc hhom
    (sub_mem_of_strongMono hC hsm) ⟨hx, hxint⟩ hlam0 hsub

/-- **Lam–Lou, Lemma B.4.8, case `λ < r̃_C(f)`**: for a compact, positively homogeneous,
strongly monotone `f : C → C`, `0 ≤ λ` with `λ < r̃_C(f)` and `h ∈ C \ {0}`, the equation
`λx − f(x) = h` has no solution `x ∈ C`. -/
theorem smul_sub_map_ne_of_lt (hC : IsCone C) (hfC : MapsTo f C C)
    (hfc : IsCompactMapOn C f) (hhom : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → f (t • x) = t • f x)
    (hsm : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ C \ {0} → f y - f x ∈ interior C)
    {lam : ℝ} (hlam : 0 ≤ lam) (hr : ENNReal.ofReal lam < bonsallConeSpectralRadius C f)
    {h : X} (hh : h ∈ C \ {0}) {x : X} (hx : x ∈ C) : lam • x - f x ≠ h := by
  intro heq
  by_cases hx0 : x = 0
  · have hf0 : f 0 = 0 := by simpa using hhom 0 (zero_mem hC) 0 le_rfl
    rw [hx0, hf0, smul_zero, sub_zero] at heq
    exact hh.2 heq.symm
  · have := bonsallConeSpectralRadius_le_of_smul_sub_mem hC hfC hfc hhom hsm hlam hx hx0
      (heq ▸ hh.1)
    exact absurd hr (not_lt.2 this)

omit [NormedSpace ℝ X] in
/-- `r̃_C(f) > 1` (in fact `> 0`) forces a nonzero element of `C` when `f` maps `C` into `C`. -/
theorem exists_mem_ne_zero_of_one_lt (hfC : MapsTo f C C)
    (hr : 1 < bonsallConeSpectralRadius C f) : ∃ e ∈ C, e ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hev : ∀ᶠ n : ℕ in atTop,
      (⨆ x ∈ C, ⨆ (_ : ‖x‖ ≤ 1), ‖f^[n] x‖ₑ) ^ ((n : ℝ)⁻¹) = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsup : (⨆ x ∈ C, ⨆ (_ : ‖x‖ ≤ 1), ‖f^[n] x‖ₑ) = 0 := by
      refine le_antisymm (iSup₂_le fun x hx => iSup_le fun _ => ?_) bot_le
      rw [hcon _ (hfC.iterate n hx), eNorm_zero]
    rw [hsup]
    exact ENNReal.zero_rpow_of_pos (by positivity)
  have h0 : bonsallConeSpectralRadius C f = 0 := by
    unfold bonsallConeSpectralRadius
    rw [limsup_congr hev, limsup_const]
  rw [h0] at hr
  exact absurd hr (not_lt.2 bot_le)

end ReactionDiffusionLib.LamLou.IndexE15

end
