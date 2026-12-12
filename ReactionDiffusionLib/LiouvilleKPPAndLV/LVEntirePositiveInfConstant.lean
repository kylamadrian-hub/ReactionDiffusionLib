/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LiouvilleKPPAndLV.LVEntireCoopFormTranslates
public import ReactionDiffusionLib.LiouvilleKPPAndLV.LogisticBoundsEntire

/-!
# Entire Lotka–Volterra solutions with positive infima are constant

* `IsLVC21.le_one`: a bounded nonnegative `C^{2,1}` solution of the Lotka–Volterra system
  satisfies `u, v ≤ 1` (comparison with the logistic equation, `le_of_logistic_sub`).
* `eq_lvUStar_lvVStar_of_entire`: if moreover `0 < a < 1`, `inf u > 0`, and `inf v > 0` when
  `b < 1`, then `(u, v) ≡ (u⋆, v⋆)`.

For `b > 1` this is the Liouville-type result of Girardin–Lam (2019) and Liu–Liu–Lam (2020).
The proof covers both cases by the classical sup/inf iteration: with `m_u ≤ u ≤ M_u`,
`m_v ≤ v ≤ M_v`, the logistic bounds give `M_u ≤ 1 − a m_v`, `m_u ≥ 1 − a M_v`,
`M_v ≤ (1 − b m_u)₊`, `m_v ≥ 1 − b M_u`. For `b > 1` the second and third force `M_v = 0`
(since `a < 1 < b`), hence `m_u ≥ 1 = M_u`; for `b < 1` they give
`M_u − m_u ≤ ab (M_u − m_u)`, hence equality, and the constants solve `u = 1 − av`, `v = 1 − bu`.
-/

public section

namespace ReactionDiffusionLib.Liouville

open Set Filter Topology Comparison LV

/-- **Upper bounds** `u ≤ 1`, `v ≤ 1`. -/
theorem IsLVC21.le_one {d r a b c M : ℝ} {u v : ℝ × ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 < a) (hb0 : 0 < b) (h : IsLVC21 d r a b c u v) (hu0 : ∀ p, 0 ≤ u p)
    (hv0 : ∀ p, 0 ≤ v p) (huM : ∀ p, u p ≤ M) (hvM : ∀ p, v p ≤ M) :
    (∀ p, u p ≤ 1) ∧ ∀ p, v p ≤ 1 := by
  obtain ⟨ut, uy, uyy, vt, vy, vyy, hU, hV, heU, heV⟩ := h
  constructor
  · intro p
    have := le_of_logistic_sub (D := 1) (c := c) (ρ := 1) (θ := 1) one_pos one_pos hU huM hu0
      (fun q => by
        rw [one_mul, one_mul, heU q]
        nlinarith [mul_nonneg (hu0 q) (hv0 q)]) p
    simpa using this
  · intro p
    have := le_of_logistic_sub (D := d) (c := c) (ρ := r) (θ := 1) hd hr hV hvM hv0
      (fun q => by
        rw [heV q]
        nlinarith [mul_nonneg (mul_nonneg hr.le (hv0 q)) (hu0 q)]) p
    simpa using this

/-- **Liouville theorem** for the Lotka–Volterra system: a bounded nonnegative entire
solution with `inf u > 0` (and `inf v > 0` if `b < 1`) is the
constant `(u⋆, v⋆)`. -/
theorem eq_lvUStar_lvVStar_of_entire {d r a b c M : ℝ} {u v : ℝ × ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b ≠ 1) (h : IsLVC21 d r a b c u v)
    (hu0 : ∀ p, 0 ≤ u p) (hv0 : ∀ p, 0 ≤ v p) (huM : ∀ p, u p ≤ M) (hvM : ∀ p, v p ≤ M)
    (hku : ∃ k, 0 < k ∧ ∀ p, k ≤ u p) (hkv : b < 1 → ∃ k, 0 < k ∧ ∀ p, k ≤ v p) :
    ∀ p, u p = lvUStar a b ∧ v p = lvVStar a b := by
  obtain ⟨hu1, hv1⟩ := IsLVC21.le_one hd hr ha0 hb0 h hu0 hv0 huM hvM
  obtain ⟨ut, uy, uyy, vt, vy, vyy, hU, hV, heU, heV⟩ := h
  obtain ⟨k, hk, hku⟩ := hku
  have hbu : BddAbove (range u) := ⟨1, by rintro _ ⟨p, rfl⟩; exact hu1 p⟩
  have hbv : BddAbove (range v) := ⟨1, by rintro _ ⟨p, rfl⟩; exact hv1 p⟩
  have hbu' : BddBelow (range u) := ⟨0, by rintro _ ⟨p, rfl⟩; exact hu0 p⟩
  have hbv' : BddBelow (range v) := ⟨0, by rintro _ ⟨p, rfl⟩; exact hv0 p⟩
  set Mu := ⨆ p, u p
  set Mv := ⨆ p, v p
  set mu := ⨅ p, u p
  set mv := ⨅ p, v p
  have hMu : ∀ p, u p ≤ Mu := fun p => le_ciSup hbu p
  have hMv : ∀ p, v p ≤ Mv := fun p => le_ciSup hbv p
  have hmu : ∀ p, mu ≤ u p := fun p => ciInf_le hbu' p
  have hmv : ∀ p, mv ≤ v p := fun p => ciInf_le hbv' p
  have hkmu : k ≤ mu := le_ciInf hku
  have hMu1 : Mu ≤ 1 := ciSup_le hu1
  have hMv1 : Mv ≤ 1 := ciSup_le hv1
  have hmv0 : 0 ≤ mv := le_ciInf hv0
  have hMv0 : 0 ≤ Mv := (hv0 0).trans (hMv 0)
  have hmuMu : mu ≤ Mu := (hmu 0).trans (hMu 0)
  have hmvMv : mv ≤ Mv := (hmv 0).trans (hMv 0)
  -- the four logistic bounds
  have hA : Mu ≤ max (1 - a * mv) 0 := ciSup_le fun p =>
    le_of_logistic_sub (D := 1) (c := c) (ρ := 1) (θ := 1 - a * mv) one_pos one_pos hU hu1 hu0
      (fun q => by
        rw [one_mul, one_mul, heU q]
        nlinarith [mul_nonneg (hu0 q) (sub_nonneg.2 (hmv q))]) p
  have hB : 1 - a * Mv ≤ mu := le_ciInf fun p =>
    ge_of_logistic_super (D := 1) (c := c) (ρ := 1) (θ := 1 - a * Mv) one_pos one_pos hk hU hku
      (fun q => by
        rw [one_mul, one_mul, heU q]
        nlinarith [mul_nonneg (hu0 q) (sub_nonneg.2 (hMv q))]) p
  have hC : Mv ≤ max (1 - b * mu) 0 := ciSup_le fun p =>
    le_of_logistic_sub (D := d) (c := c) (ρ := r) (θ := 1 - b * mu) hd hr hV hv1 hv0
      (fun q => by
        rw [heV q]
        nlinarith [mul_nonneg (mul_nonneg hr.le (hv0 q)) (sub_nonneg.2 (hmu q))]) p
  rcases lt_or_gt_of_ne hb1 with hb | hb
  · -- coexistence case `b < 1`
    obtain ⟨k', hk', hkv⟩ := hkv hb
    have hD : 1 - b * Mu ≤ mv := le_ciInf fun p =>
      ge_of_logistic_super (D := d) (c := c) (ρ := r) (θ := 1 - b * Mu) hd hr hk' hV hkv
        (fun q => by
          rw [heV q]
          nlinarith [mul_nonneg (mul_nonneg hr.le (hv0 q)) (sub_nonneg.2 (hMu q))]) p
    have hmv1 : mv ≤ 1 := hmvMv.trans hMv1
    have hmu1 : mu ≤ 1 := hmuMu.trans hMu1
    rw [max_eq_left (by nlinarith)] at hA
    rw [max_eq_left (by nlinarith)] at hC
    have hab : a * b < 1 := by nlinarith
    have h1 : Mu - mu ≤ a * (Mv - mv) := by linarith
    have h2 : Mv - mv ≤ b * (Mu - mu) := by linarith
    have h3 : Mu - mu ≤ a * b * (Mu - mu) := by nlinarith
    have h4 : Mu = mu := by nlinarith
    have h5 : Mv = mv := by nlinarith
    have hus : Mu = lvUStar a b := by
      have hne : 1 - a * b ≠ 0 := by linarith
      simp only [lvUStar, not_le.2 hb, ite_false]
      rw [eq_div_iff hne]
      nlinarith
    have hvs : Mv = lvVStar a b := by
      have hne : 1 - a * b ≠ 0 := by linarith
      simp only [lvVStar, not_le.2 hb, ite_false]
      rw [eq_div_iff hne]
      nlinarith
    exact fun p => ⟨le_antisymm (hus ▸ hMu p) (hus ▸ h4 ▸ hmu p),
      le_antisymm (hvs ▸ hMv p) (hvs ▸ h5 ▸ hmv p)⟩
  · -- strong competition `b > 1`
    obtain ⟨hus, hvs⟩ := lvUStar_lvVStar_of_one_lt (a := a) hb
    have hMv00 : Mv ≤ 0 := by
      rcases le_total (1 - b * mu) 0 with h0 | h0
      · rwa [max_eq_right h0] at hC
      · rw [max_eq_left h0] at hC
        by_contra hpos
        push Not at hpos
        nlinarith [mul_nonneg hpos.le (sub_nonneg.2 hMv1), mul_pos ha0 hb0]
    have hMv' : Mv = 0 := le_antisymm hMv00 hMv0
    intro p
    rw [hus, hvs]
    refine ⟨le_antisymm (hu1 p) ?_, le_antisymm ((hMv p).trans hMv00) (hv0 p)⟩
    have := hmu p
    rw [hMv', mul_zero, sub_zero] at hB
    linarith

end ReactionDiffusionLib.Liouville
