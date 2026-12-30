/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Competition.Internal.Cauchy.Mild2
public import ReactionDiffusionLib.Competition.Internal.Cauchy.InitialTrace
public import ReactionDiffusionLib.Competition.Internal.Regularity.System2
public import ReactionDiffusionLib.Competition.Internal.Regularity.ClassicalOfC21

/-!
# Existence of bounded classical solutions of the two-species competition system on `ℝ`

For `d > 0`, `r, a, b ≥ 0` and continuous data `0 ≤ u₀, v₀ ≤ K`, the system
`u_t − u_xx = u(1 − u − av)`, `v_t − d v_xx = rv(1 − v − bu)` has a bounded classical solution
in the sense of `ReactionDiffusionLib.Competition.IsLVClassicalSolution`, with values in
`[0, max K 1]`.

* `continuousOn_of_isLVMild`: a mild solution is continuous on `(0, ∞) × ℝ`;
* `exists_lvClassical₂`: the mild solution of `Cauchy.exists_isLVMild` is of class `C^{2,1}` for
  `t > 0` (`Regularity.lv_classical`), is continuous up to `t = 0`
  (`Cauchy.continuousOn_initialExtend`), and extended by the data for `t ≤ 0` it is a classical
  solution; it agrees for `t > 0` with a solution in the class `IsLVMild`;
* `exists_isLVClassicalSolution`: the case `K = 1`.
-/

public section

open ReactionDiffusionLib.Cauchy ReactionDiffusionLib.Comparison ReactionDiffusionLib.Competition

namespace ReactionDiffusionLib.Competition.Internal

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy
  ReactionDiffusionLib.Competition.Internal.Regularity

/-- A mild solution with bounded measurable data is continuous on `(0, ∞) × ℝ`. -/
theorem continuousOn_of_isLVMild {d r a b K : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} (hd : 0 < d)
    (hsol : IsLVMild d r a b u₀ v₀ u v) (hu₀m : Measurable u₀) (hv₀m : Measurable v₀)
    (hu₀ : ∀ x, |u₀ x| ≤ K) (hv₀ : ∀ x, |v₀ x| ≤ K) :
    ContinuousOn u (Ioi 0 ×ˢ univ) ∧ ContinuousOn v (Ioi 0 ×ˢ univ) := by
  have key : ∀ f : ℝ × ℝ → ℝ, (∀ B, ContinuousOn f (Ioo 0 B ×ˢ univ)) →
      ContinuousOn f (Ioi 0 ×ˢ univ) := by
    rintro f h ⟨t, x⟩ ⟨ht, -⟩
    exact ((h (t + 1)).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨ht, lt_add_one t⟩, mem_univ _⟩)).continuousWithinAt
  obtain ⟨N, hN⟩ := lv_mild_u hsol hu₀m hu₀
  obtain ⟨N', hN'⟩ := lv_mild_v hd hsol hv₀m hv₀
  refine ⟨key u fun B => (hN B).continuousOn, ?_⟩
  have hs : 0 < √d := Real.sqrt_pos.2 hd
  have hvs := key _ fun B => (hN' B).continuousOn
  have hcomp := hvs.comp (f := fun p : ℝ × ℝ => (p.1, (√d)⁻¹ * p.2)) (s := Ioi 0 ×ˢ univ)
    (by fun_prop) (fun p hp => ⟨hp.1, mem_univ _⟩)
  refine hcomp.congr fun p _ => ?_
  simp only [Function.comp_apply, lvScale]
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

/-- **Existence of a bounded classical solution** of the two-species competition system for
continuous data with values in `[0, K]`: the solution takes values in `[0, max K 1]` and agrees
for `t > 0` with a mild solution. -/
theorem exists_lvClassical₂ {d r a b K : ℝ} {u₀ v₀ : ℝ → ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu₀ : Continuous u₀) (hv₀ : Continuous v₀)
    (hu₀0 : ∀ x, 0 ≤ u₀ x) (hu₀K : ∀ x, u₀ x ≤ K) (hv₀0 : ∀ x, 0 ≤ v₀ x)
    (hv₀K : ∀ x, v₀ x ≤ K) :
    ∃ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution d r a b u₀ v₀ u v ∧
      (∀ t, 0 ≤ t → ∀ x, u t x ∈ Icc 0 (max K 1) ∧ v t x ∈ Icc 0 (max K 1)) ∧
      ∃ U V : ℝ × ℝ → ℝ, IsLVMild d r a b u₀ v₀ U V ∧
        ∀ t, 0 < t → ∀ x, u t x = U (t, x) ∧ v t x = V (t, x) := by
  obtain ⟨U, V, hsol, hUV⟩ :=
    exists_isLVMild hd hr ha hb hu₀.measurable hv₀.measurable hu₀0 hu₀K hv₀0 hv₀K
  have hu₀a : ∀ x, |u₀ x| ≤ K := fun x => abs_le.2 ⟨by linarith [hu₀0 x, hu₀K x], hu₀K x⟩
  have hv₀a : ∀ x, |v₀ x| ≤ K := fun x => abs_le.2 ⟨by linarith [hv₀0 x, hv₀K x], hv₀K x⟩
  obtain ⟨ut, ux, uxx, vt, vx, vxx, hCu, hCv, heq⟩ :=
    lv_classical hd hsol hu₀.measurable hv₀.measurable hu₀a hv₀a
  obtain ⟨hcU, hcV⟩ :=
    continuousOn_of_isLVMild hd hsol hu₀.measurable hv₀.measurable hu₀a hv₀a
  obtain ⟨-, -, hnn, -, hDu, hDv⟩ := id hsol
  set R := max K 1 with hRdef
  have hKR : K ≤ R := le_max_left _ _
  have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  have hFu : ∀ t z, 0 < t → |U (t, z) * (1 - U (t, z) - a * V (t, z))| ≤ R * (1 + R + a * R) := by
    intro t z ht
    obtain ⟨hU0, hV0⟩ := hnn t z ht
    obtain ⟨hU1, hV1⟩ := hUV t z ht
    have haV : a * V (t, z) ≤ a * R := mul_le_mul_of_nonneg_left hV1 ha
    have haV0 : 0 ≤ a * V (t, z) := mul_nonneg ha hV0
    rw [abs_mul, abs_of_nonneg hU0]
    exact mul_le_mul hU1 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hR
  have hFv : ∀ t z, 0 < t →
      |r * V (t, z) * (1 - b * U (t, z) - V (t, z))| ≤ r * R * (1 + b * R + R) := by
    intro t z ht
    obtain ⟨hU0, hV0⟩ := hnn t z ht
    obtain ⟨hU1, hV1⟩ := hUV t z ht
    have hbU : b * U (t, z) ≤ b * R := mul_le_mul_of_nonneg_left hU1 hb
    have hbU0 : 0 ≤ b * U (t, z) := mul_nonneg hb hU0
    rw [abs_mul, abs_of_nonneg (mul_nonneg hr hV0)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hV1 hr) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (mul_nonneg hr hR)
  have hcu := continuousOn_initialExtend (δ := 1) one_pos
    (F := fun q => U q * (1 - U q - a * V q)) hu₀ hu₀a hFu hcU
    (fun t x ht => by simpa only [one_mul] using hDu t x ht)
  have hcv := continuousOn_initialExtend hd
    (F := fun q => r * V q * (1 - b * U q - V q)) hv₀ hv₀a hFv hcV hDv
  set u : ℝ → ℝ → ℝ := fun t x => if t ≤ 0 then u₀ x else U (t, x) with hu
  set v : ℝ → ℝ → ℝ := fun t x => if t ≤ 0 then v₀ x else V (t, x) with hv
  have huU : ∀ t, 0 < t → ∀ x, u t x = U (t, x) := fun t ht x => by
    simp only [hu, not_le.2 ht, ↓reduceIte]
  have hvV : ∀ t, 0 < t → ∀ x, v t x = V (t, x) := fun t ht x => by
    simp only [hv, not_le.2 ht, ↓reduceIte]
  have hu0 : ∀ x, u 0 x = u₀ x := fun x => by simp only [hu, le_refl, ↓reduceIte]
  have hv0 : ∀ x, v 0 x = v₀ x := fun x => by simp only [hv, le_refl, ↓reduceIte]
  obtain ⟨hC12u, hdu⟩ := isC12On_of_hasC21 hCu hcU huU
  obtain ⟨hC12v, hdv⟩ := isC12On_of_hasC21 hCv hcV hvV
  have hrange : ∀ t, 0 ≤ t → ∀ x, u t x ∈ Icc 0 R ∧ v t x ∈ Icc 0 R := by
    intro t ht x
    rcases ht.eq_or_lt with rfl | ht
    · rw [hu0, hv0]
      exact ⟨⟨hu₀0 x, (hu₀K x).trans hKR⟩, hv₀0 x, (hv₀K x).trans hKR⟩
    · rw [huU t ht, hvV t ht]
      exact ⟨⟨(hnn t x ht).1, (hUV t x ht).1⟩, (hnn t x ht).2, (hUV t x ht).2⟩
  refine ⟨u, v, ⟨hcu, hcv, hC12u, hC12v, ⟨R, fun t ht x => ?_⟩, fun x => ⟨hu0 x, hv0 x⟩,
    fun t ht x => ?_⟩, hrange, U, V, hsol, fun t ht x => ⟨huU t ht x, hvV t ht x⟩⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hrange t ht x
    exact ⟨by rwa [abs_of_nonneg h1], by rwa [abs_of_nonneg h3]⟩
  · rw [(hdu t ht x).1, (hdu t ht x).2, (hdv t ht x).1, (hdv t ht x).2, huU t ht, hvV t ht,
      (heq (t, x) ht).1, (heq (t, x) ht).2]
    exact ⟨by ring, by ring⟩

/-- **Existence for the competition system** with continuous `[0,1]`-valued data, `d > 0`,
`r, a, b ≥ 0`: a bounded classical solution exists, and it takes values in `[0,1]`. -/
theorem exists_isLVClassicalSolution {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu₀ : Continuous u₀) (hv₀ : Continuous v₀)
    (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution d r a b u₀ v₀ u v ∧
      ∀ t, 0 ≤ t → ∀ x, u t x ∈ Set.Icc (0 : ℝ) 1 ∧ v t x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨u, v, hsol, hrange, -⟩ := exists_lvClassical₂ (K := 1) hd hr ha hb hu₀ hv₀
    (fun x => (hu₀I x).1) (fun x => (hu₀I x).2) (fun x => (hv₀I x).1) (fun x => (hv₀I x).2)
  rw [max_self] at hrange
  exact ⟨u, v, hsol, hrange⟩

end ReactionDiffusionLib.Competition.Internal

end
