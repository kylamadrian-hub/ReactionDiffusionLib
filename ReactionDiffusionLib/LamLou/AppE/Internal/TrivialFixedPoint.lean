/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppC.BonsallRadius
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The trivial fixed point `E₀` is isolated under (H2) (support for Lam–Lou, Lemma E.1.5)

Let `S` be continuous on a set `C` invariant under nonnegative scalings, and let `F` be
positively homogeneous of degree one on `C` with `‖S(x) − F(x)‖ / ‖x‖ → 0` as `x → 0` in
`C \ {0}` (the form of hypothesis (H2) of Lam–Lou, Section E.1, with
`F(x₁, x₂) = (f₁(x₁), f₂(x₂))`). Then:

* `S(0) = 0`;
* `F` is continuous on `C`: it is the locally uniform limit of `x ↦ t⁻¹ S(t x)` as `t → 0+`
  (Lam–Lou do not assume continuity of `f_i`; it follows from (H2) and continuity of `S`);
* if moreover `C = C₁ × C₂` and each `f_i` is compact, strongly monotone with respect to `C_i`
  and has Bonsall cone spectral radius `r̃_{C_i}(f_i) > 1`, then `0` is the only fixed point
  of `S` in `C` near `0`. This is the first assertion of Lemma E.1.5: a sequence of nonzero fixed
  points `x_n → 0` gives, after normalisation and extraction, a fixed point `w = F(w)` of norm
  one; a nonzero component `w_i ∈ C_i` would be a fixed point of `f_i` in `Int C_i`, so that
  `r̃_{C_i}(f_i) = 1` (`AppC.bonsallConeSpectralRadius_eq_of_eigenvector`).

## Main results

* `ReactionDiffusionLib.LamLou.AppE.map_zero_of_tendsto`
* `ReactionDiffusionLib.LamLou.AppE.continuousWithinAt_of_tendsto`
* `ReactionDiffusionLib.LamLou.AppE.exists_forall_fixed_eq_zero`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, hypothesis (H2) and Lemma E.1.5; Appendix B, Definition B.2.5.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology Metric

section General

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X} {S F : X → X}

/-- Under (H2), `S(0) = 0`. -/
theorem map_zero_of_tendsto (h0C : (0 : X) ∈ C) (hCsmul : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hhom : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → F (t • x) = t • F x)
    (hL : Tendsto (fun x => ‖S x - F x‖ / ‖x‖) (𝓝[C \ {0}] 0) (𝓝 0)) :
    S 0 = 0 := by
  by_cases h : ∃ c ∈ C, c ≠ 0
  · obtain ⟨c, hc, hc0⟩ := h
    have hlin : ∀ v : X, Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      intro v
      have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hgmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t • c ∈ C \ {0} := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact ⟨hCsmul c hc t ht.le, smul_ne_zero ht.ne' hc0⟩
    have hg : Tendsto (fun t : ℝ => t • c) (𝓝[>] 0) (𝓝[C \ {0}] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hlin c, hgmem⟩
    have hn : Tendsto (fun t : ℝ => ‖t • c‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hlin c).norm
    have h2 : Tendsto (fun t : ℝ => ‖S (t • c) - F (t • c)‖) (𝓝[>] 0) (𝓝 0) := by
      have := (hL.comp hg).mul hn
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [hgmem] with t ht
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 ht.2)
    have h3 : Tendsto (fun t : ℝ => F (t • c)) (𝓝[>] 0) (𝓝 0) := by
      refine (hlin (F c)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (hhom c hc t ht.le).symm
    have h4 : Tendsto (fun t : ℝ => S (t • c)) (𝓝[>] 0) (𝓝 0) := by
      have h2' : Tendsto (fun t : ℝ => S (t • c) - F (t • c)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 h2
      simpa using h2'.add h3
    have h5 : Tendsto (fun t : ℝ => S (t • c)) (𝓝[>] 0) (𝓝 (S 0)) :=
      (hScont 0 h0C).tendsto.comp (hg.mono_right (nhdsWithin_mono _ sdiff_subset))
    exact tendsto_nhds_unique h5 h4
  · push Not at h
    exact h _ (hSC h0C)

omit [NormedSpace ℝ X] in
/-- Under (H2), `‖S(x) − F(x)‖ ≤ ε ‖x‖` for `x ∈ C` small. -/
theorem exists_norm_sub_le (hS0 : S 0 = 0) (hF0 : F 0 = 0)
    (hL : Tendsto (fun x => ‖S x - F x‖ / ‖x‖) (𝓝[C \ {0}] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x ∈ C, ‖x‖ < ρ → ‖S x - F x‖ ≤ ε * ‖x‖ := by
  obtain ⟨ρ, hρ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hL ε hε
  refine ⟨ρ, hρ, fun x hx hxρ => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp [hS0, hF0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 := h ⟨hx, hx0⟩ (by simpa using hxρ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hpos] at h1
    linarith

/-- Under (H2), `F` is continuous on `C`: it is the locally uniform limit of `t⁻¹ S(t x)`. -/
theorem continuousWithinAt_of_tendsto (hCsmul : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hScont : ContinuousOn S C) (hhom : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → F (t • x) = t • F x)
    (hS0 : S 0 = 0) (hF0 : F 0 = 0)
    (hL : Tendsto (fun x => ‖S x - F x‖ / ‖x‖) (𝓝[C \ {0}] 0) (𝓝 0)) {a : X} (ha : a ∈ C) :
    ContinuousWithinAt F C a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hR0 : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨ρ, hρ, hest⟩ := exists_norm_sub_le hS0 hF0 hL (ε := ε / (4 * (‖a‖ + 1)))
    (by positivity)
  set R : ℝ := ‖a‖ + 1 with hR
  set t : ℝ := ρ / (2 * R) with ht
  have ht0 : 0 < t := by positivity
  have happrox : ∀ x ∈ C, ‖x‖ ≤ R → ‖t⁻¹ • S (t • x) - F x‖ ≤ ε / 4 := by
    intro x hx hxR
    have htR : t * R = ρ / 2 := by
      rw [ht]
      field_simp
    have htx : ‖t • x‖ < ρ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have : t * ‖x‖ ≤ t * R := mul_le_mul_of_nonneg_left hxR ht0.le
      linarith
    have h1 := hest (t • x) (hCsmul x hx t ht0.le) htx
    rw [hhom x hx t ht0.le, norm_smul, Real.norm_of_nonneg ht0.le] at h1
    have h2 : t⁻¹ • S (t • x) - F x = t⁻¹ • (S (t • x) - t • F x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    rw [h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    calc t⁻¹ * ‖S (t • x) - t • F x‖ ≤ t⁻¹ * (ε / (4 * R) * (t * ‖x‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht0.le)
      _ = ε / (4 * R) * ‖x‖ := by field_simp
      _ ≤ ε / (4 * R) * R := mul_le_mul_of_nonneg_left hxR (by positivity)
      _ = ε / 4 := by field_simp
  have hg : ContinuousWithinAt (fun x => t⁻¹ • S (t • x)) C a := by
    have h1 : ContinuousWithinAt (fun x : X => t • x) C a :=
      (continuous_const_smul t).continuousWithinAt
    have h2 : ContinuousWithinAt S C (t • a) := hScont _ (hCsmul a ha t ht0.le)
    exact (h2.comp h1 (fun x hx => hCsmul x hx t ht0.le)).const_smul t⁻¹
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 hg (ε / 4) (by positivity)
  refine ⟨min δ 1, by positivity, fun {x} hx hxa => ?_⟩
  have hxR : ‖x‖ ≤ R := by
    have h1 : ‖x - a‖ < 1 := by
      rw [← dist_eq_norm]
      exact lt_of_lt_of_le hxa (min_le_right _ _)
    have h2 := norm_sub_norm_le x a
    linarith
  have h1 := happrox x hx hxR
  have h2 := happrox a ha (by linarith)
  have h3 := hδg hx (lt_of_lt_of_le hxa (min_le_left _ _))
  rw [dist_eq_norm] at h3 ⊢
  rw [norm_sub_rev] at h1
  calc ‖F x - F a‖ = ‖(F x - t⁻¹ • S (t • x)) + (t⁻¹ • S (t • x) - t⁻¹ • S (t • a)) +
        (t⁻¹ • S (t • a) - F a)‖ := by congr 1; abel
    _ ≤ ‖F x - t⁻¹ • S (t • x)‖ + ‖t⁻¹ • S (t • x) - t⁻¹ • S (t • a)‖ +
        ‖t⁻¹ • S (t • a) - F a‖ := norm_add₃_le
    _ < ε := by linarith

/-- A compact, positively homogeneous, strongly monotone map `f` with `r̃_C(f) > 1` has no fixed
point in `C \ {0}` (a fixed point would be an interior eigenvector for the eigenvalue `1`). -/
theorem map_ne_of_one_lt_bonsallConeSpectralRadius {f : X → X} (hC : IsCone C)
    (hfC : MapsTo f C C) (hfc : IsCompactMapOn C f)
    (hhom : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → f (t • x) = t • f x)
    (hsm : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ C \ {0} → f y - f x ∈ interior C)
    (hr : 1 < bonsallConeSpectralRadius C f) {p : X} (hp : p ∈ C) (hp0 : p ≠ 0) :
    f p ≠ p := by
  intro hfp
  have hf0 : f 0 = 0 := by simpa using hhom 0 (AppC.zero_mem hC) 0 le_rfl
  have hpint : p ∈ interior C := by
    have := hsm 0 (AppC.zero_mem hC) p hp ⟨by simpa using hp, by simpa using hp0⟩
    simpa [hf0, hfp] using this
  have hmono : ∀ x ∈ C, ∀ y ∈ C, y - x ∈ C → f y - f x ∈ C := by
    intro x hx y hy hxy
    by_cases h : y - x = 0
    · rw [sub_eq_zero.1 h, sub_self]
      exact AppC.zero_mem hC
    · exact interior_subset (hsm x hx y hy ⟨hxy, h⟩)
  have := AppC.bonsallConeSpectralRadius_eq_of_eigenvector hC hC subset_rfl hfC hfc hhom hmono
    ⟨hp, hpint⟩ hp0 one_pos (by rw [one_smul, hfp])
  rw [this, ENNReal.ofReal_one] at hr
  exact lt_irrefl _ hr

end General

section Product

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] {C₁ : Set X₁} {C₂ : Set X₂}
  {S : X₁ × X₂ → X₁ × X₂} {f₁ : X₁ → X₁} {f₂ : X₂ → X₂}

theorem prod_smul_mem (hC₁ : IsCone C₁) (hC₂ : IsCone C₂) {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ C₁ ×ˢ C₂ :=
  ⟨AppC.smul_mem hC₁ ht hx.1, AppC.smul_mem hC₂ ht hx.2⟩

theorem prod_zero_mem (hC₁ : IsCone C₁) (hC₂ : IsCone C₂) : (0 : X₁ × X₂) ∈ C₁ ×ˢ C₂ :=
  ⟨AppC.zero_mem hC₁, AppC.zero_mem hC₂⟩

theorem prod_map_smul (hom₁ : ∀ x ∈ C₁, ∀ t : ℝ, 0 ≤ t → f₁ (t • x) = t • f₁ x)
    (hom₂ : ∀ x ∈ C₂, ∀ t : ℝ, 0 ≤ t → f₂ (t • x) = t • f₂ x)
    {x : X₁ × X₂} (hx : x ∈ C₁ ×ˢ C₂) {t : ℝ} (ht : 0 ≤ t) :
    (f₁ (t • x).1, f₂ (t • x).2) = t • (f₁ x.1, f₂ x.2) := by
  rw [Prod.smul_fst, Prod.smul_snd, hom₁ x.1 hx.1 t ht, hom₂ x.2 hx.2 t ht, Prod.smul_mk]

/-- **First assertion of Lam–Lou, Lemma E.1.5**: under (H2), `0` is the only fixed point of `S`
in `C` of norm at most some `δ > 0`. -/
theorem exists_forall_fixed_eq_zero (hC₁ : IsCone C₁) (hC₂ : IsCone C₂)
    (hSC : MapsTo S (C₁ ×ˢ C₂) (C₁ ×ˢ C₂)) (hScont : ContinuousOn S (C₁ ×ˢ C₂))
    (hf₁ : MapsTo f₁ C₁ C₁ ∧ IsCompactMapOn C₁ f₁ ∧
      (∀ x ∈ C₁, ∀ t : ℝ, 0 ≤ t → f₁ (t • x) = t • f₁ x) ∧
      (∀ x ∈ C₁, ∀ y ∈ C₁, y - x ∈ C₁ \ {0} → f₁ y - f₁ x ∈ interior C₁) ∧
      1 < bonsallConeSpectralRadius C₁ f₁)
    (hf₂ : MapsTo f₂ C₂ C₂ ∧ IsCompactMapOn C₂ f₂ ∧
      (∀ x ∈ C₂, ∀ t : ℝ, 0 ≤ t → f₂ (t • x) = t • f₂ x) ∧
      (∀ x ∈ C₂, ∀ y ∈ C₂, y - x ∈ C₂ \ {0} → f₂ y - f₂ x ∈ interior C₂) ∧
      1 < bonsallConeSpectralRadius C₂ f₂)
    (hL : Tendsto (fun x : X₁ × X₂ => ‖S x - (f₁ x.1, f₂ x.2)‖ / ‖x‖)
      (𝓝[C₁ ×ˢ C₂ \ {0}] 0) (𝓝 0)) :
    S 0 = 0 ∧ ∃ δ > (0 : ℝ), ∀ x ∈ C₁ ×ˢ C₂, ‖x‖ ≤ δ → S x = x → x = 0 := by
  obtain ⟨hf₁C, hf₁c, hom₁, hsm₁, hr₁⟩ := hf₁
  obtain ⟨hf₂C, hf₂c, hom₂, hsm₂, hr₂⟩ := hf₂
  have hCsmul : ∀ x ∈ C₁ ×ˢ C₂, ∀ t : ℝ, 0 ≤ t → t • x ∈ C₁ ×ˢ C₂ :=
    fun x hx t ht => prod_smul_mem hC₁ hC₂ hx ht
  have hhom : ∀ x ∈ C₁ ×ˢ C₂, ∀ t : ℝ, 0 ≤ t →
      (f₁ (t • x).1, f₂ (t • x).2) = t • (f₁ x.1, f₂ x.2) :=
    fun x hx t ht => prod_map_smul hom₁ hom₂ hx ht
  have hS0 : S 0 = 0 :=
    map_zero_of_tendsto (F := fun x : X₁ × X₂ => (f₁ x.1, f₂ x.2)) (prod_zero_mem hC₁ hC₂)
      hCsmul hSC hScont hhom hL
  have hF0 : (f₁ (0 : X₁ × X₂).1, f₂ (0 : X₁ × X₂).2) = 0 := by
    have := hhom 0 (prod_zero_mem hC₁ hC₂) 0 le_rfl
    simpa using this
  refine ⟨hS0, ?_⟩
  by_contra hcon
  push Not at hcon
  choose x hxC hxδ hfix hx0 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hd : ∀ n, 0 < ‖x n‖ := fun n => norm_pos_iff.2 (hx0 n)
  obtain ⟨z, hz⟩ : ∃ z : ℕ → X₁ × X₂, ∀ n, z n = ‖x n‖⁻¹ • x n := ⟨_, fun _ => rfl⟩
  have hzC : ∀ n, z n ∈ C₁ ×ˢ C₂ := fun n => by
    rw [hz n]
    exact prod_smul_mem hC₁ hC₂ (hxC n) (inv_nonneg.2 (hd n).le)
  have hz1 : ∀ n, ‖z n‖ = 1 := fun n => by
    rw [hz n, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hd n).le),
      inv_mul_cancel₀ (hd n).ne']
  have hxlim : Tendsto x atTop (𝓝[C₁ ×ˢ C₂ \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨hxC n, hx0 n⟩⟩
    exact squeeze_zero_norm (fun n => hxδ n) tendsto_one_div_add_atTop_nhds_zero_nat
  -- `z_n − F(z_n) → 0`
  have hA : Tendsto (fun n => ‖z n - (f₁ (z n).1, f₂ (z n).2)‖) atTop (𝓝 0) := by
    refine (hL.comp hxlim).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [hz n, hhom (x n) (hxC n) _ (inv_nonneg.2 (hd n).le), ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (hd n).le), hfix n, div_eq_inv_mul]
  -- compactness of `F` on the unit ball of `C`
  have hK₁ := hf₁c (C₁ ∩ closedBall 0 1) inter_subset_left
    (isBounded_closedBall.subset inter_subset_right)
  have hK₂ := hf₂c (C₂ ∩ closedBall 0 1) inter_subset_left
    (isBounded_closedBall.subset inter_subset_right)
  have hFzK : ∀ n, (f₁ (z n).1, f₂ (z n).2) ∈
      closure (f₁ '' (C₁ ∩ closedBall 0 1)) ×ˢ closure (f₂ '' (C₂ ∩ closedBall 0 1)) := by
    intro n
    refine ⟨subset_closure ⟨(z n).1, ⟨(hzC n).1, ?_⟩, rfl⟩,
      subset_closure ⟨(z n).2, ⟨(hzC n).2, ?_⟩, rfl⟩⟩
    · rw [mem_closedBall, dist_zero_right]
      exact (norm_fst_le (z n)).trans (hz1 n).le
    · rw [mem_closedBall, dist_zero_right]
      exact (norm_snd_le (z n)).trans (hz1 n).le
  obtain ⟨w, -, φ, hφ, hw⟩ := (hK₁.prod hK₂).tendsto_subseq hFzK
  have hzw : Tendsto (z ∘ φ) atTop (𝓝 w) := by
    have h1 : Tendsto (fun n => z (φ n) - (f₁ (z (φ n)).1, f₂ (z (φ n)).2)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (hA.comp hφ.tendsto_atTop)
    have h2 := h1.add hw
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    simp
  have hwC : w ∈ C₁ ×ˢ C₂ :=
    ((AppC.isClosed hC₁).prod (AppC.isClosed hC₂)).mem_of_tendsto hzw
      (Eventually.of_forall fun n => hzC (φ n))
  have hw1 : ‖w‖ = 1 :=
    tendsto_nhds_unique hzw.norm (tendsto_const_nhds.congr fun n => (hz1 (φ n)).symm)
  have hFcont := continuousWithinAt_of_tendsto (F := fun x : X₁ × X₂ => (f₁ x.1, f₂ x.2))
    hCsmul hScont hhom hS0 hF0 hL hwC
  have h1 : Tendsto (fun n => (f₁ (z (φ n)).1, f₂ (z (φ n)).2)) atTop (𝓝 (f₁ w.1, f₂ w.2)) :=
    hFcont.tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hzw, Eventually.of_forall fun n => hzC (φ n)⟩)
  have hFw : (f₁ w.1, f₂ w.2) = w := tendsto_nhds_unique h1 hw
  by_cases hw₁ : w.1 = 0
  · have hw₂ : w.2 ≠ 0 := by
      intro hw₂
      have : w = 0 := Prod.ext hw₁ hw₂
      rw [this, norm_zero] at hw1
      exact zero_ne_one hw1
    exact map_ne_of_one_lt_bonsallConeSpectralRadius hC₂ hf₂C hf₂c hom₂ hsm₂ hr₂ hwC.2 hw₂
      (congrArg Prod.snd hFw)
  · exact map_ne_of_one_lt_bonsallConeSpectralRadius hC₁ hf₁C hf₁c hom₁ hsm₁ hr₁ hwC.1 hw₁
      (congrArg Prod.fst hFw)

end Product

end ReactionDiffusionLib.LamLou.AppE

end
