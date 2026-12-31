/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppC.ConeOrder

/-!
# The limit map `f` of (S4): assertions 1–4 of Lam–Lou, Lemma C.1.2

For `S : C → C` satisfying (S1), (S3) and (S4) of Lam–Lou, Appendix C, the limit map
`f(x) = lim_{λ→0+} λ⁻¹ S(λx)` is positively homogeneous of degree one, monotone, satisfies
`f(x) >_K S(x)` on `C ∩ Int K` and `f(x) ≥_K S(x)` on `C` (assertion 3 in the form
proved here), and `f(x) ≫_K 0` on `C \ {0}`.

## Main results

* `ReactionDiffusionLib.LamLou.AppC.limitMap_smul`
* `ReactionDiffusionLib.LamLou.AppC.limitMap_monotone`
* `ReactionDiffusionLib.LamLou.AppC.limitMap_sub_mem_of_mem_interior`
* `ReactionDiffusionLib.LamLou.AppC.limitMap_sub_mem`
* `ReactionDiffusionLib.LamLou.AppC.limitMap_mem_interior`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix C, Lemma C.1.2 (assertions 1–4).
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K C : Set X} {S f : X → X}

/-- (S1) gives monotonicity of `S` on `C`. -/
theorem monotone_of_S1
    (hS1 : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hK : IsCone K) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : y - x ∈ K) : S y - S x ∈ K := by
  by_cases h : y - x = 0
  · rw [sub_eq_zero.mp h, sub_self]; exact zero_mem hK
  · exact interior_subset (hS1 x hx y hy ⟨hxy, h⟩)

/-- (S1) gives `S(x) ≫_K 0` for `x ∈ C \ {0}`. -/
theorem mem_interior_of_S1 (hCK : C ⊆ K) (hC : IsCone C) (hS0 : S 0 = 0)
    (hS1 : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    {x : X} (hx : x ∈ C \ {0}) : S x ∈ interior K := by
  have := hS1 0 (zero_mem hC) x hx.1 ⟨by simpa using hCK hx.1, by simpa using hx.2⟩
  simpa [hS0] using this

/-- `λ ↦ λ * c` maps `𝓝[>] 0` to itself for `c > 0`. -/
theorem tendsto_mul_const_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ => s * c) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have : Tendsto (fun s : ℝ => s * c) (𝓝 0) (𝓝 (0 * c)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos hs hc

/-- `f(0) = 0`. -/
theorem limitMap_zero (hC : IsCone C) (hS0 : S 0 = 0)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    f 0 = 0 := by
  have h := hS4 0 (zero_mem hC)
  simp only [smul_zero, hS0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- **Lemma C.1.2(1)**: `f` is positively homogeneous of degree one. -/
theorem limitMap_smul (hC : IsCone C) (hS0 : S 0 = 0)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    ∀ x ∈ C, ∀ lam : ℝ, 0 ≤ lam → f (lam • x) = lam • f x := by
  intro x hx lam hlam
  rcases hlam.eq_or_lt with h0 | hpos
  · subst h0; rw [zero_smul, zero_smul]; exact limitMap_zero hC hS0 hS4
  have h1 := hS4 (lam • x) (smul_mem hC hlam hx)
  have h2 := ((hS4 x hx).comp (tendsto_mul_const_nhdsGT hpos)).const_smul lam
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (s : ℝ) ≠ 0 := (show (0 : ℝ) < s from hs).ne'
  simp only [Function.comp_apply, smul_smul, mul_inv]
  congr 1
  field_simp

/-- **Lemma C.1.2(2)**: `f` is monotone with respect to `K` on `C`. -/
theorem limitMap_monotone (hK : IsCone K) (hC : IsCone C)
    (hS1 : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    ∀ x ∈ C, ∀ y ∈ C, y - x ∈ K → f y - f x ∈ K := by
  intro x hx y hy hxy
  refine (isClosed hK).mem_of_tendsto ((hS4 y hy).sub (hS4 x hx)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  rw [← smul_sub]
  refine smul_mem hK (inv_nonneg.mpr hs'.le) ?_
  refine monotone_of_S1 hS1 hK (smul_mem hC hs'.le hx) (smul_mem hC hs'.le hy) ?_
  exact sub_smul_mem hK hs'.le hxy

/-- Step of Lemma C.1.2(3): `f(x) ≥_K λ⁻¹ S(λx)` for `x ∈ C ∩ Int K` and `λ > 0`. -/
theorem limitMap_sub_inv_smul_mem (hK : IsCone K) (hC : IsCone C)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x)))
    {x : X} (hx : x ∈ C ∩ interior K) {lam : ℝ} (hl0 : 0 < lam) :
    f x - lam⁻¹ • S (lam • x) ∈ K := by
  have hlx : lam • x ∈ C ∩ interior K :=
    ⟨smul_mem hC hl0.le hx.1, smul_mem_interior hK hl0 hx.2⟩
  refine (isClosed hK).mem_of_tendsto ((hS4 x hx.1).sub tendsto_const_nhds) ?_
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < lam :=
    nhdsWithin_le_nhds (eventually_lt_nhds hl0)
  filter_upwards [self_mem_nhdsWithin, hev] with s hs hsl
  have hs' : (0 : ℝ) < s := hs
  have hσ0 : 0 < s / lam := div_pos hs' hl0
  have hσ1 : s / lam < 1 := (div_lt_one hl0).mpr hsl
  have h := (hS3 _ hlx (s / lam) hσ0 hσ1).1
  have h' := smul_mem hK (inv_nonneg.mpr hs'.le) h
  convert h' using 1
  rw [smul_smul, div_mul_cancel₀ s hl0.ne', smul_sub, smul_smul, inv_mul_eq_div]
  congr 2
  field_simp

/-- **Lemma C.1.2(3a)**: `f(x) >_K S(x)` for `x ∈ C ∩ Int K`. -/
theorem limitMap_sub_mem_of_mem_interior (hK : IsCone K) (hC : IsCone C)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    ∀ x ∈ C ∩ interior K, f x - S x ∈ K \ {0} := by
  intro x hx
  have h1 := limitMap_sub_inv_smul_mem hK hC hS3 hS4 hx (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := hS3 x hx (1 / 2) (by norm_num) (by norm_num)
  have h3 : (1 / 2 : ℝ)⁻¹ • (S ((1 / 2 : ℝ) • x) - (1 / 2 : ℝ) • S x) ∈ K \ {0} :=
    ⟨smul_mem hK (by norm_num) h2.1, smul_ne_zero (by norm_num) h2.2⟩
  have := add_mem_diff_zero hK h1 h3
  convert this using 1
  rw [smul_sub, smul_smul]; norm_num

/-- **Lemma C.1.2(3b)**: `f(x) ≥_K S(x)` for `x ∈ C`. -/
theorem limitMap_sub_mem (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧ ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    (hfcont : ContinuousOn f C)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    ∀ x ∈ C, f x - S x ∈ K := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; rw [limitMap_zero hC hS1.1 hS4, hS1.1, sub_self]; exact zero_mem hK
  set z := S x with hz
  have hzC : z ∈ C := hSC hx
  have hzK : z ∈ interior K := mem_interior_of_S1 hCK hC hS1.1 hS1.2 ⟨hx, hx0⟩
  have hpath : Tendsto (fun ε : ℝ => x + ε • z) (𝓝[>] 0) (𝓝[C] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ε : ℝ => x + ε • z) (𝓝 0) (𝓝 (x + (0 : ℝ) • z)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact add_mem hC hx (smul_mem hC (le_of_lt hε) hzC)
  refine (isClosed hK).mem_of_tendsto
    (((hfcont x hx).tendsto.comp hpath).sub ((hScont x hx).tendsto.comp hpath)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  have hmem : x + ε • z ∈ C ∩ interior K :=
    ⟨add_mem hC hx (smul_mem hC hε'.le hzC),
      add_mem_interior hK (hCK hx) (smul_mem_interior hK hε' hzK)⟩
  exact (limitMap_sub_mem_of_mem_interior hK hC hS3 hS4 _ hmem).1

/-- **Lemma C.1.2(4)**: `f(x) ≫_K 0` for `x ∈ C \ {0}`. -/
theorem limitMap_mem_interior (hK : IsCone K) (hC : IsCone C) (hCK : C ⊆ K)
    (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧ ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    (hfcont : ContinuousOn f C)
    (hS4 : ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) :
    ∀ x ∈ C \ {0}, f x ∈ interior K := by
  intro x hx
  have h1 := limitMap_sub_mem hK hC hCK hSC hScont hS1 hS3 hfcont hS4 x hx.1
  have h2 := mem_interior_of_S1 hCK hC hS1.1 hS1.2 hx
  have := add_mem_interior hK h1 h2
  simpa using this

end ReactionDiffusionLib.LamLou.AppC

end
