/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.DuhamelComPrinFromZero
public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Continuity up to `t = 0` of functions in Duhamel form

For a bounded continuous datum `w₀` and a source `F` bounded for `t > 0`, a function
`w(t, x) = G_{δt} ⋆ w₀ (x) + ∫₀ᵗ G_{δ(t−τ)} ⋆ F(τ) (x) dτ` (`t > 0`, `δ > 0`) that is continuous
on `(0, ∞) × ℝ` extends continuously to `[0, ∞) × ℝ` by `w(0, ·) = w₀`.

* `heatKernel_eq_tauCeti`, `heatConv_eq_convolution`: the heat kernel and the heat convolution
  of this library agree, for `t > 0`, with `TauCeti.heatKernel` on `ℝ` and its convolution;
* `tendsto_heatConv_initial`: `G_{δt} ⋆ g (x) → g(x₀)` as `(t, x) → (0⁺, x₀)`
  (`TauCeti.tendsto_heatKernel_convolution`);
* `continuousOn_initialExtend`: the extension is continuous on `[0, ∞) × ℝ`; the Duhamel term is
  bounded by `B t`.
-/

public section

open ReactionDiffusionLib.Cauchy

namespace ReactionDiffusionLib.Competition.Internal.Cauchy

open Set Filter Topology MeasureTheory
open scoped Convolution

/-- On `ℝ` and for `t > 0` the heat kernel of this library is `TauCeti.heatKernel`. -/
theorem heatKernel_eq_tauCeti {t : ℝ} (ht : 0 < t) (x : ℝ) :
    TauCeti.heatKernel t x = ReactionDiffusionLib.heatKernel t x := by
  rw [TauCeti.heatKernel_apply, ReactionDiffusionLib.heatKernel]
  have h4 : (0 : ℝ) < 4 * Real.pi * t := by positivity
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  have e : (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) = ((4 * Real.pi * t) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg h4.le]; norm_num
  rw [Real.sqrt_eq_rpow, e]
  ring

/-- The heat convolution is the convolution with `TauCeti.heatKernel` (`t > 0`). -/
theorem heatConv_eq_convolution {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) (x : ℝ) :
    heatConv t g x = (TauCeti.heatKernel t ⋆ g) x := by
  rw [MeasureTheory.convolution_eq_swap]
  unfold heatConv
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [heatKernel_eq_tauCeti ht]

/-- **The initial trace of the heat convolution**: for bounded continuous `g` and `δ > 0`,
`G_{δt} ⋆ g (x) → g(x₀)` as `(t, x) → (0⁺, x₀)`. -/
theorem tendsto_heatConv_initial {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => heatConv (δ * p.1) g p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (g x₀)) := by
  have h := TauCeti.tendsto_heatKernel_convolution (E := ℝ) hg.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hM y) (hg.continuousAt (x := x₀))
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 x₀, 0 < p.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  have hmul : Tendsto (fun s : ℝ => δ * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((show Continuous fun s : ℝ => δ * s by fun_prop).tendsto' 0 0
        (mul_zero δ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hδ hs
  have hmap : Tendsto (fun p : ℝ × ℝ => (δ * p.1, p.2)) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝[>] 0 ×ˢ 𝓝 x₀) :=
    (hmul.comp tendsto_fst).prodMk tendsto_snd
  refine (h.comp hmap).congr' ?_
  filter_upwards [hpos] with p hp
  exact (heatConv_eq_convolution (mul_pos hδ hp) g p.2).symm

/-- **Continuity up to `t = 0`.** A function in Duhamel form (diffusion `δ > 0`, bounded
continuous datum `w₀`, source bounded for `t > 0`) that is continuous on `(0, ∞) × ℝ`, extended
by `w₀` for `t ≤ 0`, is continuous on `[0, ∞) × ℝ`. -/
theorem continuousOn_initialExtend {δ : ℝ} (hδ : 0 < δ) {w F : ℝ × ℝ → ℝ} {w₀ : ℝ → ℝ}
    (hw₀ : Continuous w₀) {A B : ℝ} (hA : ∀ z, |w₀ z| ≤ A)
    (hB : ∀ t z, 0 < t → |F (t, z)| ≤ B) (hc : ContinuousOn w (Ioi 0 ×ˢ univ))
    (hD : ∀ t x, 0 < t → w (t, x) = (∫ z, heatKernel (δ * t) (x - z) * w₀ z) +
      ∫ τ in (0 : ℝ)..t, ∫ z, heatKernel (δ * (t - τ)) (x - z) * F (τ, z)) :
    ContinuousOn (Function.uncurry fun t x => if t ≤ 0 then w₀ x else w (t, x))
      (Ici 0 ×ˢ univ) := by
  set W : ℝ × ℝ → ℝ := Function.uncurry fun t x => if t ≤ 0 then w₀ x else w (t, x) with hW
  have hWpos : ∀ p : ℝ × ℝ, 0 < p.1 → W p = w p := fun p hp => by
    simp only [hW, Function.uncurry, not_le.2 hp, ↓reduceIte]
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  rintro ⟨t, x₀⟩ ⟨ht, -⟩
  rcases (mem_Ici.1 ht).eq_or_lt with ht0 | ht0
  · subst ht0
    have hW0 : W (0, x₀) = w₀ x₀ := by simp only [hW, Function.uncurry, le_refl, ↓reduceIte]
    have hsplit : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) = ({0} ×ˢ univ) ∪ (Ioi 0 ×ˢ univ) := by
      ext ⟨s, y⟩
      simp only [mem_prod, mem_Ici, mem_univ, and_true, mem_union, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h => h.eq_or_lt.imp Eq.symm id, fun h => h.elim (fun h => h.ge) le_of_lt⟩
    rw [ContinuousWithinAt, hsplit, nhdsWithin_union, hW0]
    refine Tendsto.sup ?_ ?_
    · have h1 : Tendsto (fun p : ℝ × ℝ => w₀ p.2) (𝓝[{0} ×ˢ univ] (0, x₀)) (𝓝 (w₀ x₀)) :=
        ((hw₀.comp continuous_snd).tendsto (0, x₀)).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp0 : p.1 = 0 := hp.1
      simp only [hW, Function.uncurry, hp0.le, ↓reduceIte]
    · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 x₀, 0 < p.1 :=
        tendsto_fst.eventually self_mem_nhdsWithin
      have hduh : Tendsto (fun p : ℝ × ℝ => ∫ τ in (0 : ℝ)..p.1,
          ∫ z, heatKernel (δ * (p.1 - τ)) (p.2 - z) * F (τ, z)) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
        have hbd : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 x₀, ‖∫ τ in (0 : ℝ)..p.1,
            ∫ z, heatKernel (δ * (p.1 - τ)) (p.2 - z) * F (τ, z)‖ ≤ B * p.1 := by
          filter_upwards [hpos] with p hp
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := p.1) (C := B)
            (f := fun τ => ∫ z, heatKernel (δ * (p.1 - τ)) (p.2 - z) * F (τ, z))
            (fun τ hτ => by
              rw [uIoc_of_le hp.le] at hτ
              rw [Real.norm_eq_abs]
              exact dh_conv_abs_le _ _ fun z => hB τ z hτ.1)
          rwa [sub_zero, abs_of_pos hp] at this
        have hlim : Tendsto (fun p : ℝ × ℝ => B * p.1) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
          have h0 : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) :=
            tendsto_fst.mono_right nhdsWithin_le_nhds
          have := h0.const_mul B
          rwa [mul_zero] at this
        exact squeeze_zero_norm' hbd hlim
      have hsum := (tendsto_heatConv_initial hδ hw₀ hA x₀).add hduh
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [hpos] with p hp
      rw [hWpos p hp]
      exact (hD p.1 p.2 hp).symm
  · have hmem := hopen.mem_nhds
      (show (t, x₀) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨ht0, mem_univ _⟩)
    refine ((hc.continuousAt hmem).congr ?_).continuousWithinAt
    filter_upwards [hmem] with p hp using (hWpos p hp.1).symm

end ReactionDiffusionLib.Competition.Internal.Cauchy

end
