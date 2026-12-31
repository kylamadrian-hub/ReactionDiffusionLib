/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TimeConst
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovToGT
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv

/-!
# A quantitative `W^{2,q}(Ω) ⊂ C¹(Ω̄)` bound, `q > N + 2`

Lam–Lou, proof of Proposition 1.3.19 (p. 26): "`φ_1 → 1` weakly in `W^{2,p}(Ω)` and strongly in
`C^1(Ω̄)`" (the strong convergence follows from the weak one by the compact Sobolev imbedding).
Here the imbedding is used quantitatively: for a bounded `C²` domain `Ω ⊆ ℝᴺ`, `N ≥ 1`, and
`q > N + 2`, every `u ∈ W^{2,q}(Ω)` that is continuous on `Ω` with weak gradient continuous on
`Ω` satisfies `sup_Ω |u| + sup_Ω |Dᵢu| ≤ C ‖u‖`, `‖u‖` the `W^{2,q}(Ω)` norm of Chen (1.3).
The proof is that of `PrincipalEigen.exists_gradRep` (time-constant extension and the
parabolic imbedding), keeping the bounds.

## Main statements

* `exists_sup_bound`
* `tendsto_w21Norm_zero`
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit

open PrincipalEigen

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Sup bounds from the Sobolev imbedding** (`q > N + 2`). There is `C` such that every
`u ∈ W^{2,q}(Ω)`, continuous on `Ω` with weak derivatives `Dᵢu` continuous on `Ω`, satisfies
`|u| ≤ C ‖u‖` and `|Dᵢu| ≤ C ‖u‖` on `Ω`, `‖u‖` Chen's `W^{2,q}(Ω)` norm (1.3). -/
theorem exists_sup_bound (hN : 0 < N) {Ω : Set E} (hΩ2 : EllipticPDE.IsC2Domain hN Ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : (N : ℝ) + 2 < q) :
    ∃ C : ℝ≥0, ∀ (u : E → ℝ) (Du : Fin N → E → ℝ) (D2u : Fin N → Fin N → E → ℝ),
      GilbargTrudinger.HasW2pWeakDerivs Ω (ENNReal.ofReal q) u Du D2u →
      ContinuousOn u Ω → (∀ i, ContinuousOn (Du i) Ω) →
      (∀ x ∈ Ω, |u x| ≤ C * (ParabolicEmbedding.w21Norm (volume.restrict Ω) q
          (fun x => (u x : ℂ)) 0 (fun i x => (Du i x : ℂ))
          (fun i j x => (D2u i j x : ℂ))).toReal) ∧
      ∀ i, ∀ x ∈ Ω, |Du i x| ≤ C * (ParabolicEmbedding.w21Norm (volume.restrict Ω) q
          (fun x => (u x : ℂ)) 0 (fun i x => (Du i x : ℂ))
          (fun i j x => (D2u i j x : ℂ))).toReal := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hfrac : (N + 2 : ℝ) / q < 1 := (div_lt_one hq0).2 hq
  have hfrac0 : 0 < (N + 2 : ℝ) / q := by positivity
  have hm0 : 0 < 2 - (N + 2 : ℝ) / q := by linarith
  have hm1 : 1 < 2 - (N + 2 : ℝ) / q := by linarith
  have hmZ : ∀ k : ℤ, 2 - (N + 2 : ℝ) / q ≠ k := by
    intro k hk
    have h1 : (1 : ℝ) < k := hk ▸ hm1
    have h2 : (k : ℝ) < 2 := by rw [← hk]; linarith
    have h1' : (1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  obtain ⟨C, hC⟩ := ParabolicEmbedding.parabolic_sobolev_embedding hN hΩ2 hq1 hm0 hmZ one_pos
  refine ⟨C, fun u Du D2u h huc hDuc => ?_⟩
  obtain ⟨U, hUc, hUae, -, hG⟩ := hC 1 le_rfl _ _ _ _ (isW21pSobolev_timeConst hΩ hΩb hq1 h)
  obtain ⟨G, hGd, hGb⟩ := hG hm1
  rw [w21Norm_timeConst h] at hGb
  unfold ParabolicEmbedding.holderNormOnePlus at hGb
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have h' := h
  obtain ⟨hp1, hu, hDu, hD2u, hw1, -⟩ := h'
  have hWt := w21Norm_lt_top hq0 hu.ofReal MemLp.zero (fun i => (hDu i).ofReal)
    (fun i j => (hD2u i j).ofReal)
  set W := ParabolicEmbedding.w21Norm (volume.restrict Ω) q
      (fun x => (u x : ℂ)) 0 (fun i x => (Du i x : ℂ)) (fun i j x => (D2u i j x : ℂ)) with hW
  set Bv : ℝ≥0∞ := (C : ℝ≥0∞) * W with hBv
  have hB : Bv ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hWt.ne
  have hBr : Bv.toReal = C * W.toReal := by
    rw [hBv, ENNReal.toReal_mul, ENNReal.coe_toReal]
  obtain ⟨t, ht, hslice⟩ := exists_slice_ae_eq (u := fun x => (u x : ℂ)) hUae
  set α := 1 - (N + 2 : ℝ) / q with hα
  have hα0 : 0 < α := by linarith
  have hsupU : ParabolicEmbedding.supNormOn (Ω ×ˢ Ioc 0 1) U ≤ Bv :=
    le_trans (le_trans le_self_add (le_trans le_self_add le_self_add)) hGb
  have hsupG : ∀ i, ParabolicEmbedding.supNormOn (Ω ×ˢ Ioc 0 1) (G i) ≤ Bv := fun i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun i =>
      ParabolicEmbedding.supNormOn (Ω ×ˢ Ioc 0 1) (G i)) (fun _ _ => zero_le)
        (Finset.mem_univ i)) (le_trans le_add_self (le_trans le_self_add le_self_add))) hGb
  have hsem : ∀ i, ParabolicEmbedding.holderSeminormOn α (Ω ×ˢ Ioc 0 1) (G i) ≤ Bv := fun i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun i =>
      ParabolicEmbedding.holderSeminormOn α (Ω ×ˢ Ioc 0 1) (G i)) (fun _ _ => zero_le)
        (Finset.mem_univ i)) (le_trans le_add_self le_self_add)) hGb
  have hhol : ∀ i, ∀ x ∈ Ω, ∀ y ∈ Ω, |(G i (x, t)).re - (G i (y, t)).re| ≤
      Bv.toReal * dist x y ^ α := fun i x hx y hy => by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      (norm_sub_le_of_holderSeminormOn_le hB (hsem i) hα0 ht hx hy)
  choose g hgc hgeq using fun i => exists_continuousOn_closure_of_holder hα0 (hhol i)
  have hUt : ContinuousOn (fun x => (U (x, t)).re) Ω := by
    refine Complex.continuous_re.comp_continuousOn (hUc.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ?_)
    rw [closure_prod_eq]
    exact ⟨subset_closure hx, subset_closure ht⟩
  refine ⟨fun x hx => ?_, fun i x hx => ?_⟩
  · -- `u = Re U(·, t)` on `Ω`
    have hae : u =ᵐ[volume.restrict Ω] fun x => (U (x, t)).re := by
      filter_upwards [hslice] with x hx
      simp [hx]
    have heq := Measure.eqOn_open_of_ae_eq hae hΩ huc hUt hx
    rw [heq, ← hBr]
    exact (Complex.abs_re_le_norm _).trans (norm_le_of_supNormOn_le hB hsupU ⟨hx, ht⟩)
  · -- `Dᵢu = g i = Re G i(·, t)` on `Ω`
    have hder : ∀ x ∈ Ω, HasDerivAt
        (fun s : ℝ => (U (x + s • EuclideanSpace.single i 1, t)).re) (g i x) 0 := fun x hx => by
      rw [hgeq i hx]
      exact hasDerivAt_re_line (v := fun y => U (y, t)) (hGd i (x, t) ⟨hx, ht⟩)
    have hmemg : MemLp (g i) ⊤ (volume.restrict Ω) := by
      obtain ⟨K, hK⟩ := (hΩb.isCompact_closure).exists_bound_of_continuousOn (hgc i)
      refine memLp_top_of_bound ((hgc i).mono subset_closure |>.aestronglyMeasurable
        hΩ.measurableSet) K ?_
      exact (ae_restrict_mem hΩ.measurableSet).mono fun x hx => hK x (subset_closure hx)
    have hae : g i =ᵐ[volume.restrict Ω] Du i := by
      refine ae_eq_of_setIntegral_mul_eq hΩ le_top hp1 hmemg (hDu i) fun φ hφ hφc hφs => ?_
      rw [setIntegral_mul_of_hasLineDeriv_eq_neg (hφ.of_le (by simp)) hφc hφs _ hUt
        ((hgc i).mono subset_closure) hder, hw1 φ (hφ.of_le (by simp)) hφc hφs i]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hslice] with x hx
      simp [hx]
    have heq := Measure.eqOn_open_of_ae_eq hae hΩ ((hgc i).mono subset_closure) (hDuc i) hx
    rw [← heq, hgeq i hx, ← hBr]
    exact (Complex.abs_re_le_norm _).trans (norm_le_of_supNormOn_le hB (hsupG i) ⟨hx, ht⟩)

/-- Chen's `W^{2,q}` norm tends to `0` when every component `L^q` norm does. -/
theorem tendsto_w21Norm_zero {ι X : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}
    {q : ℝ} (hq : 0 < q) {u : ι → X → ℂ} {Du : ι → Fin N → X → ℂ}
    {D2u : ι → Fin N → Fin N → X → ℂ}
    (hu : Tendsto (fun k => eLpNorm (u k) (ENNReal.ofReal q) μ) l (𝓝 0))
    (hDu : ∀ i, Tendsto (fun k => eLpNorm (Du k i) (ENNReal.ofReal q) μ) l (𝓝 0))
    (hD2u : ∀ i j, Tendsto (fun k => eLpNorm (D2u k i j) (ENNReal.ofReal q) μ) l (𝓝 0)) :
    Tendsto (fun k => ParabolicEmbedding.w21Norm μ q (u k) 0 (Du k) (D2u k)) l (𝓝 0) := by
  have hpow : ∀ {f : ι → ℝ≥0∞}, Tendsto f l (𝓝 0) → Tendsto (fun k => f k ^ q) l (𝓝 0) := by
    intro f hf
    have h := ((ENNReal.continuous_rpow_const (y := q)).tendsto 0).comp hf
    rw [ENNReal.zero_rpow_of_pos hq] at h
    exact h
  unfold ParabolicEmbedding.w21Norm
  have hs1 : Tendsto (fun k => ∑ i, eLpNorm (Du k i) (ENNReal.ofReal q) μ ^ q) l (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ => hpow (hDu i)
    simpa using h
  have hs2 : Tendsto (fun k => ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j),
      eLpNorm (D2u k i j) (ENNReal.ofReal q) μ ^ q) l (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ =>
      tendsto_finsetSum (Finset.univ.filter (fun j => i ≤ j)) fun j _ => hpow (hD2u i j)
    simpa using h
  have hz : eLpNorm (0 : X → ℂ) (ENNReal.ofReal q) μ ^ q = 0 := by
    simp [ENNReal.zero_rpow_of_pos hq]
  have h0 := ((hpow hu).add hs1).add hs2
  rw [add_zero, add_zero] at h0
  have h1 := ((ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0).comp h0
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hq)] at h1
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, hz, add_zero]

end ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit

end
