/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import PaperLib.Analysis.EllipticPDE.TubularProjection
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.ParabolicDist
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.SupNormOn
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderSeminormOn
import ReactionDiffusionLib.ParabolicEmbedding.SobolevEmbeddingBounded
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TimeConst
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.KrylovToGT
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv

/-!
# Continuous representatives of `W^{2,q}` functions, `q > N + 2`

Lam–Lou, p. 15: "by Sobolev imbedding, `w` satisfies `B w ≥ 0` in the classical sense on
`∂Ω`"; the strong solutions of §1.3 are taken with their continuous representatives on `Ω̄`
(`IsObliqueStrongSolution`). For a bounded `C²` domain `Ω ⊆ ℝᴺ`, `N ≥ 1`:
* (`exists_holderRep`) if `u ∈ W^{2,p}(Ω)` with `0 < m = 2 − (N+2)/p < 1`, then `u` has a
  representative continuous on `Ω̄` with `sup_{Ω̄} |u| + [u]_{m;Ω̄} ≤ C ‖u‖`, where `‖u‖` is
  Chen's norm (1.3) (at most the `W^{2,p}(Ω)` norm);
* (`exists_gradRep`) if `u ∈ W^{2,q}(Ω)` with `q > N + 2`, then every weak derivative `Dᵢu`
  has a representative continuous on `Ω̄`.
Both come from the sealed parabolic embedding `ParabolicEmbedding.parabolic_sobolev_embedding`
(Chen, Theorems 2.3 and 3.4) applied to the time-constant extension `U(x, t) = u(x)` on
`Ω × (0, 1]` (`TimeConst.lean`), followed by a time slice.

## Main statements

* `exists_continuousOn_closure_of_holder`, `holder_on_closure`
* `exists_holderRep`, `exists_gradRep`
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A function Hölder continuous (exponent `α > 0`) on a set is uniformly continuous there. -/
theorem uniformContinuousOn_of_holder {Ω : Set E} {f : E → ℝ} {M α : ℝ} (hα : 0 < α)
    (hf : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ M * dist x y ^ α) : UniformContinuousOn f Ω := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hM : 0 < |M| + 1 := by positivity
  refine ⟨(ε / (|M| + 1)) ^ α⁻¹, by positivity, fun x hx y hy hxy => ?_⟩
  have h1 : dist x y ^ α < ε / (|M| + 1) := by
    have := Real.rpow_lt_rpow dist_nonneg hxy hα
    rwa [Real.rpow_inv_rpow (by positivity) hα.ne'] at this
  have h2 : 0 ≤ dist x y ^ α := by positivity
  rw [Real.dist_eq]
  calc |f x - f y| ≤ M * dist x y ^ α := hf x hx y hy
    _ ≤ |M| * dist x y ^ α := mul_le_mul_of_nonneg_right (le_abs_self M) h2
    _ ≤ |M| * (ε / (|M| + 1)) := mul_le_mul_of_nonneg_left h1.le (abs_nonneg M)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hM]
      nlinarith [abs_nonneg M]

/-- A function Hölder continuous on `Ω` agrees on `Ω` with a function continuous on `Ω̄`. -/
theorem exists_continuousOn_closure_of_holder {Ω : Set E} {f : E → ℝ} {M α : ℝ} (hα : 0 < α)
    (hf : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ M * dist x y ^ α) :
    ∃ g : E → ℝ, ContinuousOn g (closure Ω) ∧ EqOn g f Ω := by
  have hU := uniformContinuousOn_of_holder hα hf
  have hlim : ∀ x ∈ closure Ω, ∃ y, Tendsto f (𝓝[Ω] x) (𝓝 y) := fun x hx => by
    have hne := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hc : Cauchy (𝓝[Ω] x) := (cauchy_nhds (a := x)).mono' hne nhdsWithin_le_nhds
    exact cauchy_map_iff_exists_tendsto.1 (hc.map_of_le hU inf_le_right)
  refine ⟨extendFrom Ω f, continuousOn_extendFrom subset_rfl hlim, fun x hx => ?_⟩
  exact extendFrom_eq (subset_closure hx) (hU.continuousOn x hx)

/-- A Hölder bound on `Ω` for a function continuous on `Ω̄` holds on `Ω̄`. -/
theorem holder_on_closure {Ω : Set E} {g : E → ℝ} {M α : ℝ} (hα : 0 < α)
    (hg : ContinuousOn g (closure Ω))
    (hf : ∀ x ∈ Ω, ∀ y ∈ Ω, |g x - g y| ≤ M * dist x y ^ α) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |g x - g y| ≤ M * dist x y ^ α := by
  intro x hx y hy
  have hc : ContinuousOn (fun z : E × E => |g z.1 - g z.2|) (closure (Ω ×ˢ Ω)) := by
    rw [closure_prod_eq]
    exact ((hg.comp continuousOn_fst
      fun (z : E × E) (hz : z ∈ closure Ω ×ˢ closure Ω) => hz.1).sub
      (hg.comp continuousOn_snd
        fun (z : E × E) (hz : z ∈ closure Ω ×ˢ closure Ω) => hz.2)).abs
  have hc' : ContinuousOn (fun z : E × E => M * dist z.1 z.2 ^ α) (closure (Ω ×ˢ Ω)) :=
    (continuous_const.mul (continuous_dist.rpow_const fun _ => Or.inr hα.le)).continuousOn
  have hxy : (x, y) ∈ closure (Ω ×ˢ Ω) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  exact le_on_closure (fun (z : E × E) (hz : z ∈ Ω ×ˢ Ω) => hf z.1 hz.1 z.2 hz.2) hc hc' hxy

/-- A bound on `Ω` for a function continuous on `Ω̄` holds on `Ω̄`. -/
theorem abs_le_on_closure {Ω : Set E} {g : E → ℝ} {M : ℝ} (hg : ContinuousOn g (closure Ω))
    (hf : ∀ x ∈ Ω, |g x| ≤ M) : ∀ x ∈ closure Ω, |g x| ≤ M :=
  fun _ hx => le_on_closure hf (continuous_abs.comp_continuousOn hg) continuousOn_const hx

/-- A time slice of an a.e. identity on `Ω × (0, 1]`. -/
theorem exists_slice_ae_eq {Ω : Set E} {U : E × ℝ → ℂ} {u : E → ℂ}
    (h : U =ᵐ[volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)] fun X => u X.1) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∀ᵐ x ∂(volume.restrict Ω), U (x, t) = u x := by
  rw [volume_restrict_prod_eq] at h
  have h2 := (Measure.measurePreserving_swap (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (ν := volume.restrict Ω)).quasiMeasurePreserving.ae h
  have h3 := Measure.ae_ae_of_ae_prod h2
  obtain ⟨t, ht, ht'⟩ := (h3.and (ae_restrict_mem measurableSet_Ioc)).exists
  exact ⟨t, ht', ht⟩

/-- Finiteness of the `W^{2,p}` norm. -/
theorem w21Norm_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {u ut : X → ℂ} {ux : Fin N → X → ℂ} {uxx : Fin N → Fin N → X → ℂ}
    (hu : MemLp u (ENNReal.ofReal p) μ) (hut : MemLp ut (ENNReal.ofReal p) μ)
    (hux : ∀ i, MemLp (ux i) (ENNReal.ofReal p) μ)
    (huxx : ∀ i j, MemLp (uxx i j) (ENNReal.ofReal p) μ) :
    ParabolicEmbedding.w21Norm μ p u ut ux uxx < ∞ := by
  have hr : ∀ {g : X → ℂ}, MemLp g (ENNReal.ofReal p) μ →
      eLpNorm g (ENNReal.ofReal p) μ ^ p < ∞ := fun hg =>
    ENNReal.rpow_lt_top_of_nonneg hp.le hg.eLpNorm_lt_top.ne
  unfold ParabolicEmbedding.w21Norm
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hr hu,
    ENNReal.sum_lt_top.2 fun i _ => hr (hux i)⟩, ENNReal.sum_lt_top.2 fun i _ =>
      ENNReal.sum_lt_top.2 fun j _ => hr (huxx i j)⟩, hr hut⟩

/-- `HasW2pWeakDerivs` passes to smaller exponents on sets of finite measure. -/
theorem hasW2pWeakDerivs_mono_exponent {Ω : Set E} (hΩb : Bornology.IsBounded Ω)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {u : E → ℝ} {Du : Fin N → E → ℝ}
    {D2u : Fin N → Fin N → E → ℝ} (h : GilbargTrudinger.HasW2pWeakDerivs Ω q u Du D2u) :
    GilbargTrudinger.HasW2pWeakDerivs Ω p u Du D2u := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨-, hu, hDu, hD2u, h1, h2⟩ := h
  exact ⟨hp, hu.mono_exponent hpq, fun i => (hDu i).mono_exponent hpq,
    fun i j => (hD2u i j).mono_exponent hpq, h1, h2⟩

/-- The parabolic distance between two points with the same time is the spatial distance. -/
theorem parabolicDist_same_time (x y : E) (t : ℝ) :
    ParabolicEmbedding.parabolicDist (x, t) (y, t) = dist x y := by
  simp [ParabolicEmbedding.parabolicDist, dist_eq_norm]

/-- Pointwise bound from `supNormOn`. -/
theorem norm_le_of_supNormOn_le {Q : Set (E × ℝ)} {U : E × ℝ → ℂ} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : ParabolicEmbedding.supNormOn Q U ≤ B) {X : E × ℝ} (hX : X ∈ Q) :
    ‖U X‖ ≤ B.toReal := by
  have h1 : ‖U X‖ₑ ≤ B := (le_iSup₂ (f := fun X (_ : X ∈ Q) => ‖U X‖ₑ) X hX).trans h
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hB).1 h1

/-- Pointwise Hölder bound from `holderSeminormOn`, at equal times. -/
theorem norm_sub_le_of_holderSeminormOn_le {Ω : Set E} {I : Set ℝ} {α : ℝ} {U : E × ℝ → ℂ}
    {B : ℝ≥0∞} (hB : B ≠ ∞) (h : ParabolicEmbedding.holderSeminormOn α (Ω ×ˢ I) U ≤ B)
    (hα : 0 < α) {t : ℝ} (ht : t ∈ I) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖U (x, t) - U (y, t)‖ ≤ B.toReal * dist x y ^ α := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow hα.ne']
  have hd : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.2 hxy) α
  have hne : (x, t) ≠ (y, t) := fun h => hxy (congrArg Prod.fst h)
  have h1 : ENNReal.ofReal (‖U (x, t) - U (y, t)‖ /
      ParabolicEmbedding.parabolicDist (x, t) (y, t) ^ α) ≤ B := by
    refine le_trans ?_ h
    unfold ParabolicEmbedding.holderSeminormOn
    exact le_iSup₂_of_le (x, t) ⟨hx, ht⟩ (le_iSup₂_of_le (y, t) ⟨hy, ht⟩ (le_iSup_of_le hne le_rfl))
  rw [parabolicDist_same_time, ENNReal.ofReal_le_iff_le_toReal hB, div_le_iff₀ hd] at h1
  exact h1

/-- **Hölder representative** (Sobolev imbedding, `0 < m = 2 − (N+2)/p < 1`). There is `C` such
that every `u ∈ W^{2,p}(Ω)` has a representative `ũ` continuous on `Ω̄` with
`|ũ| ≤ C ‖u‖` and `|ũ(x) − ũ(y)| ≤ C ‖u‖ |x − y|^m` on `Ω̄`, where `‖u‖` is Chen's norm (1.3)
(second-order sum over pairs `i ≤ j`), which is at most the full `W^{2,p}(Ω)` norm. -/
theorem exists_holderRep (hN : 0 < N) {Ω : Set E} (hΩ2 : EllipticPDE.IsC2Domain hN Ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {p : ℝ} (hp : 1 ≤ p)
    (hm0 : 0 < 2 - (N + 2 : ℝ) / p) (hm1 : 2 - (N + 2 : ℝ) / p < 1) :
    ∃ C : ℝ≥0, ∀ (u : E → ℝ) (Du : Fin N → E → ℝ) (D2u : Fin N → Fin N → E → ℝ),
      GilbargTrudinger.HasW2pWeakDerivs Ω (ENNReal.ofReal p) u Du D2u →
      ∃ ũ : E → ℝ, ContinuousOn ũ (closure Ω) ∧ ũ =ᵐ[volume.restrict Ω] u ∧
        (∀ x ∈ closure Ω, |ũ x| ≤ C * (ParabolicEmbedding.w21Norm (volume.restrict Ω) p
          (fun x => (u x : ℂ)) 0 (fun i x => (Du i x : ℂ))
          (fun i j x => (D2u i j x : ℂ))).toReal) ∧
        ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ũ x - ũ y| ≤
          C * (ParabolicEmbedding.w21Norm (volume.restrict Ω) p
            (fun x => (u x : ℂ)) 0 (fun i x => (Du i x : ℂ))
            (fun i j x => (D2u i j x : ℂ))).toReal * dist x y ^ (2 - (N + 2 : ℝ) / p) := by
  have hmZ : ∀ k : ℤ, 2 - (N + 2 : ℝ) / p ≠ k := by
    intro k hk
    rw [hk] at hm0 hm1
    have h1 : (0 : ℤ) < k := by exact_mod_cast hm0
    have h2 : k < (1 : ℤ) := by exact_mod_cast hm1
    omega
  obtain ⟨C, hC⟩ := ParabolicEmbedding.parabolic_sobolev_embedding hN hΩ2 hp hm0 hmZ one_pos
  refine ⟨C, fun u Du D2u h => ?_⟩
  obtain ⟨U, hUc, hUae, hhol, -⟩ := hC 1 le_rfl _ _ _ _ (isW21pSobolev_timeConst hΩ hΩb hp h)
  have hhol := hhol hm1
  rw [w21Norm_timeConst h] at hhol
  unfold ParabolicEmbedding.holderNorm at hhol
  set W := ParabolicEmbedding.w21Norm (volume.restrict Ω) p (fun x => (u x : ℂ)) 0
    (fun i x => (Du i x : ℂ)) (fun i j x => (D2u i j x : ℂ)) with hW
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨-, hu, hDu, hD2u, -, -⟩ := h
  have hWt : W < ∞ := w21Norm_lt_top (by linarith) hu.ofReal MemLp.zero
    (fun i => (hDu i).ofReal) (fun i j => (hD2u i j).ofReal)
  have hB : (C : ℝ≥0∞) * W ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hWt.ne
  have hBr : ((C : ℝ≥0∞) * W).toReal = C * W.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  obtain ⟨t, ht, hslice⟩ := exists_slice_ae_eq (u := fun x => (u x : ℂ)) hUae
  set m := 2 - (N + 2 : ℝ) / p
  have hsup : ParabolicEmbedding.supNormOn (Ω ×ˢ Ioc 0 1) U ≤ C * W :=
    le_trans le_self_add hhol
  have hsem : ParabolicEmbedding.holderSeminormOn m (Ω ×ˢ Ioc 0 1) U ≤ C * W :=
    le_trans le_add_self hhol
  have hcont : ContinuousOn (fun x => (U (x, t)).re) (closure Ω) := by
    refine Complex.continuous_re.comp_continuousOn (hUc.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ?_)
    rw [closure_prod_eq]
    exact ⟨hx, subset_closure ht⟩
  refine ⟨fun x => (U (x, t)).re, hcont, ?_, ?_, ?_⟩
  · filter_upwards [hslice] with x hx
    simp [hx]
  · refine abs_le_on_closure hcont fun x hx => ?_
    rw [← hBr]
    exact (Complex.abs_re_le_norm _).trans (norm_le_of_supNormOn_le hB hsup ⟨hx, ht⟩)
  · refine holder_on_closure (by linarith) hcont fun x hx y hy => ?_
    rw [← hBr, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      (norm_sub_le_of_holderSeminormOn_le hB hsem hm0 ht hx hy)

/-- **Continuous gradient** (Sobolev imbedding, `q > N + 2`, i.e. `1 < 2 − (N+2)/q < 2`): every
weak derivative `Dᵢu` of `u ∈ W^{2,q}(Ω)` has a representative continuous on `Ω̄`. -/
theorem exists_gradRep (hN : 0 < N) {Ω : Set E} (hΩ2 : EllipticPDE.IsC2Domain hN Ω)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : (N : ℝ) + 2 < q)
    {u : E → ℝ} {Du : Fin N → E → ℝ} {D2u : Fin N → Fin N → E → ℝ}
    (h : GilbargTrudinger.HasW2pWeakDerivs Ω (ENNReal.ofReal q) u Du D2u) :
    ∃ G : Fin N → E → ℝ, (∀ i, ContinuousOn (G i) (closure Ω)) ∧
      ∀ i, G i =ᵐ[volume.restrict Ω] Du i := by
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
  set Bv : ℝ≥0∞ := (C : ℝ≥0∞) * ParabolicEmbedding.w21Norm (volume.restrict Ω) q
      (fun x => (u x : ℂ)) 0 (fun i x => (Du i x : ℂ)) (fun i j x => (D2u i j x : ℂ)) with hBv
  have hB : Bv ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hWt.ne
  obtain ⟨t, ht, hslice⟩ := exists_slice_ae_eq (u := fun x => (u x : ℂ)) hUae
  set α := 1 - (N + 2 : ℝ) / q with hα
  have hα0 : 0 < α := by linarith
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
  refine ⟨g, hgc, fun i => ?_⟩
  -- `x ↦ Re U(x, t)` has classical partial derivatives `Re G i (·, t)` on `Ω`
  have hUt : ContinuousOn (fun x => (U (x, t)).re) Ω := by
    refine Complex.continuous_re.comp_continuousOn (hUc.comp
      (continuous_id.prodMk continuous_const).continuousOn fun x hx => ?_)
    rw [closure_prod_eq]
    exact ⟨subset_closure hx, subset_closure ht⟩
  have hder : ∀ x ∈ Ω, HasDerivAt (fun s : ℝ => (U (x + s • EuclideanSpace.single i 1, t)).re)
      (g i x) 0 := fun x hx => by
    rw [hgeq i hx]
    exact hasDerivAt_re_line (v := fun y => U (y, t)) (hGd i (x, t) ⟨hx, ht⟩)
  have hmemg : MemLp (g i) ⊤ (volume.restrict Ω) := by
    obtain ⟨K, hK⟩ := (hΩb.isCompact_closure).exists_bound_of_continuousOn (hgc i)
    refine memLp_top_of_bound ((hgc i).mono subset_closure |>.aestronglyMeasurable
      hΩ.measurableSet) K ?_
    exact (ae_restrict_mem hΩ.measurableSet).mono fun x hx => hK x (subset_closure hx)
  refine ae_eq_of_setIntegral_mul_eq hΩ le_top hp1 hmemg (hDu i) fun φ hφ hφc hφs => ?_
  rw [setIntegral_mul_of_hasLineDeriv_eq_neg (hφ.of_le (by simp)) hφc hφs _ hUt
    ((hgc i).mono subset_closure) hder, hw1 φ (hφ.of_le (by simp)) hφc hφs i]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hslice] with x hx
  simp [hx]

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
