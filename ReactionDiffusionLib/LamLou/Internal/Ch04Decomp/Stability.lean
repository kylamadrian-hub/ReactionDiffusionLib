/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Decomp.Invariance
import ReactionDiffusionLib.LamLou.Internal.Ch04Decomp.L2Limits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Forward invariance of `X¹(t)` by `L²` stability (Lam–Lou, Theorem 4.2.2(2))

For the triple `(φ, ψ, H)` of (4.18)–(4.19), a classical solution `u` of (4.23) on `(t₀, ∞)`
and `k ∈ ℝ`, the relative entropy `E(t) = ∫_Ω ψφ(u/φ − k)² dx` (Lemma 4.3.1 with
`G(s) = (s − k)²`):

* `entropy_sub_sq_antitoneOn`: `E` is nonincreasing on `(t₀, ∞)`;
* `tendsto_entropy_sub_sq`: `E(t) → 0` as `t ↓ t₀` if `u₀ = kφ(·, t₀)` a.e. in `Ω`;
* `eq_const_mul_of_ae_eq`: then `E ≡ 0`, i.e. `u(·, t) = kφ(·, t)` in `Ω` for every `t > t₀`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The relative entropy `∫_Ω ψφ(u/φ − k)²` is nonincreasing on `(t₀, ∞)`. -/
theorem entropy_sub_sq_antitoneOn {β : ℝ} {Ω : Set E}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ}
    {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) (k : ℝ) :
    AntitoneOn (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * (u (x, s) / φ (x, s) - k) ^ 2)
      (Ioi t₀) := by
  have hG : ContDiff ℝ 2 (fun s : ℝ => (s - k) ^ 2) := by fun_prop
  have hder : ∀ t, t₀ < t → HasDerivAt
      (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * (u (x, s) / φ (x, s) - k) ^ 2)
      (-∫ x in Ω, ψ (x, t) * φ (x, t) *
        deriv (deriv fun s : ℝ => (s - k) ^ 2) (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) t :=
    fun t ht => entropy_hasDerivAt hΩ hA h418 h419 hu hG ht
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨Λ, hΛ, hell⟩ := hA.2.2.2.2.2.2
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  refine antitoneOn_of_deriv_nonpos (convex_Ioi t₀)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Ioi] at ht
      exact (hder t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  rw [(hder t ht).deriv, neg_nonpos]
  refine setIntegral_nonneg hΩo.measurableSet fun x hx => ?_
  set ξ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2
    (fun i => fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1))
  have hξ : ∀ i, ξ i = fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) :=
    fun i => PiLp.toLp_apply _ _ _ _
  have hq := (hell (x, t) ⟨hx, mem_univ _⟩ ξ).1
  simp only [hξ] at hq
  have hΛ0 : 0 < Λ := by linarith
  have hq0 : 0 ≤ ∑ i, ∑ j, a (x, t) i j *
      fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
      fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1) :=
    le_trans (by positivity) hq
  have h1 := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
  have h2 := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
  rw [deriv_deriv_sub_sq]
  exact mul_nonneg (mul_nonneg (mul_nonneg h1.le h2.le) (by norm_num)) hq0

/-- **Initial trace of the relative entropy:** if `u₀ = kφ(·, t₀)` a.e. in `Ω`, then
`∫_Ω ψφ(u/φ − k)² → 0` as `t ↓ t₀`. -/
theorem tendsto_entropy_sub_sq {β : ℝ} {Ω : Set E}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ}
    {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (_hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {k : ℝ}
    (hk : ∀ᵐ x ∂(volume.restrict Ω), u₀ x = k * φ (x, t₀)) :
    Tendsto (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * (u (x, s) / φ (x, s) - k) ^ 2)
      (𝓝[>] t₀) (𝓝 0) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hφc := h418.1.2.1
  have hψc := h419.1.2.1
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  have hφne : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), φ X ≠ 0 := fun X hX => (hφpos X hX).ne'
  have hqc : ContinuousOn (fun X => ψ X / φ X) (closure Ω ×ˢ univ) := hψc.div hφc hφne
  obtain ⟨M, hM⟩ := exists_bound_window hΩb hqc (subset_univ (Icc t₀ (t₀ + 1)))
  have hφ0c : ContinuousOn (fun X : E × ℝ => φ (X.1, t₀)) (closure Ω ×ˢ univ) :=
    hφc.comp (continuous_fst.prodMk continuous_const).continuousOn
      fun X hX => ⟨hX.1, mem_univ _⟩
  have hDc : ContinuousOn (fun X : E × ℝ => 2 * (ψ X / φ X) * (k * φ (X.1, t₀) - k * φ X) ^ 2)
      (closure Ω ×ˢ univ) :=
    (continuousOn_const.mul hqc).mul
      (((continuousOn_const.mul hφ0c).sub (continuousOn_const.mul hφc)).pow 2)
  have hg₀c : ContinuousOn (fun x => k * φ (x, t₀)) (closure Ω) :=
    continuousOn_const.mul (continuousOn_slice hφc (mem_univ t₀))
  have huc : ∀ t, t₀ < t → ContinuousOn (fun x => u (x, t)) (closure Ω) := fun t ht =>
    continuousOn_slice hu.1.2.1 (show t ∈ Ioi t₀ from ht)
  -- the `L²` part
  have hT1 : Tendsto (fun t => ∫ x in Ω, (u (x, t) - k * φ (x, t₀)) ^ 2) (𝓝[>] t₀) (𝓝 0) := by
    refine tendsto_integral_sq_of_eLpNorm ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((huc t ht).sub hg₀c).mono subset_closure).aestronglyMeasurable hΩo.measurableSet
    · refine hu.2.2.2.congr fun t => eLpNorm_congr_ae ?_
      filter_upwards [hk] with x hx
      rw [hx]
  -- the uniform part, by dominated convergence
  have hT2 : Tendsto (fun t => ∫ x in Ω, 2 * (ψ (x, t) / φ (x, t)) *
      (k * φ (x, t₀) - k * φ (x, t)) ^ 2) (𝓝[>] t₀) (𝓝 0) := by
    obtain ⟨B, hB⟩ := exists_bound_window hΩb hDc (subset_univ (Icc t₀ (t₀ + 1)))
    have h0 : (0 : ℝ) = ∫ _x in Ω, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      (integrable_const B) ?_
    · exact Eventually.of_forall fun t =>
        ((continuousOn_slice hDc (mem_univ t)).mono subset_closure).aestronglyMeasurable
          hΩo.measurableSet
    · filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + 1 by linarith)] with t ht
      rw [ae_restrict_iff' hΩo.measurableSet]
      exact Eventually.of_forall fun x hx =>
        (Real.norm_eq_abs _).trans_le (hB x (subset_closure hx) t ⟨ht.1.le, ht.2.le⟩)
    · rw [ae_restrict_iff' hΩo.measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      obtain ⟨φT, φD1, φD2, -, -, -, hφT⟩ := h418.1.2.2
      obtain ⟨ψT, ψD1, ψD2, -, -, -, hψT⟩ := h419.1.2.2
      have h1 := (hψT (x, t₀) ⟨hx, mem_univ _⟩).1.continuousAt
      have h2 := (hφT (x, t₀) ⟨hx, mem_univ _⟩).1.continuousAt
      have hne := hφne (x, t₀) ⟨subset_closure hx, mem_univ _⟩
      have h3 : ContinuousAt (fun s => 2 * (ψ (x, s) / φ (x, s)) *
          (k * φ (x, t₀) - k * φ (x, s)) ^ 2) t₀ :=
        (continuousAt_const.mul (h1.div h2 hne)).mul
          ((continuousAt_const.sub (continuousAt_const.mul h2)).pow 2)
      have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₀))
      simpa using h4
  -- squeeze
  have hup := (hT1.const_mul (2 * M)).add hT2
  rw [mul_zero, zero_add] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine setIntegral_nonneg hΩo.measurableSet fun x hx => ?_
    have := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    positivity
  · filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + 1 by linarith)] with t ht
    have ht0 : t₀ < t := ht.1
    have hφs := continuousOn_slice hφc (mem_univ t)
    have hψs := continuousOn_slice hψc (mem_univ t)
    have hi0 : IntegrableOn (fun x => ψ (x, t) * φ (x, t) * (u (x, t) / φ (x, t) - k) ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hΩb ((hψs.mul hφs).mul
        (((huc t ht0).div hφs fun y hy => hφne (y, t) ⟨hy, mem_univ _⟩).sub
          continuousOn_const |>.pow 2))
    have hi1 : IntegrableOn (fun x => 2 * M * (u (x, t) - k * φ (x, t₀)) ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hΩb
        (continuousOn_const.mul (((huc t ht0).sub hg₀c).pow 2))
    have hi2 : IntegrableOn (fun x => 2 * (ψ (x, t) / φ (x, t)) *
        (k * φ (x, t₀) - k * φ (x, t)) ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hΩb (continuousOn_slice hDc (mem_univ t))
    rw [← integral_const_mul, ← integral_add hi1 hi2]
    refine setIntegral_mono_on hi0 (hi1.add hi2) hΩo.measurableSet fun x hx => ?_
    have hψx := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have hφx := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have hqM : ψ (x, t) / φ (x, t) ≤ M :=
      (le_abs_self _).trans (hM x (subset_closure hx) t ⟨ht.1.le, ht.2.le⟩)
    have hq0 : 0 ≤ ψ (x, t) / φ (x, t) := by positivity
    set U := u (x, t)
    set G₀ := k * φ (x, t₀)
    have he : ψ (x, t) * φ (x, t) * (U / φ (x, t) - k) ^ 2 =
        ψ (x, t) / φ (x, t) * (U - k * φ (x, t)) ^ 2 := by
      field_simp
    have hsq : (U - k * φ (x, t)) ^ 2 ≤ 2 * (U - G₀) ^ 2 + 2 * (G₀ - k * φ (x, t)) ^ 2 := by
      nlinarith [sq_nonneg (U - G₀ - (G₀ - k * φ (x, t)))]
    rw [he]
    calc ψ (x, t) / φ (x, t) * (U - k * φ (x, t)) ^ 2
        ≤ ψ (x, t) / φ (x, t) * (2 * (U - G₀) ^ 2 + 2 * (G₀ - k * φ (x, t)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hq0
      _ = 2 * (U - G₀) ^ 2 * (ψ (x, t) / φ (x, t)) +
          2 * (ψ (x, t) / φ (x, t)) * (G₀ - k * φ (x, t)) ^ 2 := by ring
      _ ≤ 2 * (U - G₀) ^ 2 * M + 2 * (ψ (x, t) / φ (x, t)) * (G₀ - k * φ (x, t)) ^ 2 := by
          gcongr
      _ = 2 * M * (U - G₀) ^ 2 + 2 * (ψ (x, t) / φ (x, t)) * (G₀ - k * φ (x, t)) ^ 2 := by
          ring

/-- **Forward invariance of `X¹(t)`:** if `u₀ = kφ(·, t₀)` a.e. in `Ω`, then
`u(·, t) = kφ(·, t)` in `Ω` for every `t > t₀`. -/
theorem eq_const_mul_of_ae_eq {β : ℝ} {Ω : Set E}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ}
    {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {k : ℝ}
    (hk : ∀ᵐ x ∂(volume.restrict Ω), u₀ x = k * φ (x, t₀)) {t : ℝ} (ht : t₀ < t) :
    ∀ x ∈ Ω, u (x, t) = k * φ (x, t) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hanti := entropy_sub_sq_antitoneOn hΩ hA h418 h419 hu k
  have hlim := tendsto_entropy_sub_sq hΩ hA h418 h419 hu hk
  have hle : (∫ x in Ω, ψ (x, t) * φ (x, t) * (u (x, t) / φ (x, t) - k) ^ 2) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hanti (show s ∈ Ioi t₀ from hs.1) (show t ∈ Ioi t₀ from ht) hs.2.le
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  have hφne : ∀ y ∈ closure Ω, φ (y, t) ≠ 0 := fun y hy => (hφpos (y, t) ⟨hy, mem_univ _⟩).ne'
  have hφs := continuousOn_slice h418.1.2.1 (mem_univ t)
  have hψs := continuousOn_slice h419.1.2.1 (mem_univ t)
  have hus := continuousOn_slice hu.1.2.1 (show t ∈ Ioi t₀ from ht)
  have hFc : ContinuousOn (fun x => ψ (x, t) * φ (x, t) * (u (x, t) / φ (x, t) - k) ^ 2)
      (closure Ω) :=
    (hψs.mul hφs).mul (((hus.div hφs hφne).sub continuousOn_const).pow 2)
  have hF0 : ∀ x ∈ Ω, 0 ≤ ψ (x, t) * φ (x, t) * (u (x, t) / φ (x, t) - k) ^ 2 := by
    intro x hx
    have := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    positivity
  have hEq : (∫ x in Ω, ψ (x, t) * φ (x, t) * (u (x, t) / φ (x, t) - k) ^ 2) = 0 :=
    le_antisymm hle (setIntegral_nonneg hΩo.measurableSet hF0)
  have hnn : 0 ≤ᵐ[volume.restrict Ω]
      fun x => ψ (x, t) * φ (x, t) * (u (x, t) / φ (x, t) - k) ^ 2 := by
    rw [EventuallyLE, ae_restrict_iff' hΩo.measurableSet]
    exact Eventually.of_forall fun x hx => hF0 x hx
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
    (integrableOn_of_continuousOn_closure hΩb hFc)).mp hEq
  have hon := Measure.eqOn_open_of_ae_eq hae hΩo (hFc.mono subset_closure) continuousOn_const
  intro x hx
  have h0 : ψ (x, t) * φ (x, t) * (u (x, t) / φ (x, t) - k) ^ 2 = 0 := hon hx
  have hψx := (hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩).ne'
  have hφx := (hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩).ne'
  have h1 : (u (x, t) / φ (x, t) - k) ^ 2 = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (mul_ne_zero hψx hφx)
    · exact h
  have h2 : u (x, t) / φ (x, t) = k := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  rw [div_eq_iff hφx] at h2
  exact h2

end ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

end
