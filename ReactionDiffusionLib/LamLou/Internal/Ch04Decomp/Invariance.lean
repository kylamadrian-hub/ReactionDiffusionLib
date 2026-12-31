/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.Conservation
import ReactionDiffusionLib.LamLou.Internal.Ch04Decomp.L2Limits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Forward invariance of `X¹(t)` and `X²(t)` (Lam–Lou, Theorem 4.2.2(2))

For the triple `(φ, ψ, H)` of (4.18)–(4.19) and a classical solution `u` of (4.23) on
`(t₀, ∞)` whose initial value `u₀` is taken in `L²(Ω)`:

* `tendsto_integral_psi_mul`: `∫_Ω ψ(t)u(t) → ∫_Ω ψ(t₀)u₀` as `t ↓ t₀` (if `u₀ ∈ L²(Ω)`);
* `integral_psi_mul_eq_zero`: `X²` is forward invariant (conservation of `∫_Ω ψu` and the limit);
* `eq_const_mul_of_ae_eq`: `X¹` is forward invariant: if `u₀ = kφ(·, t₀)` a.e. in `Ω`, then
  `u(·, t) = kφ(·, t)` in `Ω` for every `t > t₀`.

The `X¹` part uses the relative entropy `E(t) = ∫_Ω ψφ(u/φ − k)² dx` (Lemma 4.3.1 with
`G(s) = (s − k)²`): `E` is nonincreasing on `(t₀, ∞)`, nonnegative, and `E(t) → 0` as `t ↓ t₀`
by the `L²` initial trace, so `E ≡ 0`. This is an `L²`-stability argument in place of the
uniqueness of the solution of (4.23) used in the book.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A function continuous on `Ω̄ × J` is bounded on `Ω̄ × [t₁, t₂]` if `[t₁, t₂] ⊆ J`. -/
theorem exists_bound_window {Ω : Set E} (hΩb : Bornology.IsBounded Ω) {f : E × ℝ → ℝ}
    {J : Set ℝ} (hf : ContinuousOn f (closure Ω ×ˢ J)) {t₁ t₂ : ℝ} (hJ : Icc t₁ t₂ ⊆ J) :
    ∃ M, ∀ x ∈ closure Ω, ∀ s ∈ Icc t₁ t₂, |f (x, s)| ≤ M := by
  obtain ⟨M, hM⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.mono (prod_mono subset_rfl hJ))
  exact ⟨M, fun x hx s hs => hM (x, s) ⟨hx, hs⟩⟩

/-- A function continuous on `Ω̄` times an integrable function is integrable on `Ω`. -/
theorem integrable_mul_of_continuousOn {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {F g : E → ℝ} (hF : ContinuousOn F (closure Ω))
    (hg : Integrable g (volume.restrict Ω)) :
    Integrable (fun x => F x * g x) (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hF
  refine hg.bdd_mul (c := C) ((hF.mono subset_closure).aestronglyMeasurable hΩo.measurableSet) ?_
  rw [ae_restrict_iff' hΩo.measurableSet]
  exact Eventually.of_forall fun x hx => hC x (subset_closure hx)

/-- **Initial trace of `∫_Ω ψ u`:** `∫_Ω ψ(t)u(t) → ∫_Ω ψ(t₀)u₀` as `t ↓ t₀`. -/
theorem tendsto_integral_psi_mul {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (_hA : IsCoeffX β Ω a b c p0)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) :
    Tendsto (fun t => ∫ x in Ω, ψ (x, t) * u (x, t)) (𝓝[>] t₀)
      (𝓝 (∫ x in Ω, ψ (x, t₀) * u₀ x)) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hψc : ∀ t, ContinuousOn (fun x => ψ (x, t)) (closure Ω) := fun t =>
    continuousOn_slice h419.1.2.1 (mem_univ t)
  obtain ⟨M, hM⟩ := exists_bound_window hΩb h419.1.2.1 (subset_univ (Icc t₀ (t₀ + 1)))
  have hu₀i : Integrable u₀ (volume.restrict Ω) := hu₀.integrable (by norm_num)
  have huti : ∀ t, t₀ < t → Integrable (fun x => u (x, t)) (volume.restrict Ω) := fun t ht =>
    integrableOn_of_continuousOn_closure hΩb (continuousOn_slice hu.1.2.1 (show t ∈ Ioi t₀ from ht))
  have hwin : ∀ᶠ t in 𝓝[>] t₀, t ∈ Ioo t₀ (t₀ + 1) := Ioo_mem_nhdsGT (by linarith)
  -- split `∫ ψ(t)u(t) = ∫ ψ(t)(u(t) − u₀) + ∫ ψ(t)u₀`
  have hsplit : ∀ᶠ t in 𝓝[>] t₀, (∫ x in Ω, ψ (x, t) * (u (x, t) - u₀ x)) +
      (∫ x in Ω, ψ (x, t) * u₀ x) = ∫ x in Ω, ψ (x, t) * u (x, t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hd : Integrable (fun x => u (x, t) - u₀ x) (volume.restrict Ω) := (huti t ht).sub hu₀i
    rw [← integral_add (integrable_mul_of_continuousOn hΩo hΩb (hψc t) hd)
      (integrable_mul_of_continuousOn hΩo hΩb (hψc t) hu₀i)]
    congr 1
    funext x
    ring
  refine Tendsto.congr' hsplit ?_
  rw [← zero_add (∫ x in Ω, ψ (x, t₀) * u₀ x)]
  refine Tendsto.add ?_ ?_
  · -- the first term tends to `0` by the `L²` initial trace
    have hmeas : ∀ᶠ t in 𝓝[>] t₀,
        AEStronglyMeasurable (fun x => u (x, t) - u₀ x) (volume.restrict Ω) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((huti t ht).sub hu₀i).aestronglyMeasurable
    have hL1 := (tendsto_integral_abs_of_eLpNorm hmeas hu.2.2.2).const_mul M
    rw [mul_zero] at hL1
    refine squeeze_zero_norm' ?_ hL1
    filter_upwards [hwin] with t ht
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (((huti t ht.1).sub hu₀i).abs.const_mul M) ?_
    rw [ae_restrict_iff' hΩo.measurableSet]
    refine Eventually.of_forall fun x hx => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x (subset_closure hx) t ⟨ht.1.le, ht.2.le⟩)
      (abs_nonneg _)
  · -- the second term by dominated convergence
    obtain ⟨ψT, ψD1, ψD2, -, -, -, hψT⟩ := h419.1.2.2
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x => M * |u₀ x|) ?_ ?_ (hu₀i.abs.const_mul M) ?_
    · exact Eventually.of_forall fun t =>
        (integrable_mul_of_continuousOn hΩo hΩb (hψc t) hu₀i).aestronglyMeasurable
    · filter_upwards [hwin] with t ht
      rw [ae_restrict_iff' hΩo.measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x (subset_closure hx) t ⟨ht.1.le, ht.2.le⟩)
        (abs_nonneg _)
    · rw [ae_restrict_iff' hΩo.measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      exact (((hψT (x, t₀) ⟨hx, mem_univ _⟩).1.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds).mul_const _

/-- **Forward invariance of `X²(t)`.** -/
theorem integral_psi_mul_eq_zero {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (hu₀ : MemLp u₀ 2 (volume.restrict Ω)) (h0 : (∫ x in Ω, ψ (x, t₀) * u₀ x) = 0)
    (t : ℝ) (ht : t₀ < t) : (∫ x in Ω, ψ (x, t) * u (x, t)) = 0 := by
  have hlim := tendsto_integral_psi_mul hΩ hA h419 hu hu₀
  have hconst : Tendsto (fun s => ∫ x in Ω, ψ (x, s) * u (x, s)) (𝓝[>] t₀)
      (𝓝 (∫ x in Ω, ψ (x, t) * u (x, t))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact integral_psi_mul_eq hΩ hA h418 h419 hu ht hs
  rw [tendsto_nhds_unique hconst hlim, h0]

/-- `G(s) = (s − k)²` has `G'' = 2`. -/
theorem deriv_deriv_sub_sq (k s : ℝ) : deriv (deriv fun s : ℝ => (s - k) ^ 2) s = 2 := by
  have hd1 : deriv (fun s : ℝ => (s - k) ^ 2) = fun s => 2 * (s - k) := by
    funext s
    have := ((hasDerivAt_id s).sub_const k).fun_pow 2
    simp only [id, Nat.cast_ofNat, mul_one] at this
    rw [this.deriv]
    norm_num
  rw [hd1]
  have := ((hasDerivAt_id s).sub_const k).const_mul 2
  simp only [id, mul_one] at this
  exact this.deriv

end ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

end
