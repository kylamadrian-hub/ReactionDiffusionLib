/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Decomp.Stability
public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.Cutoff
import ReactionDiffusionLib.LamLou.Internal.Ch04Decomp.L2Limits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Comparison with `m φ` by the relative entropy (internal, Theorem 4.2.2(3))

For the triple `(φ, ψ, H)` of (4.18)–(4.19) and a classical solution `u` of (4.23) on `(t₀, ∞)`:

* `entropy_antitoneOn_of_convex`: `∫_Ω ψφ G(u/φ)` is nonincreasing for every `G ∈ C²` with
  `G'' ≥ 0` (Lemma 4.3.1 without the positivity of `u`);
* `tendsto_entropy_init`: `∫_Ω ψφ (u/φ − u₀/φ(·, t₀))² → 0` as `t ↓ t₀` for `u₀ ∈ C(Ω̄)`;
* `comparison_init`: `u₀ ≤ m φ(·, t₀)` in `Ω` implies `u ≤ m φ` in `Ω × (t₀, ∞)`;
* `comparison_mid`: `u(·, s) ≤ m φ(·, s)` in `Ω` (`s > t₀`) implies `u ≤ m φ` in `Ω × [s, ∞)`.

Route: the entropy with the `C²` convex cut-off `G(s) = cutoffG (s − m)` (quadratic growth, so the
`L²` initial trace controls it), in place of the book's maximum principle for (4.28).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy
open ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

section

variable {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
  {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}

/-- The relative entropy `∫_Ω ψφ G(u/φ)` is nonincreasing on `(t₀, ∞)` for convex `G ∈ C²`. -/
theorem entropy_antitoneOn_of_convex (hΩ : IsSmoothConnectedDomain Ω)
    (hA : IsCoeffX β Ω a b c p0) (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hG2 : ∀ r, 0 ≤ deriv (deriv G) r) :
    AntitoneOn (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s)))
      (Ioi t₀) := by
  have hder := fun t (ht : t₀ < t) => entropy_hasDerivAt hΩ hA h418 h419 hu hG ht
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
  exact mul_nonneg (mul_nonneg (mul_nonneg h1.le h2.le) (hG2 _)) hq0

/-- **Initial trace of the relative entropy with variable centre:** for `u₀ ∈ C(Ω̄)`,
`∫_Ω ψφ(u/φ − u₀/φ(·, t₀))² → 0` as `t ↓ t₀`. -/
theorem tendsto_entropy_init (hΩ : IsSmoothConnectedDomain Ω)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (hu₀ : ContinuousOn u₀ (closure Ω)) :
    Tendsto (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) *
      (u (x, s) / φ (x, s) - u₀ x / φ (x, t₀)) ^ 2) (𝓝[>] t₀) (𝓝 0) := by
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
  set w₀ : E → ℝ := fun x => u₀ x / φ (x, t₀) with hw₀
  have hw₀c : ContinuousOn w₀ (closure Ω) :=
    hu₀.div (continuousOn_slice hφc (mem_univ t₀)) fun y hy => hφne (y, t₀) ⟨hy, mem_univ _⟩
  have hw₀c' : ContinuousOn (fun X : E × ℝ => w₀ X.1) (closure Ω ×ˢ univ) :=
    hw₀c.comp continuous_fst.continuousOn fun X hX => hX.1
  have hu₀c' : ContinuousOn (fun X : E × ℝ => u₀ X.1) (closure Ω ×ˢ univ) :=
    hu₀.comp continuous_fst.continuousOn fun X hX => hX.1
  have hDc : ContinuousOn (fun X : E × ℝ => 2 * (ψ X / φ X) * (u₀ X.1 - w₀ X.1 * φ X) ^ 2)
      (closure Ω ×ˢ univ) :=
    (continuousOn_const.mul hqc).mul ((hu₀c'.sub (hw₀c'.mul hφc)).pow 2)
  have huc : ∀ t, t₀ < t → ContinuousOn (fun x => u (x, t)) (closure Ω) := fun t ht =>
    continuousOn_slice hu.1.2.1 (show t ∈ Ioi t₀ from ht)
  -- the `L²` part
  have hT1 : Tendsto (fun t => ∫ x in Ω, (u (x, t) - u₀ x) ^ 2) (𝓝[>] t₀) (𝓝 0) := by
    refine tendsto_integral_sq_of_eLpNorm ?_ hu.2.2.2
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (((huc t ht).sub hu₀).mono subset_closure).aestronglyMeasurable hΩo.measurableSet
  -- the uniform part, by dominated convergence
  have hT2 : Tendsto (fun t => ∫ x in Ω, 2 * (ψ (x, t) / φ (x, t)) *
      (u₀ x - w₀ x * φ (x, t)) ^ 2) (𝓝[>] t₀) (𝓝 0) := by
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
          (u₀ x - w₀ x * φ (x, s)) ^ 2) t₀ :=
        (continuousAt_const.mul (h1.div h2 hne)).mul
          ((continuousAt_const.sub (continuousAt_const.mul h2)).pow 2)
      have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₀))
      have h5 : u₀ x - w₀ x * φ (x, t₀) = 0 := by
        rw [hw₀]
        simp only
        rw [div_mul_cancel₀ _ hne, sub_self]
      rw [h5] at h4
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
    have hi0 : IntegrableOn (fun x => ψ (x, t) * φ (x, t) *
        (u (x, t) / φ (x, t) - u₀ x / φ (x, t₀)) ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hΩb ((hψs.mul hφs).mul
        (((huc t ht0).div hφs fun y hy => hφne (y, t) ⟨hy, mem_univ _⟩).sub
          hw₀c |>.pow 2))
    have hi1 : IntegrableOn (fun x => 2 * M * (u (x, t) - u₀ x) ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hΩb
        (continuousOn_const.mul (((huc t ht0).sub hu₀).pow 2))
    have hi2 : IntegrableOn (fun x => 2 * (ψ (x, t) / φ (x, t)) *
        (u₀ x - w₀ x * φ (x, t)) ^ 2) Ω :=
      integrableOn_of_continuousOn_closure hΩb (continuousOn_slice hDc (mem_univ t))
    rw [← integral_const_mul, ← integral_add hi1 hi2]
    refine setIntegral_mono_on hi0 (hi1.add hi2) hΩo.measurableSet fun x hx => ?_
    have hψx := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have hφx := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have hqM : ψ (x, t) / φ (x, t) ≤ M :=
      (le_abs_self _).trans (hM x (subset_closure hx) t ⟨ht.1.le, ht.2.le⟩)
    have hq0 : 0 ≤ ψ (x, t) / φ (x, t) := by positivity
    set U := u (x, t)
    set W := w₀ x
    set U₀ := u₀ x
    have he : ψ (x, t) * φ (x, t) * (U / φ (x, t) - W) ^ 2 =
        ψ (x, t) / φ (x, t) * (U - W * φ (x, t)) ^ 2 := by
      field_simp
    have hsq : (U - W * φ (x, t)) ^ 2 ≤ 2 * (U - U₀) ^ 2 + 2 * (U₀ - W * φ (x, t)) ^ 2 := by
      nlinarith [sq_nonneg (U - U₀ - (U₀ - W * φ (x, t)))]
    change ψ (x, t) * φ (x, t) * (U / φ (x, t) - W) ^ 2 ≤ _
    rw [he]
    calc ψ (x, t) / φ (x, t) * (U - W * φ (x, t)) ^ 2
        ≤ ψ (x, t) / φ (x, t) * (2 * (U - U₀) ^ 2 + 2 * (U₀ - W * φ (x, t)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hq0
      _ = 2 * (U - U₀) ^ 2 * (ψ (x, t) / φ (x, t)) +
          2 * (ψ (x, t) / φ (x, t)) * (U₀ - W * φ (x, t)) ^ 2 := by ring
      _ ≤ 2 * (U - U₀) ^ 2 * M + 2 * (ψ (x, t) / φ (x, t)) * (U₀ - W * φ (x, t)) ^ 2 := by
          gcongr
      _ = 2 * M * (U - U₀) ^ 2 + 2 * (ψ (x, t) / φ (x, t)) * (U₀ - W * φ (x, t)) ^ 2 := by
          ring

/-- A nonpositive entropy with `G ≥ 0` forces `G(u/φ) = 0` in `Ω`. -/
theorem eq_zero_of_entropy_nonpos (hΩ : IsSmoothConnectedDomain Ω)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {G : ℝ → ℝ} (hGc : Continuous G)
    (hG0 : ∀ r, 0 ≤ G r) {t : ℝ} (ht : t₀ < t)
    (hle : (∫ x in Ω, ψ (x, t) * φ (x, t) * G (u (x, t) / φ (x, t))) ≤ 0) :
    ∀ x ∈ Ω, G (u (x, t) / φ (x, t)) = 0 := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  have hφne : ∀ y ∈ closure Ω, φ (y, t) ≠ 0 := fun y hy => (hφpos (y, t) ⟨hy, mem_univ _⟩).ne'
  have hφs := continuousOn_slice h418.1.2.1 (mem_univ t)
  have hψs := continuousOn_slice h419.1.2.1 (mem_univ t)
  have hus := continuousOn_slice hu.1.2.1 (show t ∈ Ioi t₀ from ht)
  have hFc : ContinuousOn (fun x => ψ (x, t) * φ (x, t) * G (u (x, t) / φ (x, t)))
      (closure Ω) :=
    (hψs.mul hφs).mul (hGc.comp_continuousOn (hus.div hφs hφne))
  have hF0 : ∀ x ∈ Ω, 0 ≤ ψ (x, t) * φ (x, t) * G (u (x, t) / φ (x, t)) := by
    intro x hx
    have := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have := hG0 (u (x, t) / φ (x, t))
    positivity
  have hEq : (∫ x in Ω, ψ (x, t) * φ (x, t) * G (u (x, t) / φ (x, t))) = 0 :=
    le_antisymm hle (setIntegral_nonneg hΩo.measurableSet hF0)
  have hnn : 0 ≤ᵐ[volume.restrict Ω]
      fun x => ψ (x, t) * φ (x, t) * G (u (x, t) / φ (x, t)) := by
    rw [EventuallyLE, ae_restrict_iff' hΩo.measurableSet]
    exact Eventually.of_forall fun x hx => hF0 x hx
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
    (integrableOn_of_continuousOn_closure hΩb hFc)).mp hEq
  have hon := Measure.eqOn_open_of_ae_eq hae hΩo (hFc.mono subset_closure) continuousOn_const
  intro x hx
  have h0 : ψ (x, t) * φ (x, t) * G (u (x, t) / φ (x, t)) = 0 := hon hx
  have hψx := (hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩).ne'
  have hφx := (hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩).ne'
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (mul_ne_zero hψx hφx)
  · exact h

/-- **Comparison from the initial time.** If `u₀ ∈ C(Ω̄)` and `u₀ ≤ m φ(·, t₀)` in `Ω`, then
`u ≤ m φ` in `Ω × (t₀, ∞)`. -/
theorem comparison_init (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (hu₀ : ContinuousOn u₀ (closure Ω)) {m : ℝ} (hm : ∀ y ∈ Ω, u₀ y ≤ m * φ (y, t₀))
    {t : ℝ} (ht : t₀ < t) : ∀ x ∈ Ω, u (x, t) ≤ m * φ (x, t) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  have hφc := h418.1.2.1
  have hψc := h419.1.2.1
  set G : ℝ → ℝ := fun s => cutoffG (s - m) with hGdef
  have hG : ContDiff ℝ 2 G := contDiff_cutoffG_sub m
  have hanti := entropy_antitoneOn_of_convex hΩ hA h418 h419 hu hG fun r => by
    rw [hGdef, deriv_deriv_cutoffG_sub]; exact ramp_nonneg _
  have hlim := tendsto_entropy_init hΩ h418 h419 hu hu₀
  have hw : ∀ x ∈ Ω, u₀ x / φ (x, t₀) ≤ m := fun x hx => by
    rw [div_le_iff₀ (hφpos _ ⟨subset_closure hx, mem_univ _⟩)]
    exact hm x hx
  -- the entropy tends to `0` at `t₀`
  have hlim' : Tendsto (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s)))
      (𝓝[>] t₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine setIntegral_nonneg hΩo.measurableSet fun x hx => ?_
      have := hψpos (x, s) ⟨subset_closure hx, mem_univ _⟩
      have := hφpos (x, s) ⟨subset_closure hx, mem_univ _⟩
      have := cutoffG_nonneg (u (x, s) / φ (x, s) - m)
      positivity
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : t₀ < s := hs
      have hφs := continuousOn_slice hφc (mem_univ s)
      have hψs := continuousOn_slice hψc (mem_univ s)
      have hus := continuousOn_slice hu.1.2.1 (show s ∈ Ioi t₀ from hs')
      have hφne : ∀ y ∈ closure Ω, φ (y, s) ≠ 0 := fun y hy =>
        (hφpos (y, s) ⟨hy, mem_univ _⟩).ne'
      have hφ0ne : ∀ y ∈ closure Ω, φ (y, t₀) ≠ 0 := fun y hy =>
        (hφpos (y, t₀) ⟨hy, mem_univ _⟩).ne'
      have hw₀c : ContinuousOn (fun x => u₀ x / φ (x, t₀)) (closure Ω) :=
        hu₀.div (continuousOn_slice hφc (mem_univ t₀)) hφ0ne
      refine setIntegral_mono_on
        (integrableOn_of_continuousOn_closure hΩb ((hψs.mul hφs).mul
          (contDiff_cutoffG.continuous.comp_continuousOn
            ((hus.div hφs hφne).sub continuousOn_const))))
        (integrableOn_of_continuousOn_closure hΩb ((hψs.mul hφs).mul
          (((hus.div hφs hφne).sub hw₀c).pow 2)))
        hΩo.measurableSet fun x hx => ?_
      have := hψpos (x, s) ⟨subset_closure hx, mem_univ _⟩
      have := hφpos (x, s) ⟨subset_closure hx, mem_univ _⟩
      exact mul_le_mul_of_nonneg_left (cutoffG_sub_le_sq (hw x hx)) (by positivity)
  have hle : (∫ x in Ω, ψ (x, t) * φ (x, t) * G (u (x, t) / φ (x, t))) ≤ 0 := by
    refine ge_of_tendsto hlim' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hanti (show s ∈ Ioi t₀ from hs.1) (show t ∈ Ioi t₀ from ht) hs.2.le
  have h0 := eq_zero_of_entropy_nonpos hΩ h418 h419 hu hG.continuous
    (fun r => cutoffG_nonneg _) ht hle
  intro x hx
  have h1 := cutoffG_eq_zero_iff.1 (h0 x hx)
  have hφx := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
  have h2 : u (x, t) / φ (x, t) ≤ m := by linarith
  rwa [div_le_iff₀ hφx] at h2

/-- **Comparison from an interior time.** If `t₀ < s` and `u(·, s) ≤ m φ(·, s)` in `Ω`, then
`u ≤ m φ` in `Ω × [s, ∞)`. -/
theorem comparison_mid (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {m s : ℝ} (hs : t₀ < s)
    (hm : ∀ y ∈ Ω, u (y, s) ≤ m * φ (y, s)) {t : ℝ} (ht : s ≤ t) :
    ∀ x ∈ Ω, u (x, t) ≤ m * φ (x, t) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hφpos := h418.2.2.2.2.1
  set G : ℝ → ℝ := fun s => cutoffG (s - m) with hGdef
  have hG : ContDiff ℝ 2 G := contDiff_cutoffG_sub m
  have hanti := entropy_antitoneOn_of_convex hΩ hA h418 h419 hu hG fun r => by
    rw [hGdef, deriv_deriv_cutoffG_sub]; exact ramp_nonneg _
  have hEs : (∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) = 0 := by
    rw [setIntegral_congr_fun hΩo.measurableSet (g := fun _ => (0 : ℝ)) fun x hx => ?_]
    · simp
    · have hφx := hφpos (x, s) ⟨subset_closure hx, mem_univ _⟩
      have h1 : u (x, s) / φ (x, s) - m ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hφx]; exact hm x hx
      simp only [hGdef, cutoffG_of_nonpos h1, mul_zero]
  have hts : t₀ < t := hs.trans_le ht
  have hle : (∫ x in Ω, ψ (x, t) * φ (x, t) * G (u (x, t) / φ (x, t))) ≤ 0 :=
    hEs ▸ hanti (show s ∈ Ioi t₀ from hs) (show t ∈ Ioi t₀ from hts) ht
  have h0 := eq_zero_of_entropy_nonpos hΩ h418 h419 hu hG.continuous
    (fun r => cutoffG_nonneg _) hts hle
  intro x hx
  have h1 := cutoffG_eq_zero_iff.1 (h0 x hx)
  have hφx := hφpos (x, t) ⟨subset_closure hx, mem_univ _⟩
  have h2 : u (x, t) / φ (x, t) ≤ m := by linarith
  rwa [div_le_iff₀ hφx] at h2

end

end ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

end
