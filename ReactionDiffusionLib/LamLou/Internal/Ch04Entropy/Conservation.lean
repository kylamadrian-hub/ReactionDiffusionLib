/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.HasDeriv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conservation of `∫_Ω ψ u` and the splitting `L² = X¹(t) ⊕ X²(t)` (Lam–Lou, Theorem 4.2.2(2))

* `integral_psi_mul_eq`: for a classical solution `u` of (4.23), `t ↦ ∫_Ω ψ(x,t)u(x,t) dx` is
  constant on `(t₀, ∞)` (the entropy identity with `G(s) = s`, whose `G''` vanishes).
* `existsUnique_decomp`: every `f ∈ L²(Ω)` has exactly one `k` with `∫_Ω ψ(t)(f − kφ(t)) = 0`,
  namely `k = ∫_Ω ψ(t) f` (since `∫_Ω φψ = 1`).

The other pieces of the proof of `lamlou_thm_4_2_2_decomposition` are in
`Internal/Ch04Decomp`: the limit `t ↓ t₀` of `∫_Ω ψ(t)u(t)` from the `L²` initial trace and the
`X²` invariance (`Ch04Decomp.Invariance`), and the `X¹` invariance by `L²` stability through the
entropy with `G(s) = (s − k)²` (`Ch04Decomp.Stability`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

open MeasureTheory Set Filter Topology TauCeti.PDE

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `t ↦ ∫_Ω ψ u` has derivative `0` at every `t > t₀`. -/
theorem integral_psi_mul_hasDerivAt {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun s => ∫ x in Ω, ψ (x, s) * u (x, s)) 0 t := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have h := entropy_hasDerivAt hΩ hA h418 h419 hu (G := id) contDiff_id ht
  have hd2 : deriv (deriv (id : ℝ → ℝ)) = fun _ => 0 := by
    funext s
    simp
  simp only [hd2, id, mul_zero, zero_mul, integral_zero, neg_zero] at h
  convert h using 1
  funext s
  refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
  have hne : φ (x, s) ≠ 0 := (h418.2.2.2.2.1 (x, s) ⟨subset_closure hx, mem_univ _⟩).ne'
  field_simp

/-- **Conservation:** `∫_Ω ψ(x,t)u(x,t) dx` is the same at any two times `t₁, t₂ > t₀`. -/
theorem integral_psi_mul_eq {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {t₁ t₂ : ℝ} (h₁ : t₀ < t₁)
    (h₂ : t₀ < t₂) :
    ∫ x in Ω, ψ (x, t₁) * u (x, t₁) = ∫ x in Ω, ψ (x, t₂) * u (x, t₂) := by
  have hd := fun t (ht : t₀ < t) => integral_psi_mul_hasDerivAt hΩ hA h418 h419 hu ht
  have hc : ContinuousOn (fun s => ∫ x in Ω, ψ (x, s) * u (x, s)) (Ioi t₀) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdo : DifferentiableOn ℝ (fun s => ∫ x in Ω, ψ (x, s) * u (x, s)) (interior (Ioi t₀)) := by
    rw [interior_Ioi]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ioi t₀) hc hdo fun t ht => by
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ioi t₀) hc hdo fun t ht => by
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
  rcases le_total t₁ t₂ with h | h
  · exact le_antisymm (hmono h₁ h₂ h) (hanti h₁ h₂ h)
  · exact le_antisymm (hanti h₂ h₁ h) (hmono h₂ h₁ h)

/-- **`L²(Ω) = X¹(t) ⊕ X²(t)`** in the encoding of `lamlou_thm_4_2_2_decomposition`. -/
theorem existsUnique_decomp {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) (t : ℝ) (f : E → ℝ)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃! k : ℝ, (∫ x in Ω, ψ (x, t) * (f x - k * φ (x, t))) = 0 := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hψc : ContinuousOn (fun x => ψ (x, t)) (closure Ω) :=
    continuousOn_slice h419.1.2.1 (mem_univ t)
  have hφc : ContinuousOn (fun x => φ (x, t)) (closure Ω) :=
    continuousOn_slice h418.1.2.1 (mem_univ t)
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hψc
  have hfi : Integrable f (volume.restrict Ω) := hf.integrable (by norm_num)
  have hψf : Integrable (fun x => ψ (x, t) * f x) (volume.restrict Ω) := by
    refine hfi.bdd_mul (c := C)
      ((hψc.mono subset_closure).aestronglyMeasurable hΩo.measurableSet) ?_
    rw [ae_restrict_iff' hΩo.measurableSet]
    exact Eventually.of_forall fun x hx => hC x (subset_closure hx)
  have hψφ : Integrable (fun x => ψ (x, t) * φ (x, t)) (volume.restrict Ω) :=
    integrableOn_of_continuousOn_closure hΩb (hψc.mul hφc)
  have h1 : ∫ x in Ω, φ (x, t) * ψ (x, t) = 1 := h419.2.2.2.1 t
  have hkey : ∀ k : ℝ, (∫ x in Ω, ψ (x, t) * (f x - k * φ (x, t))) =
      (∫ x in Ω, ψ (x, t) * f x) - k := fun k => by
    have : (fun x => ψ (x, t) * (f x - k * φ (x, t))) =
        fun x => ψ (x, t) * f x - k * (ψ (x, t) * φ (x, t)) := by
      funext x; ring
    rw [this, integral_sub hψf (hψφ.const_mul k), integral_const_mul]
    have h1' : ∫ x in Ω, ψ (x, t) * φ (x, t) = 1 := by
      rw [← h1]; congr 1; funext x; ring
    rw [h1', mul_one]
  refine ⟨∫ x in Ω, ψ (x, t) * f x, (hkey _).trans (sub_self _), fun k hk => ?_⟩
  have h2 := (hkey k).symm.trans hk
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

end
