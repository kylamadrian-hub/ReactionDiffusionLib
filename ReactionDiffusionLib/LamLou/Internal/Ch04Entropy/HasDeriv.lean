/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.SliceIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.ContinuousOn

/-!
# Time derivative of the generalized relative entropy (Lam–Lou, (4.32))

For the triple `(φ, ψ, H)` of (4.18)–(4.19), a classical solution `u` of (4.23) and `G ∈ C²`,
`t ↦ ∫_Ω ψφG(u/φ) dx` is differentiable at every `t > t₀` with derivative
`−∫_Ω ψφG''(u/φ) a^{ij}∂_i(u/φ)∂_j(u/φ) dx`. The derivative is moved under the integral by
dominated differentiation (all time-derivative fields are continuous on the compact set
`Ω̄ × [t − δ, t + δ]`), then `slice_identity` applies. No convexity of `G`, no positivity of `u`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.entropy_hasDerivAt`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

open MeasureTheory Set Filter Topology TauCeti.PDE

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **(4.32) for any `G ∈ C²` and any classical solution `u` of (4.23).** -/
theorem entropy_hasDerivAt {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun s => ∫ x in Ω, ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s)))
      (-∫ x in Ω, ψ (x, t) * φ (x, t) * deriv (deriv G) (u (x, t) / φ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => u (y, t) / φ (y, t)) x (EuclideanSpace.single j 1)) t := by
  rw [← slice_identity hΩ hA h418 h419 hu hG ht]
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨hφC21, -, -, -, hφpos, -⟩ := h418
  obtain ⟨hψC21, -, -, -, -⟩ := h419
  obtain ⟨huC21, -, -, -⟩ := hu
  obtain ⟨φT, φD1, φD2, hφTc, -, -, hφT⟩ := hφC21.2.2
  obtain ⟨ψT, ψD1, ψD2, hψTc, -, -, hψT⟩ := hψC21.2.2
  obtain ⟨uT, uD1, uD2, huTc, -, -, huT⟩ := huC21.2.2
  have hG1 : ContDiff ℝ 1 (deriv G) := (contDiff_succ_iff_deriv.mp hG).2.2
  have hGd : ∀ s, HasDerivAt G (deriv G s) s := fun s =>
    ((hG.differentiable (by norm_num)) s).hasDerivAt
  have hGc : Continuous G := hG.continuous
  have hG1c : Continuous (deriv G) := hG1.continuous
  set δ : ℝ := (t - t₀) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  -- the closed time window stays in `(t₀, ∞)`
  have hwin : ∀ s ∈ Icc (t - δ) (t + δ), t₀ < s := fun s hs => by
    have := hs.1; rw [hδ] at this; linarith
  set S : Set (E × ℝ) := closure Ω ×ˢ Icc (t - δ) (t + δ)
  have hSK : IsCompact S := hK.prod isCompact_Icc
  have hSsub : S ⊆ closure Ω ×ˢ Ioi t₀ := fun X hX => ⟨hX.1, hwin X.2 hX.2⟩
  have hSsubU : S ⊆ closure Ω ×ˢ (univ : Set ℝ) := fun X hX => ⟨hX.1, mem_univ _⟩
  have hφne : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), φ X ≠ 0 := fun X hX => (hφpos X hX).ne'
  -- the time-derivative integrand, with fields
  set Ef : E × ℝ → ℝ := fun X => ψT X * φ X * G (u X / φ X) + ψ X * φT X * G (u X / φ X) +
    ψ X * φ X * (deriv G (u X / φ X) * ((uT X * φ X - u X * φT X) / φ X ^ 2)) with hEfdef
  have hEfc : ContinuousOn Ef S := by
    have hφc := hφC21.2.1.mono hSsubU
    have hψc := hψC21.2.1.mono hSsubU
    have huc := huC21.2.1.mono hSsub
    have hφTc' := hφTc.mono hSsubU
    have hψTc' := hψTc.mono hSsubU
    have huTc' := huTc.mono hSsub
    have hne : ∀ X ∈ S, φ X ≠ 0 := fun X hX => hφne X (hSsubU hX)
    have hw := huc.div hφc hne
    exact (((hψTc'.mul hφc).mul (hGc.comp_continuousOn hw)).add
      ((hψc.mul hφTc').mul (hGc.comp_continuousOn hw))).add
      ((hψc.mul hφc).mul ((hG1c.comp_continuousOn hw).mul
        (((huTc'.mul hφc).sub (huc.mul hφTc')).div (hφc.pow 2)
          fun X hX => pow_ne_zero 2 (hne X hX))))
  obtain ⟨C, hC⟩ := hSK.exists_bound_of_continuousOn hEfc
  -- the derivative of the integrand in time
  have hderiv : ∀ x ∈ Ω, ∀ s, t₀ < s →
      HasDerivAt (fun s => ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) (Ef (x, s)) s := by
    intro x hx s hs
    have h1 : HasDerivAt (fun s => ψ (x, s)) (ψT (x, s)) s := (hψT (x, s) ⟨hx, mem_univ _⟩).1
    have h2 : HasDerivAt (fun s => φ (x, s)) (φT (x, s)) s := (hφT (x, s) ⟨hx, mem_univ _⟩).1
    have h3 : HasDerivAt (fun s => u (x, s)) (uT (x, s)) s := (huT (x, s) ⟨hx, hs⟩).1
    have hne : φ (x, s) ≠ 0 := hφne (x, s) ⟨subset_closure hx, mem_univ _⟩
    have h4 := (hGd (u (x, s) / φ (x, s))).comp s (HasDerivAt.div h3 h2 hne)
    have := (h1.mul h2).mul h4
    convert this using 1
    · rfl
    · rw [hEfdef]
      simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
      ring
  have hball : ∀ s ∈ Metric.ball t δ, s ∈ Icc (t - δ) (t + δ) := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hFcont : ∀ s, t₀ < s → ContinuousOn
      (fun x => ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s))) (closure Ω) := fun s hs => by
    have hφs := continuousOn_slice hφC21.2.1 (mem_univ s)
    have hψs := continuousOn_slice hψC21.2.1 (mem_univ s)
    have hus := continuousOn_slice huC21.2.1 (show s ∈ Ioi t₀ from hs)
    exact (hψs.mul hφs).mul (hGc.comp_continuousOn
      (hus.div hφs fun y hy => hφne (y, s) ⟨hy, mem_univ _⟩))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s x => ψ (x, s) * φ (x, s) * G (u (x, s) / φ (x, s)))
    (F' := fun s x => deriv (fun s => ψ (x, s)) s * φ (x, s) * G (u (x, s) / φ (x, s)) +
        ψ (x, s) * deriv (fun s => φ (x, s)) s * G (u (x, s) / φ (x, s)) +
        ψ (x, s) * φ (x, s) * (deriv G (u (x, s) / φ (x, s)) *
          ((deriv (fun s => u (x, s)) s * φ (x, s) - u (x, s) * deriv (fun s => φ (x, s)) s) /
            φ (x, s) ^ 2)))
    (x₀ := t) (bound := fun _ => C) (Metric.ball_mem_nhds t hδpos)
    (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ((hFcont s hs).mono subset_closure).aestronglyMeasurable hΩo.measurableSet)
    (integrableOn_of_continuousOn_closure hΩb (hFcont t ht)) ?_ ?_ (integrable_const C) ?_
  · exact hmain.2
  · -- measurability of the derivative at `t`
    have hEq : EqOn (fun x => Ef (x, t)) (fun x => deriv (fun s => ψ (x, s)) t * φ (x, t) *
        G (u (x, t) / φ (x, t)) + ψ (x, t) * deriv (fun s => φ (x, s)) t * G (u (x, t) / φ (x, t)) +
        ψ (x, t) * φ (x, t) * (deriv G (u (x, t) / φ (x, t)) *
          ((deriv (fun s => u (x, s)) t * φ (x, t) - u (x, t) * deriv (fun s => φ (x, s)) t) /
            φ (x, t) ^ 2))) Ω := fun x hx => by
      have := hderiv x hx t ht
      simp only [(hψT (x, t) ⟨hx, mem_univ _⟩).1.deriv, (hφT (x, t) ⟨hx, mem_univ _⟩).1.deriv,
        (huT (x, t) ⟨hx, ht⟩).1.deriv, hEfdef]
    have hc : ContinuousOn (fun x => Ef (x, t)) Ω :=
      hEfc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
        ⟨subset_closure hx, by constructor <;> linarith⟩
    exact (hc.congr fun x hx => (hEq hx).symm).aestronglyMeasurable hΩo.measurableSet
  · -- the bound
    rw [ae_restrict_iff' hΩo.measurableSet]
    refine Eventually.of_forall fun x hx s hs => ?_
    have hsI := hball s hs
    have hs0 := hwin s hsI
    rw [(hψT (x, s) ⟨hx, mem_univ _⟩).1.deriv, (hφT (x, s) ⟨hx, mem_univ _⟩).1.deriv,
      (huT (x, s) ⟨hx, hs0⟩).1.deriv]
    exact hC (x, s) ⟨subset_closure hx, hsI⟩
  · -- the derivative
    rw [ae_restrict_iff' hΩo.measurableSet]
    refine Eventually.of_forall fun x hx s hs => ?_
    have hs0 := hwin s (hball s hs)
    rw [(hψT (x, s) ⟨hx, mem_univ _⟩).1.deriv, (hφT (x, s) ⟨hx, mem_univ _⟩).1.deriv,
      (huT (x, s) ⟨hx, hs0⟩).1.deriv]
    exact hderiv x hx s hs0

end ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

end
