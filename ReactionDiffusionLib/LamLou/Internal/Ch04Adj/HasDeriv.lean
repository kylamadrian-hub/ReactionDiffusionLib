/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Adj.SliceIdentity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.ContinuousOn

/-!
# Time derivative of the relative entropy of two adjoint solutions

For `(φ, H)` of (4.18), two solutions `ψ`, `v` of (4.19) for the same `(φ, H)` and `G ∈ C²`,
`t ↦ ∫_Ω φψG(v/ψ) dx` is differentiable at every `t` with derivative
`∫_Ω φψG''(v/ψ) a^{ij}∂_i(v/ψ)∂_j(v/ψ) dx` (the sign is that of (4.32) after time reversal). The
derivative is moved under the integral by dominated differentiation, then `adj_slice_identity`
applies.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Adj.adj_entropy_hasDerivAt`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Adj

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **The entropy of two adjoint solutions is differentiable**, with derivative the dissipation. -/
theorem adj_entropy_hasDerivAt {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ ψ v : E × ℝ → ℝ} {H : ℝ → ℝ}
    (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hv : IsDivAdjointBundle Ω a b c p0 φ H v) {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in Ω, φ (x, s) * ψ (x, s) * G (v (x, s) / ψ (x, s)))
      (∫ x in Ω, φ (x, t) * ψ (x, t) * deriv (deriv G) (v (x, t) / ψ (x, t)) *
        ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single j 1)) t := by
  rw [← adj_slice_identity hΩ hA h418 h419 hv hG t]
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨hφC21, -, -, -, -, -⟩ := h418
  obtain ⟨hψC21, -, -, -, hψpos⟩ := h419
  obtain ⟨hvC21, -, -, -, -⟩ := hv
  obtain ⟨φT, φD1, φD2, hφTc, -, -, hφT⟩ := hφC21.2.2
  obtain ⟨ψT, ψD1, ψD2, hψTc, -, -, hψT⟩ := hψC21.2.2
  obtain ⟨vT, vD1, vD2, hvTc, -, -, hvT⟩ := hvC21.2.2
  have hG1 : ContDiff ℝ 1 (deriv G) := (contDiff_succ_iff_deriv.mp hG).2.2
  have hGd : ∀ s, HasDerivAt G (deriv G s) s := fun s =>
    ((hG.differentiable (by norm_num)) s).hasDerivAt
  have hGc : Continuous G := hG.continuous
  have hG1c : Continuous (deriv G) := hG1.continuous
  set S : Set (E × ℝ) := closure Ω ×ˢ Icc (t - 1) (t + 1)
  have hSK : IsCompact S := hK.prod isCompact_Icc
  have hSsubU : S ⊆ closure Ω ×ˢ (univ : Set ℝ) := fun X hX => ⟨hX.1, mem_univ _⟩
  have hψne : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), ψ X ≠ 0 := fun X hX => (hψpos X hX).ne'
  -- the time-derivative integrand, with fields
  set Ef : E × ℝ → ℝ := fun X => φT X * ψ X * G (v X / ψ X) + φ X * ψT X * G (v X / ψ X) +
    φ X * ψ X * (deriv G (v X / ψ X) * ((vT X * ψ X - v X * ψT X) / ψ X ^ 2)) with hEfdef
  have hEfc : ContinuousOn Ef S := by
    have hφc := hφC21.2.1.mono hSsubU
    have hψc := hψC21.2.1.mono hSsubU
    have hvc := hvC21.2.1.mono hSsubU
    have hφTc' := hφTc.mono hSsubU
    have hψTc' := hψTc.mono hSsubU
    have hvTc' := hvTc.mono hSsubU
    have hne : ∀ X ∈ S, ψ X ≠ 0 := fun X hX => hψne X (hSsubU hX)
    have hw := hvc.div hψc hne
    exact (((hφTc'.mul hψc).mul (hGc.comp_continuousOn hw)).add
      ((hφc.mul hψTc').mul (hGc.comp_continuousOn hw))).add
      ((hφc.mul hψc).mul ((hG1c.comp_continuousOn hw).mul
        (((hvTc'.mul hψc).sub (hvc.mul hψTc')).div (hψc.pow 2)
          fun X hX => pow_ne_zero 2 (hne X hX))))
  obtain ⟨C, hC⟩ := hSK.exists_bound_of_continuousOn hEfc
  -- the derivative of the integrand in time
  have hderiv : ∀ x ∈ Ω, ∀ s,
      HasDerivAt (fun s => φ (x, s) * ψ (x, s) * G (v (x, s) / ψ (x, s))) (Ef (x, s)) s := by
    intro x hx s
    have h1 : HasDerivAt (fun s => φ (x, s)) (φT (x, s)) s := (hφT (x, s) ⟨hx, mem_univ _⟩).1
    have h2 : HasDerivAt (fun s => ψ (x, s)) (ψT (x, s)) s := (hψT (x, s) ⟨hx, mem_univ _⟩).1
    have h3 : HasDerivAt (fun s => v (x, s)) (vT (x, s)) s := (hvT (x, s) ⟨hx, mem_univ _⟩).1
    have hne : ψ (x, s) ≠ 0 := hψne (x, s) ⟨subset_closure hx, mem_univ _⟩
    have h4 := (hGd (v (x, s) / ψ (x, s))).comp s (HasDerivAt.div h3 h2 hne)
    have := (h1.mul h2).mul h4
    convert this using 1
    · rfl
    · rw [hEfdef]
      simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]
      ring
  have hball : ∀ s ∈ Metric.ball t 1, s ∈ Icc (t - 1) (t + 1) := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hFcont : ∀ s, ContinuousOn
      (fun x => φ (x, s) * ψ (x, s) * G (v (x, s) / ψ (x, s))) (closure Ω) := fun s => by
    have hφs := continuousOn_slice hφC21.2.1 (mem_univ s)
    have hψs := continuousOn_slice hψC21.2.1 (mem_univ s)
    have hvs := continuousOn_slice hvC21.2.1 (mem_univ s)
    exact (hφs.mul hψs).mul (hGc.comp_continuousOn
      (hvs.div hψs fun y hy => hψne (y, s) ⟨hy, mem_univ _⟩))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s x => φ (x, s) * ψ (x, s) * G (v (x, s) / ψ (x, s)))
    (F' := fun s x => deriv (fun s => φ (x, s)) s * ψ (x, s) * G (v (x, s) / ψ (x, s)) +
        φ (x, s) * deriv (fun s => ψ (x, s)) s * G (v (x, s) / ψ (x, s)) +
        φ (x, s) * ψ (x, s) * (deriv G (v (x, s) / ψ (x, s)) *
          ((deriv (fun s => v (x, s)) s * ψ (x, s) - v (x, s) * deriv (fun s => ψ (x, s)) s) /
            ψ (x, s) ^ 2)))
    (x₀ := t) (bound := fun _ => C) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s =>
      ((hFcont s).mono subset_closure).aestronglyMeasurable hΩo.measurableSet)
    (integrableOn_of_continuousOn_closure hΩb (hFcont t)) ?_ ?_ (integrable_const C) ?_
  · exact hmain.2
  · -- measurability of the derivative at `t`
    have hEq : EqOn (fun x => Ef (x, t)) (fun x => deriv (fun s => φ (x, s)) t * ψ (x, t) *
        G (v (x, t) / ψ (x, t)) + φ (x, t) * deriv (fun s => ψ (x, s)) t * G (v (x, t) / ψ (x, t)) +
        φ (x, t) * ψ (x, t) * (deriv G (v (x, t) / ψ (x, t)) *
          ((deriv (fun s => v (x, s)) t * ψ (x, t) - v (x, t) * deriv (fun s => ψ (x, s)) t) /
            ψ (x, t) ^ 2))) Ω := fun x hx => by
      simp only [(hφT (x, t) ⟨hx, mem_univ _⟩).1.deriv, (hψT (x, t) ⟨hx, mem_univ _⟩).1.deriv,
        (hvT (x, t) ⟨hx, mem_univ _⟩).1.deriv, hEfdef]
    have hc : ContinuousOn (fun x => Ef (x, t)) Ω :=
      hEfc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx =>
        ⟨subset_closure hx, by constructor <;> linarith⟩
    exact (hc.congr fun x hx => (hEq hx).symm).aestronglyMeasurable hΩo.measurableSet
  · -- the bound
    rw [ae_restrict_iff' hΩo.measurableSet]
    refine Eventually.of_forall fun x hx s hs => ?_
    have hsI := hball s hs
    rw [(hφT (x, s) ⟨hx, mem_univ _⟩).1.deriv, (hψT (x, s) ⟨hx, mem_univ _⟩).1.deriv,
      (hvT (x, s) ⟨hx, mem_univ _⟩).1.deriv]
    exact hC (x, s) ⟨subset_closure hx, hsI⟩
  · -- the derivative
    rw [ae_restrict_iff' hΩo.measurableSet]
    refine Eventually.of_forall fun x hx s _ => ?_
    rw [(hφT (x, s) ⟨hx, mem_univ _⟩).1.deriv, (hψT (x, s) ⟨hx, mem_univ _⟩).1.deriv,
      (hvT (x, s) ⟨hx, mem_univ _⟩).1.deriv]
    exact hderiv x hx s

end ReactionDiffusionLib.LamLou.Internal.Ch04Adj

end
