/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.TauEig
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225If
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Branch
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Split potentials: positive periodic states are products (internal)

Lam–Lou, proof of Theorem 2.3.2 (p. 53), the step after "`m − ũ = a(x) + b(t)`". If the
potential splits, `c(x, t) = ĉ(x) + g(t)` in `Ω × ℝ` (`ĉ` the time average, `g` `1`-periodic),
and `λ(τ, d, c) = 0`, then every periodic strong solution `Φ` of `τ Φ_t − dΔΦ = cΦ`
(Neumann) is `κ e^{G(t)/τ} w(x)`, `G(t) = ∫_0^t g`, `w > 0` the principal eigenfunction of
`−dΔw − ĉ w = μ w` (Neumann). Route: `e^{G/τ} w` is a positive periodic eigenfunction
(`Ch02Reg.isPeriodicParabolicStrongSolution_timeMul`), so its eigenvalue is `0` (item 4 of
Theorem 2.1.1) and both functions are multiples of the principal eigenfunction (item 1).

* `exists_ellEig`: the elliptic principal eigenpair for a Hölder potential;
* `eq_prod_of_split`: the product form, for all `t ∈ ℝ`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.eq_prod_of_split`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

open MeasureTheory Set Filter TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **The elliptic principal eigenpair** of `−dΔw − ĉ w = μ w`, Neumann, for the time average
`ĉ` of a Hölder potential (Theorem 1.3.6). -/
theorem exists_ellEig {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    {d : ℝ} (hd : 0 < d) :
    ∃ (μ : ℝ) (w : E → ℝ), IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun x => ∫ t in (0 : ℝ)..1, c (x, t))
      (fun x => -inwardUnitNormal Ω x) 0 w (fun x => μ * w x) ∧ ∀ x ∈ closure Ω, 0 < w x := by
  obtain ⟨K, hK⟩ := hc
  have hĉc := (Ch02Qual.holderOnWith_timeAvg hα hK).continuousOn hα
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  obtain ⟨μ, w, hw, hwpos, -⟩ := lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const,
    hĉc, SmallDiffusion.ell_smul_one hd, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
    ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  exact ⟨μ, w, hw, hwpos⟩

/-- Rescaling of the elliptic eigenvalue problem: `−dΔw − ĉ w = μ w` iff
`−(d/s)Δw − (ĉ/s) w = (μ/s) w`. -/
theorem ellEig_div {Ω : Set E} {d s μ : ℝ} (hd : d ≠ 0) (hs : 0 < s) {ĉ w : E → ℝ}
    (hw : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 ĉ
      (fun x => -inwardUnitNormal Ω x) 0 w (fun x => μ * w x)) :
    IsObliqueStrongSolution Ω (fun _ => (d / s) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ĉ x / s) (fun x => -inwardUnitNormal Ω x) 0 w (fun x => μ / s * w x) := by
  have hds : d / s ≠ 0 := div_ne_zero hd hs.ne'
  have h1 := (DiffusionDependence.isObliqueStrongSolution_smul_one_iff hd).1 hw
  refine (DiffusionDependence.isObliqueStrongSolution_smul_one_iff hds).2 ?_
  convert h1 using 2 with x
  field_simp

/-- The primitive of a continuous `1`-periodic function with mean zero is `1`-periodic. -/
theorem primitive_periodic {g : ℝ → ℝ} (hgc : Continuous g) (hg : ∀ t, g (t + 1) = g t)
    (hg1 : (∫ s in (0 : ℝ)..1, g s) = 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..(t + 1), g s) = ∫ s in (0 : ℝ)..t, g s := by
  have hper : Function.Periodic g 1 := hg
  have h1 := hper.intervalIntegral_add_eq t 0
  rw [zero_add, hg1] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 t)
    (hgc.intervalIntegrable t (t + 1)), h1, add_zero]

/-- **Product form of periodic states for a split potential.** See the module docstring. -/
theorem eq_prod_of_split {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    {τ d : ℝ} (hτ : 0 < τ) (hd : 0 < d) {g : ℝ → ℝ}
    (hsplit : ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t)
    (hg : ∀ t, g (t + 1) = g t) (heig : Ch02Comp.IsTauEig Ω τ d c 0)
    {μ : ℝ} {w : E → ℝ}
    (hw : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 w
      (fun x => μ * w x)) (hwpos : ∀ x ∈ closure Ω, 0 < w x)
    {Φ : E × ℝ → ℝ}
    (hΦ : IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c X / τ)
      (fun X => -inwardUnitNormal Ω X.1) 0 Φ (fun _ => 0))
    (hΦp : ∀ x t, Φ (x, t + 1) = Φ (x, t)) :
    Continuous g ∧ (∫ s in (0 : ℝ)..1, g s) = 0 ∧
      ∃ κ : ℝ, ∀ x ∈ closure Ω, ∀ t : ℝ,
        Φ (x, t) = κ * (Real.exp ((∫ s in (0 : ℝ)..t, g s) / τ) * w x) := by
  obtain ⟨K, hK⟩ := hc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  set ĉ : E → ℝ := fun x => ∫ t in (0 : ℝ)..1, c (x, t) with hĉ
  have hsl := Ch02Qual.continuous_slice hα hK (subset_closure hx₀)
  have hgeq : g = fun t => c (x₀, t) - ĉ x₀ := funext fun t => by
    have := hsplit x₀ hx₀ t; simp only [hĉ]; linarith
  have hgc : Continuous g := by rw [hgeq]; exact hsl.sub continuous_const
  have hg1 : (∫ s in (0 : ℝ)..1, g s) = 0 := by
    rw [hgeq, intervalIntegral.integral_sub (hsl.intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp [hĉ]
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s with hG
  have hGd : ∀ t, HasDerivAt G (g t) t := fun t => (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hGp : ∀ t, G (t + 1) = G t := primitive_periodic hgc hg hg1
  set z : ℝ → ℝ := fun t => Real.exp (G t / τ) with hz
  have hzd : ∀ t, HasDerivAt z (g t / τ * z t) t := fun t =>
    ((hGd t).div_const τ).exp.congr_deriv (by simp only [hz]; ring)
  have hzp : ∀ t, z (t + 1) = z t := fun t => by simp only [hz, hGp]
  have hz01 : z 0 = z 1 := by rw [← zero_add (1 : ℝ), hzp]
  -- the product eigenfunction
  have hcc : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 1, c X / τ = ĉ X.1 / τ + g X.2 / τ := fun X hX => by
    rw [hsplit X.1 hX.1 X.2, add_div]
  have hφ := Ch02Reg.isPeriodicParabolicStrongSolution_timeMul hΩ.isOpen hΩ.isBounded hzd
    (hgc.div_const τ) hcc hz01 (ellEig_div hd.ne' hτ hw)
  have hzwpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < z X.2 * w X.1 := fun X hX =>
    mul_pos (Real.exp_pos _) (hwpos X.1 hX.1)
  obtain ⟨φ1, -, -, hsimp, -, -, h4⟩ := heig
  have hμ : μ / τ = 0 / τ := h4 _ _ hφ (fun X hX => (hzwpos X hX).le)
    ⟨(x₀, 1), ⟨hx₀, one_pos, le_rfl⟩, (hzwpos (x₀, 1) ⟨subset_closure hx₀, zero_le_one,
      le_rfl⟩).ne'⟩
  rw [hμ] at hφ
  obtain ⟨k₁, hk₁⟩ := hsimp _ hφ
  have hΦ' : IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c X / τ)
      (fun X => -inwardUnitNormal Ω X.1) 0 Φ (fun X => 0 / τ * Φ X) := by
    simpa only [zero_div, zero_mul] using hΦ
  obtain ⟨k₂, hk₂⟩ := hsimp _ hΦ'
  have hX0 : ((x₀, 0) : E × ℝ) ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
    ⟨subset_closure hx₀, le_rfl, zero_le_one⟩
  have hk₁0 : k₁ ≠ 0 := fun h => by
    have := hk₁ _ hX0
    rw [h, zero_mul] at this
    exact (hzwpos _ hX0).ne' this
  refine ⟨hgc, hg1, k₂ / k₁, fun x hx t => ?_⟩
  -- reduction to `[0, 1)`
  have hΦper : Function.Periodic (fun s => Φ (x, s)) 1 := fun s => hΦp x s
  have hzper : Function.Periodic z 1 := hzp
  set s := Int.fract t with hs
  have hst : t - (⌊t⌋ : ℝ) * 1 = s := by rw [mul_one, hs, Int.fract]
  have e1 : Φ (x, t) = Φ (x, s) := by rw [← hst]; exact (hΦper.sub_int_mul_eq ⌊t⌋).symm
  have e2 : z t = z s := by rw [← hst]; exact (hzper.sub_int_mul_eq ⌊t⌋).symm
  have hsI : ((x, s) : E × ℝ) ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hx, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h1 : z s * w x = k₁ * φ1 (x, s) := hk₁ _ hsI
  have h2 := hk₂ _ hsI
  change Φ (x, t) = k₂ / k₁ * (z t * w x)
  rw [e1, h2, e2, h1]
  field_simp

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

end
